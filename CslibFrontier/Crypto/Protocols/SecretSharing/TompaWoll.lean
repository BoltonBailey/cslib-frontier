/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tompa–Woll Attack and Algebraic-MAC Cheating-Detectable Shamir Secret Sharing

This module formalizes two constructions around cheating in Shamir secret sharing over a field `F`
([Shamir1979]):

1. **The Tompa–Woll attack on plain Shamir secret sharing:** in standard `(t, n)` Shamir sharing
   with public evaluation points `params.point`, any single corrupt participant `c ∈ S` in an
   authorized reconstruction coalition `S` can shift its share by `delta * λ_{S, c}⁻¹` (using only
   `c`'s nonzero Lagrange weight `shamirLagrangeWeight params S c` and the desired offset `delta`,
   without knowing the secret or any other share) to force `Shamir.reconstruct` to output
   `s + delta`.
2. **Algebraic-MAC cheating-detectable Shamir (`AuthShamir`):** an algebraic-MAC (AMD-style)
   Shamir construction motivated by the Tompa–Woll and Carpentieri–De Santis–Vaccaro (CDV) cheating
   model — distinct from Rabin–Ben-Or pairwise check vectors, CDV share-size lower bounds, and
   Tompa–Woll's dummy-secret/random-point defense. Alongside the secret polynomial `f` (`f(0) = s`),
   the dealer samples `m` independent uniform MAC keys `k : Fin m → F` and independently Shamir-
   shares each key `k j` and product tag `k j * s` with degree-`≤ t` polynomials. Reconstruction
   verifies `h' j = k' j * s'` for every `j : Fin m`, returning `some s'` on pass and `none` on
   mismatch (`authScheme.reconstruct` maps rejected `none` to `0` via `.getD 0`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.shamirLagrangeWeight`,
  `Cslib.Crypto.Protocols.SecretSharing.tompaWollForge`: Lagrange cheating weight and deterministic
  single-cheater share forgery for standard Shamir sharing.
* `Cslib.Crypto.Protocols.SecretSharing.AuthShare`,
  `Cslib.Crypto.Protocols.SecretSharing.AuthRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.authGen`,
  `Cslib.Crypto.Protocols.SecretSharing.authShare`,
  `Cslib.Crypto.Protocols.SecretSharing.authVerify`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.authScheme`: algebraic-MAC `(t, n)` Shamir scheme with
  `m` independent MAC keys.
* `Cslib.Crypto.Protocols.SecretSharing.submitForgedShares`,
  `Cslib.Crypto.Protocols.SecretSharing.forgeSecretShift`: submission vector replacing an
  unauthorized coalition `T`'s shares inside `S` with forged shares while leaving `S \ T` honest,
  and the induced reconstructed secret offset.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.reconstruct_tompaWollForge_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.reconstruct_tompaWollForge_share`: exact deterministic
  secret shifting via `tompaWollForge`.
* `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_share_eq`: completeness of `AuthShamir` on
  every authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.auth_viewDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.auth_viewDist_eq`: exact `t`-threshold marginal uniformity
  and information-theoretic privacy of `AuthShamir`.
* `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_forge_le`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_forge_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_tompaWollForge_prob_eq`: unconditional
  `(Fintype.card F ^ m)⁻¹` upper bound (and exact equality for nonzero secret shifts) against any
  adaptive coalition forgery `forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)` with
  `T.card ≤ params.threshold`.

## Scope

* Only Shamir secret sharing ([Shamir1979]) is in `references.bib`. The Tompa–Woll (1988) attack
  and Carpentieri–De Santis–Vaccaro (1993) cheating model serve as motivation only: their primary
  sources are not in `references.bib`, no exact section or page locators in them were verified
  against PDF scans, and no cited endpoint theorem from those papers is claimed here.
* Cheating detection is proved in the passive-dealer / honest-remainder model: an adaptive
  adversary sees the coalition `T`'s complete share vector (and may even choose its tampering
  knowing `s`) and replaces shares in `T`, while parties in `S \ T` submit honest shares.
* All probability statements assume a finite field `[Fintype F]`; `tompaWollForge` and
  completeness hold over any `[Field F]`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability
open Cslib.Probability.PMF
open scoped ENNReal

section TompaWollAttack

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Lagrange interpolation weight at `0` for party `c ∈ S` relative to coalition `S` in standard
Shamir secret sharing. -/
@[expose] noncomputable def shamirLagrangeWeight (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) : F :=
  Shamir.Polynomial.lagrangeWeightAtZero (fun i : ↥S => params.point i.val) c

/-- Unfolding equation relating `shamirLagrangeWeight` to
`Shamir.Polynomial.lagrangeWeightAtZero`. -/
@[simp]
theorem shamirLagrangeWeight_eq (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) :
    shamirLagrangeWeight params S c =
      Shamir.Polynomial.lagrangeWeightAtZero (fun i : ↥S => params.point i.val) c :=
  rfl

/-- Every party `c ∈ S` has a nonzero Lagrange interpolation weight at `0` because
`params.point` is injective and nonzero. -/
theorem shamirLagrangeWeight_ne_zero (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) :
    shamirLagrangeWeight params S c ≠ 0 :=
  Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
    (fun _ _ h => Subtype.ext (params.point_injective h)) (fun a => params.point_nonzero a.val) c

/-- Tompa–Woll (1988) single-cheater share forgery: knowing only `delta`, party `c ∈ S` adds
`delta * (shamirLagrangeWeight params S c)⁻¹` to its Shamir share `y`. -/
@[expose] noncomputable def tompaWollForge (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) (delta y : F) : F :=
  y + delta * (shamirLagrangeWeight params S c)⁻¹

/-- Replacing `c`'s share in any share vector `σ : ↥S → F` with `tompaWollForge` shifts
`Shamir.reconstruct params S σ` by exactly `delta`. -/
theorem reconstruct_tompaWollForge_eq [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) (delta : F) (σ : ↥S → F) :
    Shamir.reconstruct params S
        (Function.update σ c (tompaWollForge params S c delta (σ c))) =
      Shamir.reconstruct params S σ + delta := by
  have hupdate :
      Function.update σ c (tompaWollForge params S c delta (σ c)) =
        σ + Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹) := by
    ext i
    by_cases hi : i = c <;> simp [Function.update_apply, tompaWollForge, hi]
  rw [hupdate, Shamir.reconstruct_add]
  simp only [Shamir.reconstruct, Shamir.Polynomial.reconstruct_single, ← shamirLagrangeWeight_eq,
    inv_mul_cancel_right₀ (shamirLagrangeWeight_ne_zero params S c)]

/-- Applying `tompaWollForge` to an honest `(t, n)` Shamir sharing over an authorized coalition `S`
forces `Shamir.reconstruct` to output `secret + delta`. -/
theorem reconstruct_tompaWollForge_share [DecidableEq Party] (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (secret delta : F) {S : Finset Party}
    (hs : Shamir.authorized params S) (c : ↥S) :
    Shamir.reconstruct params S
        (Function.update (fun i : ↥S => Shamir.share params r secret i.val) c
          (tompaWollForge params S c delta (Shamir.share params r secret c.val))) =
      secret + delta := by
  rw [reconstruct_tompaWollForge_eq, Shamir.reconstruct_share_eq_secret params r secret hs]

end TompaWollAttack

section AuthShamir

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Authenticated Shamir share with `m` MAC keys: the secret share together with `m` key shares
and `m` product-tag shares. -/
@[ext]
structure AuthShare (F : Type*) (m : ℕ) where
  /-- Share of the secret `s`. -/
  secretShare : F
  /-- Shares of the `m` independent MAC keys `k j`. -/
  keyShare : Fin m → F
  /-- Shares of the `m` MAC tags `k j * s`. -/
  tagShare : Fin m → F
  deriving DecidableEq

/-- Componentwise subtraction on `AuthShare F m` (representing share tampering offsets). -/
instance (m : ℕ) : Sub (AuthShare F m) where
  sub a b := ⟨a.secretShare - b.secretShare, a.keyShare - b.keyShare, a.tagShare - b.tagShare⟩

@[simp]
theorem authShare_sub_secretShare {m : ℕ} (a b : AuthShare F m) :
    (a - b).secretShare = a.secretShare - b.secretShare := rfl

@[simp]
theorem authShare_sub_keyShare {m : ℕ} (a b : AuthShare F m) (j : Fin m) :
    (a - b).keyShare j = a.keyShare j - b.keyShare j := rfl

@[simp]
theorem authShare_sub_tagShare {m : ℕ} (a b : AuthShare F m) (j : Fin m) :
    (a - b).tagShare j = a.tagShare j - b.tagShare j := rfl

/-- Dealer randomness for `m`-key cheating-detectable Shamir secret sharing. -/
@[ext]
structure AuthRandomness (params : Shamir.Params F Party) (m : ℕ) where
  /-- Shamir tail coefficients for the secret `s`. -/
  secretCoeffs : Shamir.Randomness params
  /-- `m` independent MAC keys `k_0, …, k_{m-1}`. -/
  macKeys : Fin m → F
  /-- Shamir tail coefficients for each key `k j`. -/
  keyCoeffs : Fin m → Shamir.Randomness params
  /-- Shamir tail coefficients for each tag `k j * s`. -/
  tagCoeffs : Fin m → Shamir.Randomness params

/-- Uniform sampling of `AuthRandomness params m`. -/
noncomputable def authGen (params : Shamir.Params F Party) (m : ℕ) [Fintype F] :
    PMF (AuthRandomness params m) :=
  (PMF.uniformOfFintype (Fin m → F)).bind fun keys =>
    (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun sCoeffs =>
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).bind fun kCoeffs =>
        (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map fun tCoeffs =>
          ⟨sCoeffs, keys, kCoeffs, tCoeffs⟩

/-- Authenticated Shamir sharing of `secret` under randomness `r`. -/
@[expose] noncomputable def authShare (params : Shamir.Params F Party) (m : ℕ)
    (r : AuthRandomness params m) (secret : F) (i : Party) : AuthShare F m where
  secretShare := Shamir.share params r.secretCoeffs secret i
  keyShare j := Shamir.share params (r.keyCoeffs j) (r.macKeys j) i
  tagShare j := Shamir.share params (r.tagCoeffs j) (r.macKeys j * secret) i

/-- MAC consistency check for a coalition share vector `σ : ↥S → AuthShare F m`: every
reconstructed tag `h' j` must equal `k' j * s'`. -/
@[expose] noncomputable def authVerify (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : ↥S → AuthShare F m) : Prop :=
  let s' := Shamir.reconstruct params S (fun i => (σ i).secretShare)
  ∀ j : Fin m,
    Shamir.reconstruct params S (fun i => (σ i).tagShare j) =
      Shamir.reconstruct params S (fun i => (σ i).keyShare j) * s'

/-- Checked reconstruction for `AuthShamir`: returns `some s'` when `authVerify` passes and `none`
when cheating is detected. -/
@[expose] noncomputable def authReconstruct (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : ↥S → AuthShare F m) : Option F :=
  open scoped Classical in
  if authVerify params m S σ then
    some (Shamir.reconstruct params S (fun i => (σ i).secretShare))
  else
    none

/-- **Completeness:** honest shares of `secret` reconstruct `some secret` on every authorized
coalition `S`. -/
theorem authReconstruct_share_eq (params : Shamir.Params F Party) (m : ℕ)
    (r : AuthRandomness params m) (secret : F) {S : Finset Party}
    (hs : Shamir.authorized params S) :
    authReconstruct params m S (fun i : ↥S => authShare params m r secret i.val) = some secret := by
  classical
  simp only [authReconstruct, authVerify, authShare,
    Shamir.reconstruct_share_eq_secret _ _ _ hs, implies_true, ↓reduceIte]

/-! ### Threshold privacy and independence of `macKeys` -/

instance [Fintype F] (m : ℕ) : Fintype (AuthShare F m) :=
  Fintype.ofEquiv (F × ((Fin m → F) × (Fin m → F)))
    { toFun := fun (s, (k, t)) => ⟨s, k, t⟩
      invFun := fun s => (s.secretShare, (s.keyShare, s.tagShare))
      left_inv := fun (s, (k, t)) => rfl
      right_inv := fun s => by cases s; rfl }

instance [Nonempty F] (m : ℕ) : Nonempty (AuthShare F m) :=
  ⟨⟨Classical.arbitrary F, fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F⟩⟩

private def authViewEquiv (F : Type*) (m : ℕ) (T : Finset Party) :
    (↥T → F) × ((↥T → Fin m → F) × (↥T → Fin m → F)) ≃ (↥T → AuthShare F m) where
  toFun | (sV, (kV, tV)) => fun i => ⟨sV i, kV i, tV i⟩
  invFun σ :=
    (fun i => (σ i).secretShare,
      (fun i => (σ i).keyShare, fun i => (σ i).tagShare))
  left_inv p := by
    rcases p with ⟨sV, ⟨kV, tV⟩⟩
    rfl
  right_inv σ := by
    ext i <;> rfl

private theorem authGen_map_view_keys [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T : Finset Party) (hT : T.card ≤ params.threshold) (secret : F) :
    (authGen params m).map (fun r =>
        (fun i : ↥T => authShare params m r secret i.val, r.macKeys)) =
      (PMF.uniformOfFintype (↥T → AuthShare F m)).bind fun σ =>
        (PMF.uniformOfFintype (Fin m → F)).map fun keys => (σ, keys) := by
  classical
  rw [show (PMF.uniformOfFintype (↥T → AuthShare F m)).bind (fun σ =>
        (PMF.uniformOfFintype (Fin m → F)).map fun keys => (σ, keys)) =
      (PMF.uniformOfFintype (Fin m → F)).bind (fun keys =>
        (PMF.uniformOfFintype (↥T → AuthShare F m)).map fun σ => (σ, keys)) from by
    simpa only [PMF.map, Function.comp_def] using
      PMF.bind_comm _ _ fun σ keys => PMF.pure (σ, keys)]
  simp only [authGen, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun keys => ?_)
  trans (((PMF.uniformOfFintype (Shamir.Randomness params)).map
      (fun sCoeffs (i : ↥T) => Shamir.share params sCoeffs secret i.val)).bind fun sV =>
    ((PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
      (fun kCoeffs (i : ↥T) j => Shamir.share params (kCoeffs j) (keys j) i.val)).bind fun kV =>
    ((PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
      (fun tCoeffs (i : ↥T) j => Shamir.share params (tCoeffs j) (keys j * secret) i.val)).map
        fun tV => (authViewEquiv F m T (sV, (kV, tV)), keys))
  · simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rw [Shamir.uniformOfFintype_map_restrict_share params T hT secret,
      Shamir.uniformOfFintype_map_restrict_share_pi params T hT keys,
      Shamir.uniformOfFintype_map_restrict_share_pi params T hT (fun j => keys j * secret)]
    relabel_uniform (authViewEquiv F m T)

/-- **Exact `t`-threshold marginal uniformity:** for any `T` with `T.card ≤ params.threshold`,
`AuthShamir`'s share vector on `T` is uniformly distributed on `↥T → AuthShare F m`, independent
of `secret`. -/
theorem auth_viewDist_eq_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T : Finset Party) (hT : T.card ≤ params.threshold) (secret : F) :
    viewDistOf (authGen params m) (authShare params m) T secret =
      PMF.uniformOfFintype (↥T → AuthShare F m) := by
  simpa only [viewDistOf, PMF.map_comp, Function.comp_def, PMF.map_fst_bind_pair] using
    congrArg (PMF.map Prod.fst) (authGen_map_view_keys params m T hT secret)

/-- **`t`-threshold privacy:** unauthorized coalitions (`¬ Shamir.authorized params T`) have
identical view distributions for all secrets. -/
theorem auth_viewDist_eq [Fintype F]
    (params : Shamir.Params F Party) (m : ℕ)
    {T : Finset Party} (hT : ¬ Shamir.authorized params T) (s₀ s₁ : F) :
    viewDistOf (authGen params m) (authShare params m) T s₀ =
      viewDistOf (authGen params m) (authShare params m) T s₁ := by
  classical
  have hcard : T.card ≤ params.threshold := Nat.lt_succ_iff.mp (not_le.mp hT)
  rw [auth_viewDist_eq_uniform params m T hcard s₀, auth_viewDist_eq_uniform params m T hcard s₁]

/-- Bundled `SecretSharing.Scheme` instance for `m`-key cheating-detectable Shamir secret
sharing over a finite field, mapping rejected reconstructions (`none`) to `0` via `.getD 0`. -/
@[expose] noncomputable def authScheme [Fintype F]
    (params : Shamir.Params F Party) (m : ℕ) :
    Scheme F (AuthRandomness params m) Party (AuthShare F m) where
  gen := authGen params m
  share := authShare params m
  reconstruct S σ := (authReconstruct params m S σ).getD 0
  authorized := Shamir.authorized params
  authorized_mono := fun _ _ hsu hs => le_trans hs (Finset.card_le_card hsu)
  correct r secret S hs := by
    rw [authReconstruct_share_eq params m r secret hs]
    rfl
  view_indist T hT s₀ s₁ := auth_viewDist_eq params m hT s₀ s₁

@[simp]
theorem authScheme_gen [Fintype F] (params : Shamir.Params F Party) (m : ℕ) :
    (authScheme params m).gen = authGen params m :=
  rfl

@[simp]
theorem authScheme_share [Fintype F] (params : Shamir.Params F Party) (m : ℕ) :
    (authScheme params m).share = authShare params m :=
  rfl

@[simp]
theorem authScheme_reconstruct [Fintype F] (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : ↥S → AuthShare F m) :
    (authScheme params m).reconstruct S σ = (authReconstruct params m S σ).getD 0 :=
  rfl

@[simp]
theorem authScheme_authorized [Fintype F] (params : Shamir.Params F Party) (m : ℕ) :
    (authScheme params m).authorized = Shamir.authorized params :=
  rfl

/-! ### Cheating-detection soundness -/

/-- Submitted share vector on `S`: parties in corrupt coalition `T` submit `forged`, while honest
parties in `S \ T` keep `honest i.val`. -/
@[expose] def submitForgedShares [DecidableEq Party] {m : ℕ} (T S : Finset Party)
    (honest : Party → AuthShare F m) (forged : ↥T → AuthShare F m) (i : ↥S) : AuthShare F m :=
  if hi : i.val ∈ T then forged ⟨i.val, hi⟩ else honest i.val

/-- Induced secret-reconstruction shift from an adversarial coalition replacement `forged` over
initial view `σ_T`. -/
@[expose] noncomputable def forgeSecretShift [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party)
    (σ_T forged : ↥T → AuthShare F m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).secretShare else 0

private noncomputable def forgeKeyShift [DecidableEq Party] (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (σ_T forged : ↥T → AuthShare F m) (j : Fin m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).keyShare j else 0

private noncomputable def forgeTagShift [DecidableEq Party] (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (σ_T forged : ↥T → AuthShare F m) (j : Fin m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).tagShare j else 0

/-- Algebraic characterization of passing the `m`-key MAC check under additive reconstruction
shifts `(Δs, Δk, Δh)` when `Δs ≠ 0`: every key `keys j` is uniquely forced. -/
private theorem authVerify_shifted_iff {m : ℕ} (s : F) (keys : Fin m → F)
    (Δs : F) (hΔs : Δs ≠ 0) (Δk Δh : Fin m → F) :
    (∀ j : Fin m, keys j * s + Δh j = (keys j + Δk j) * (s + Δs)) ↔
      keys = fun j => (Δh j - s * Δk j - Δs * Δk j) * Δs⁻¹ := by
  refine ⟨fun h => funext fun j => ?_, fun h j => ?_⟩
  · rw [← mul_inv_cancel_right₀ hΔs (keys j)]
    exact congrArg (· * Δs⁻¹) (by linear_combination -h j)
  · rw [h]
    field_simp [hΔs]
    ring

private theorem reconstruct_submitForgedShares_coord [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party)
    (hs : Shamir.authorized params S) (r : AuthRandomness params m) (secret : F)
    (forged : ↥T → AuthShare F m) (proj : AuthShare F m → F)
    (hsub : ∀ a b : AuthShare F m, proj (a - b) = proj a - proj b)
    (coeffs : Shamir.Randomness params) (val : F)
    (hshare :
      ∀ p : Party, proj (authShare params m r secret p) = Shamir.share params coeffs val p) :
    Shamir.reconstruct params S
        (fun i : ↥S => proj (submitForgedShares T S (authShare params m r secret) forged i)) =
      val +
        Shamir.reconstruct params S (fun i : ↥S =>
          if hi : i.val ∈ T then
            proj (forged ⟨i.val, hi⟩ - authShare params m r secret i.val)
          else 0) := by
  rw [show (fun i : ↥S => proj (submitForgedShares T S (authShare params m r secret) forged i)) =
      (fun i : ↥S => Shamir.share params coeffs val i.val) + fun i : ↥S =>
        if hi : i.val ∈ T then proj (forged ⟨i.val, hi⟩ - authShare params m r secret i.val)
        else 0 from funext fun i => by
      dsimp only [Pi.add_apply, submitForgedShares]
      split_ifs <;> simp [← hshare i.val, hsub],
    Shamir.reconstruct_add, Shamir.reconstruct_share_eq_secret params coeffs val hs]

private theorem authReconstruct_submitForgedShares_eq [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party)
    (hs : Shamir.authorized params S) (r : AuthRandomness params m)
    (secret : F) (forged : ↥T → AuthShare F m) :
    let σ_T : ↥T → AuthShare F m := fun i => authShare params m r secret i.val
    let Δs := forgeSecretShift params m T S σ_T forged
    let Δk := forgeKeyShift params m T S σ_T forged
    let Δh := forgeTagShift params m T S σ_T forged
    authReconstruct params m S (submitForgedShares T S (authShare params m r secret) forged) =
      open scoped Classical in
      if (∀ j : Fin m, r.macKeys j * secret + Δh j = (r.macKeys j + Δk j) * (secret + Δs)) then
        some (secret + Δs)
      else
        none := by
  classical
  dsimp only
  have hsEq := reconstruct_submitForgedShares_coord params m T S hs r secret forged
    (·.secretShare) authShare_sub_secretShare r.secretCoeffs secret fun _ => rfl
  have hkEq (j : Fin m) := reconstruct_submitForgedShares_coord params m T S hs r secret forged
    (·.keyShare j) (fun a b => authShare_sub_keyShare a b j) (r.keyCoeffs j) (r.macKeys j)
    fun _ => rfl
  have htEq (j : Fin m) := reconstruct_submitForgedShares_coord params m T S hs r secret forged
    (·.tagShare j) (fun a b => authShare_sub_tagShare a b j) (r.tagCoeffs j)
    (r.macKeys j * secret) fun _ => rfl
  simp only [authReconstruct, authVerify, hsEq, hkEq, htEq]
  rfl

private noncomputable def forgeWrongSecretPred [DecidableEq Party] [DecidableEq F]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party) (secret : F)
    (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m))
    (σ_T : ↥T → AuthShare F m) (keys : Fin m → F) : Bool :=
  decide
    ((∀ j : Fin m,
        keys j * secret + forgeTagShift params m T S σ_T (forge σ_T) j =
          (keys j + forgeKeyShift params m T S σ_T (forge σ_T) j) *
            (secret + forgeSecretShift params m T S σ_T (forge σ_T))) ∧
      forgeSecretShift params m T S σ_T (forge σ_T) ≠ 0)

private theorem forgeWrongSecretPred_prob_eq [Fintype F] [DecidableEq F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party) (secret : F)
    (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)) (σ_T : ↥T → AuthShare F m) :
    ((PMF.uniformOfFintype (Fin m → F)).map
        (forgeWrongSecretPred params m T S secret forge σ_T)) true =
      if forgeSecretShift params m T S σ_T (forge σ_T) = 0 then 0
      else ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  by_cases h0 : forgeSecretShift params m T S σ_T (forge σ_T) = 0
  · simp [forgeWrongSecretPred, h0, PMF.map_apply]
  · simp only [h0, ↓reduceIte]
    rw [Probability.PMF.map_apply_eq_of_unique _
      (a₀ := fun j => (forgeTagShift params m T S σ_T (forge σ_T) j -
        secret * forgeKeyShift params m T S σ_T (forge σ_T) j -
        forgeSecretShift params m T S σ_T (forge σ_T) *
          forgeKeyShift params m T S σ_T (forge σ_T) j) *
        (forgeSecretShift params m T S σ_T (forge σ_T))⁻¹)
      (by simp [forgeWrongSecretPred, h0, authVerify_shifted_iff _ _ _ h0])
      (fun keys _ hk => (authVerify_shifted_iff _ _ _ h0 _ _).mp (of_decide_eq_true hk).1)]
    simp [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem wrongSecretForgeDist_eq [Fintype F] [DecidableEq F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (hT : T.card ≤ params.threshold) (hs : Shamir.authorized params S)
    (secret : F) (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)) :
    ((authGen params m).map fun r =>
        (authReconstruct params m S
            (submitForgedShares T S (authShare params m r secret)
              (forge fun i : ↥T => authShare params m r secret i.val))).any
          (fun s' => decide (s' ≠ secret))) =
      (PMF.uniformOfFintype (↥T → AuthShare F m)).bind fun σ_T =>
        (PMF.uniformOfFintype (Fin m → F)).map
          (forgeWrongSecretPred params m T S secret forge σ_T) := by
  classical
  have hrew := congrArg (PMF.map fun p => forgeWrongSecretPred params m T S secret forge p.1 p.2)
    (authGen_map_view_keys params m T hT secret)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hrew
  rw [← hrew]
  refine congrArg (authGen params m).map (funext fun r => ?_)
  rw [authReconstruct_submitForgedShares_eq params m T S hs r secret]
  split_ifs with hcond <;> simp [forgeWrongSecretPred, hcond, add_eq_left]

/-- **Exact cheating-detection probability (`= 1 / q^m`)**: if an adaptive coalition `T`
(`T.card ≤ params.threshold`) tampers with its shares so that the induced secret shift
`forgeSecretShift` is nonzero for every view, then reconstruction accepts with probability exactly
`((Fintype.card F : ENNReal) ^ m)⁻¹` (so `(Fintype.card F : ENNReal)⁻¹` when `m = 1`). -/
theorem authReconstruct_forge_eq [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (hT : T.card ≤ params.threshold) (hs : Shamir.authorized params S)
    (secret : F) (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m))
    (hnz : ∀ σ_T, forgeSecretShift params m T S σ_T (forge σ_T) ≠ 0) :
    ((authGen params m).map fun r =>
        (authReconstruct params m S
          (submitForgedShares T S (authShare params m r secret)
            (forge fun i : ↥T => authShare params m r secret i.val))).isSome) true =
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  classical
  have hsome :
      (fun r => (authReconstruct params m S (submitForgedShares T S (authShare params m r secret)
          (forge fun i : ↥T => authShare params m r secret i.val))).isSome) =
        fun r => (authReconstruct params m S (submitForgedShares T S (authShare params m r secret)
          (forge fun i : ↥T => authShare params m r secret i.val))).any
            (fun s' => decide (s' ≠ secret)) := by
    funext r
    rw [authReconstruct_submitForgedShares_eq params m T S hs r secret]
    split_ifs <;> simp [hnz _, add_eq_left]
  rw [hsome, wrongSecretForgeDist_eq params m T S hT hs secret forge]
  refine PMF.bind_apply_of_forall _ fun σ_T => ?_
  simp only [forgeWrongSecretPred_prob_eq, hnz σ_T, ↓reduceIte]

/-- **Unconditional cheating-detection bound (`≤ 1 / q^m`)**: for any unauthorized corrupt
coalition `T` (`T.card ≤ params.threshold`), any authorized set `S`, any secret `secret`, and ANY
unrestricted adaptive strategy `forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)`, the
probability that `authReconstruct` accepts a wrong secret `s' ≠ secret` is at most
`((Fintype.card F : ENNReal) ^ m)⁻¹`. -/
theorem authReconstruct_forge_le [Fintype F] [DecidableEq F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (hT : T.card ≤ params.threshold) (hs : Shamir.authorized params S)
    (secret : F) (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)) :
    ((authGen params m).map fun r =>
        (authReconstruct params m S
            (submitForgedShares T S (authShare params m r secret)
              (forge fun i : ↥T => authShare params m r secret i.val))).any
          (fun s' => decide (s' ≠ secret))) true ≤
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  rw [wrongSecretForgeDist_eq params m T S hT hs secret forge]
  refine PMF.bind_apply_le_on_support _ fun σ_T _ => ?_
  rw [forgeWrongSecretPred_prob_eq]
  split_ifs <;> simp

/-- **Tompa–Woll attack caught with probability `1 - 1 / q^m`**: when a single cheater `c` in a
single-member coalition `{c}` (`1 ≤ params.threshold`, `c ∈ S`) applies `tompaWollForge` with any
nonzero `delta` to its `secretShare` and arbitrary `(newKey, newTag)` shares, `authReconstruct`
accepts with probability exact `((Fintype.card F : ENNReal) ^ m)⁻¹`. -/
theorem authReconstruct_tompaWollForge_prob_eq [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (ht : 1 ≤ params.threshold)
    {S : Finset Party} (hs : Shamir.authorized params S) (c : ↥S)
    (secret delta : F) (hdelta : delta ≠ 0)
    (newKey newTag : (↥({c.val} : Finset Party) → AuthShare F m) → Fin m → F) :
    let T : Finset Party := {c.val}
    let forge : (↥T → AuthShare F m) → (↥T → AuthShare F m) := fun σ_T i =>
      ⟨tompaWollForge params S c delta (σ_T i).secretShare, newKey σ_T, newTag σ_T⟩
    ((authGen params m).map fun r =>
        (authReconstruct params m S
          (submitForgedShares T S (authShare params m r secret)
            (forge fun i : ↥T => authShare params m r secret i.val))).isSome) true =
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  intro T forge
  refine authReconstruct_forge_eq params m T S (by simpa [T] using ht) hs secret forge fun σ_T => ?_
  have hfun : (fun i : ↥S =>
      if hi : i.val ∈ T then (forge σ_T ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).secretShare else 0) =
      Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹) := by
    ext i
    rcases eq_or_ne i c with rfl | hi
    · simp [T, forge, tompaWollForge]
    · simp [T, Subtype.coe_ne_coe.mpr hi, Pi.single_eq_of_ne hi]
  simpa only [forgeSecretShift, hfun, Shamir.reconstruct, Shamir.Polynomial.reconstruct_single,
    ← shamirLagrangeWeight_eq,
    inv_mul_cancel_right₀ (shamirLagrangeWeight_ne_zero params S c)] using hdelta

end AuthShamir

end Cslib.Crypto.Protocols.SecretSharing
