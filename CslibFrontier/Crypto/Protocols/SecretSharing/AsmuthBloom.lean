/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Mignotte and Asmuth–Bloom CRT Threshold Secret Sharing

This module formalizes Chinese Remainder Theorem (CRT) `(t, n)` threshold secret sharing over `ℕ`
and `ZMod`:

1. **Ordered Coprime Moduli Bounds:**
   - Given monotone positive moduli `m : Fin n → ℕ`, `botProd m k hk` (product of the `k`
     smallest moduli) lower-bounds `∏ i ∈ T, m i` for every coalition `T` with `k ≤ T.card`
     (`botProd_le_prod`), while `topProd m k hk` (product of the `k` largest moduli) upper-bounds
     `∏ i ∈ U, m i` for every coalition `U` with `U.card ≤ k` (`prod_le_topProd`).

2. **Mignotte `(t, n)` Threshold Secret Sharing (Mignotte, 1982/1983):**
   - `MignotteParams n` packages pairwise coprime strictly increasing moduli `m_0 < ⋯ < m_{n-1}`
     with `topProd (t - 1) < botProd t`.
   - `mignotteReconstruct` uses `Nat.chineseRemainderOfFinset` to recover any secret `s < botProd`
     uniquely from any coalition `T` of size at least `threshold`
     (`mignotteReconstruct_mignotteShare`).

3. **Asmuth–Bloom `(t, n)` Threshold Secret Sharing:**
   - `AsmuthBloomParams n` adds a secret modulus `p` coprime to every `m_i` satisfying
     `p * topProd (t - 1) < botProd t`, with lift range `liftBound := botProd / p`.
   - Sharing a secret `s : ZMod p` samples `α : Fin liftBound`, sets `y = s.val + α.val * p`, and
     hands party `i` the residue `(y : ZMod (m_i))` (`asmuthBloomShare`).
   - Every coalition `T` with `threshold ≤ T.card` reconstructs `s` deterministically
     (`asmuthBloomReconstruct_asmuthBloomShare`), and share addition reconstructs `(s₁ + s₂)`
     whenever the lifted sum stays below `∏ i ∈ T, m_i` (`asmuthBloomReconstruct_add_of_lt`,
     `asmuthBloomReconstruct_add`).
   - For any coalition `U`, the statistical distance between `asmuthBloomShareDist params U s₁` and
     `asmuthBloomShareDist params U s₂` (where `M_U = ∏ i ∈ U, m_i` and `A = params.liftBound`)
     is at most `min (A % M_U) (M_U - A % M_U) / A` (`asmuthBloom_dist_le_min`), implying `= 0`
     when `M_U ∣ A` (`asmuthBloomShareDist_eq_of_dvd`) and `≤ (params.topProd / 2) / A` for every
     unauthorized coalition `U.card < threshold` (`asmuthBloom_dist_le_topProd_div_two_of_lt`).

## Scope

This module formalizes Mignotte and Asmuth–Bloom CRT threshold secret sharing over `ℕ` and
`ZMod`: deterministic authorized reconstruction (`mignotteReconstruct_mignotteShare`,
`asmuthBloomReconstruct_asmuthBloomShare`), bounded-lift additive homomorphism
(`asmuthBloomReconstruct_add`), and exact statistical-distance bounds for Asmuth–Bloom share
distributions (`asmuthBloom_dist_le_min`, `asmuthBloomShareDist_eq_of_dvd`,
`asmuthBloom_dist_le_topProd_div_two_of_lt`). Mignotte (1983) and Asmuth–Bloom (1983) are cited
only as historical/textbook context without inspected primary-source PDF theorem locators (no
`register_result` entries are claimed). Asmuth–Bloom randomness is fixed uniformly to
`Fin (params.botProd / params.secretMod)` (independent of `s`), and unauthorized ambiguity for
Mignotte is witnessed only concretely in `CslibFrontierTests.Crypto.SecretSharingTests` rather than
proved as a general theorem.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.botProd`,
  `Cslib.Crypto.Protocols.SecretSharing.topProd`: extremal `k`-modulus products.
* `Cslib.Crypto.Protocols.SecretSharing.MignotteParams`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteShare`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteReconstruct`: Mignotte CRT threshold scheme.
* `Cslib.Crypto.Protocols.SecretSharing.AsmuthBloomParams`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomLift`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShare`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct`: Asmuth–Bloom CRT scheme.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.mignotteReconstruct_mignotteShare`: exact CRT reconstruction
  in Mignotte's scheme from any `T` with `params.threshold ≤ T.card`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct_asmuthBloomShare`: exact CRT
  reconstruction in Asmuth–Bloom's scheme from any `T` with `params.threshold ≤ T.card`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct_add`: additive homomorphism modulo
  `params.secretMod` when the sum of lifted secrets stays below `params.botProd`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_min`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_topProd_div_two_of_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareDist_eq_of_dvd`: statistical privacy bounds
  for Asmuth–Bloom secret sharing.

## References

* M. Mignotte, *How to Share a Secret*, Cryptography (Burg Feuerstein 1982), Springer LNCS 149,
  pp. 371–375, 1983.
* C. Asmuth and J. Bloom, *A modular approach to key safeguarding*, IEEE Transactions on
  Information Theory, 29(2), pp. 208–210, 1983.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Finset
open Cslib.Probability
open scoped Function Cslib.Probability.PMF

section OrderedModuli

private theorem strictMono_fin_le {n : ℕ} :
    ∀ {k : ℕ} {f : Fin k → Fin n}, StrictMono f → (j : Fin k) → j.val ≤ (f j).val
  | 0, _, _, j => j.elim0
  | _ + 1, _, hf, j => Fin.induction (Nat.zero_le _)
      (fun _ ih => Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf Fin.castSucc_lt_succ))) j

/-- Product of the `k` smallest moduli `m 0 * ⋯ * m (k - 1)`. -/
@[expose] def botProd {n : ℕ} (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) : ℕ :=
  ∏ j : Fin k, m ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Product of the `k` largest moduli `m (n - 1) * ⋯ * m (n - k)`. -/
@[expose] def topProd {n : ℕ} (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) : ℕ :=
  ∏ j : Fin k, m ⟨n - 1 - j.val, by omega⟩

/-- For monotone positive moduli `m`, `botProd m k hk` is at most the product of `m` over any
subset `T` of size at least `k`. -/
theorem botProd_le_prod {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : Monotone m)
    {k : ℕ} (hk : k ≤ n) {T : Finset (Fin n)} (hT : k ≤ T.card) :
    botProd m k hk ≤ ∏ i ∈ T, m i := by
  let f : Fin k → Fin n := fun j => T.orderEmbOfFin rfl (j.castLE hT)
  have hf : StrictMono f := (T.orderEmbOfFin rfl).strictMono.comp fun _ _ h => h
  calc botProd m k hk
      ≤ ∏ j : Fin k, m (f j) := Finset.prod_le_prod fun j _ => hmMono (strictMono_fin_le hf j)
    _ = ∏ i ∈ univ.image f, m i := (Finset.prod_image fun _ _ _ _ h => hf.injective h).symm
    _ ≤ ∏ i ∈ T, m i := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.image_subset_iff.mpr fun j _ => Finset.orderEmbOfFin_mem T rfl _)
        fun _ _ _ => hmPos _

/-- For monotone positive moduli `m`, the product of `m` over any subset `U` of size at most `k` is
at most `topProd m k hk`. -/
theorem prod_le_topProd {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : Monotone m)
    {k : ℕ} (hk : k ≤ n) {U : Finset (Fin n)} (hU : U.card ≤ k) :
    ∏ i ∈ U, m i ≤ topProd m k hk := by
  obtain ⟨V, hUV, hV⟩ := Finset.exists_superset_card_eq hU (by simpa using hk)
  let e := (V.map Fin.revPerm.toEmbedding).orderEmbOfFin (by simpa using hV)
  refine (Finset.prod_le_prod_of_subset_of_one_le hUV fun _ _ _ => hmPos _).trans ?_
  rw [show ∏ i ∈ V, m i = ∏ j : Fin k, m (e j).rev by
    rw [← Finset.prod_image (f := fun i => m i.rev) fun _ _ _ _ h => e.injective h,
      Finset.image_orderEmbOfFin_univ, Finset.prod_map]
    simp [Fin.rev_rev]]
  exact Finset.prod_le_prod fun j _ => hmMono <| Fin.le_def.mpr <| by
    simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm 1] using
      Nat.sub_le_sub_left (strictMono_fin_le e.strictMono j) (n - 1)

end OrderedModuli

section Mignotte

/-- Parameters for Mignotte `(t, n)` CRT threshold secret sharing (Mignotte, 1982/1983). -/
structure MignotteParams (n : ℕ) where
  /-- Threshold `t` of shares required to reconstruct the secret (`1 ≤ t ≤ n`). -/
  threshold : ℕ
  /-- Non-triviality condition `1 ≤ threshold`. -/
  one_le_threshold : 1 ≤ threshold
  /-- Availability condition `threshold ≤ n`. -/
  threshold_le : threshold ≤ n
  /-- Strictly increasing pairwise coprime positive moduli `m 0 < ⋯ < m (n - 1)`. -/
  modulus : Fin n → ℕ
  /-- All moduli are positive. -/
  modulus_pos : ∀ i, 0 < modulus i
  /-- Moduli are strictly increasing. -/
  modulus_strictMono : StrictMono modulus
  /-- Moduli are pairwise coprime. -/
  modulus_coprime : Pairwise (Nat.Coprime on modulus)
  /-- Mignotte threshold gap: product of `t - 1` largest moduli is strictly below product of `t`
  smallest moduli. -/
  mignotte_gap :
    topProd modulus (threshold - 1) (le_trans (Nat.sub_le _ 1) threshold_le) <
      botProd modulus threshold threshold_le

namespace MignotteParams

instance {n : ℕ} (params : MignotteParams n) (i : Fin n) : NeZero (params.modulus i) :=
  ⟨(params.modulus_pos i).ne'⟩

/-- Minimum product of `params.threshold` moduli. -/
@[expose] def botProd {n : ℕ} (params : MignotteParams n) : ℕ :=
  SecretSharing.botProd params.modulus params.threshold params.threshold_le

/-- Maximum product of `params.threshold - 1` moduli. -/
@[expose] def topProd {n : ℕ} (params : MignotteParams n) : ℕ :=
  SecretSharing.topProd params.modulus (params.threshold - 1)
    (le_trans (Nat.sub_le _ 1) params.threshold_le)

end MignotteParams

/-- Mignotte share of secret `s : ℕ` given to party `i`. -/
@[expose] def mignotteShare {n : ℕ} (params : MignotteParams n) (s : ℕ) (i : Fin n) :
    ZMod (params.modulus i) :=
  (s : ZMod (params.modulus i))

private def liftSharesToNat {n : ℕ} (m : Fin n → ℕ) (T : Finset (Fin n))
    (σ : (i : T) → ZMod (m i.val)) (i : Fin n) : ℕ :=
  open scoped Classical in
  if h : i ∈ T then (σ ⟨i, h⟩).val else 0

private theorem chineseRemainderOfFinset_natCast {n : ℕ} {m : Fin n → ℕ}
    (hmCop : Pairwise (Nat.Coprime on m)) (hmPos : ∀ i, 0 < m i)
    (T : Finset (Fin n)) {y : ℕ} (hy : y < ∏ i ∈ T, m i) :
    (Nat.chineseRemainderOfFinset (liftSharesToNat m T fun i => (y : ZMod (m i.val))) m T
      (fun i _ => (hmPos i).ne') (hmCop.set_pairwise _)).val = y := by
  let crt := Nat.chineseRemainderOfFinset (liftSharesToNat m T fun i => (y : ZMod (m i.val))) m T
    (fun i _ => (hmPos i).ne') (hmCop.set_pairwise _)
  refine (Nat.ModEq.eq_of_lt_of_lt ?_ hy (Nat.chineseRemainderOfFinset_lt_prod ..)).symm
  rw [Nat.modEq_iff_dvd, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun _ _ _ _ h => (hmCop h).isCoprime) fun i hi => ?_
  have hcrt := crt.prop i hi
  simp only [liftSharesToNat, hi, dite_true, ZMod.val_natCast] at hcrt
  exact Nat.modEq_iff_dvd.mp ((Nat.mod_modEq y (m i)).symm.trans hcrt.symm)

/-- Reconstruct a secret from coalition `T`'s Mignotte shares via CRT. -/
noncomputable def mignotteReconstruct {n : ℕ} (params : MignotteParams n)
    (T : Finset (Fin n)) (σ : (i : T) → ZMod (params.modulus i.val)) : ℕ :=
  (Nat.chineseRemainderOfFinset (liftSharesToNat params.modulus T σ) params.modulus T
    (fun i _ => (params.modulus_pos i).ne') (params.modulus_coprime.set_pairwise _)).val

/-- **Mignotte CRT Reconstruction**: any authorized coalition `T` (`params.threshold ≤ T.card`)
uniquely reconstructs any secret `s < params.botProd`. -/
theorem mignotteReconstruct_mignotteShare {n : ℕ} (params : MignotteParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s : ℕ) (hs : s < params.botProd) :
    mignotteReconstruct params T (fun i => mignotteShare params s i.val) = s :=
  chineseRemainderOfFinset_natCast params.modulus_coprime params.modulus_pos T <|
    hs.trans_le <|
      botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone params.threshold_le hT

end Mignotte

section AsmuthBloom

/-- Parameters for Asmuth–Bloom `(t, n)` CRT threshold secret sharing over `ZMod secretMod`. -/
structure AsmuthBloomParams (n : ℕ) where
  /-- Threshold `t` of shares required to reconstruct the secret (`1 ≤ t ≤ n`). -/
  threshold : ℕ
  /-- Non-triviality condition `1 ≤ threshold`. -/
  one_le_threshold : 1 ≤ threshold
  /-- Availability condition `threshold ≤ n`. -/
  threshold_le : threshold ≤ n
  /-- Secret modulus `p` (`0 < p`). -/
  secretMod : ℕ
  /-- Secret modulus is positive. -/
  secretMod_pos : 0 < secretMod
  /-- Strictly increasing pairwise coprime positive party moduli `m 0 < ⋯ < m (n - 1)`. -/
  modulus : Fin n → ℕ
  /-- All party moduli are positive. -/
  modulus_pos : ∀ i, 0 < modulus i
  /-- Party moduli are strictly increasing. -/
  modulus_strictMono : StrictMono modulus
  /-- Party moduli are pairwise coprime. -/
  modulus_coprime : Pairwise (Nat.Coprime on modulus)
  /-- Secret modulus `p` is coprime to every party modulus `m i`. -/
  secretMod_coprime : ∀ i, Nat.Coprime secretMod (modulus i)
  /-- Asmuth–Bloom gap condition: `p * ∏_{top (t - 1)} m_i < ∏_{bot t} m_i`. -/
  asmuth_bloom_cond :
    secretMod * topProd modulus (threshold - 1) (le_trans (Nat.sub_le _ 1) threshold_le) <
      botProd modulus threshold threshold_le

namespace AsmuthBloomParams

instance {n : ℕ} (params : AsmuthBloomParams n) : NeZero params.secretMod :=
  ⟨params.secretMod_pos.ne'⟩

instance {n : ℕ} (params : AsmuthBloomParams n) (i : Fin n) : NeZero (params.modulus i) :=
  ⟨(params.modulus_pos i).ne'⟩

/-- Minimum product of `params.threshold` party moduli. -/
@[expose] def botProd {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  SecretSharing.botProd params.modulus params.threshold params.threshold_le

/-- Maximum product of `params.threshold - 1` party moduli. -/
@[expose] def topProd {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  SecretSharing.topProd params.modulus (params.threshold - 1)
    (le_trans (Nat.sub_le _ 1) params.threshold_le)

/-- Random multiplier range `A := ⌊botProd / secretMod⌋` ensuring `s.val + α * p < botProd` for
every secret `s : ZMod secretMod` and `α < liftBound`. -/
@[expose] def liftBound {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  params.botProd / params.secretMod

theorem topProd_le_liftBound {n : ℕ} (params : AsmuthBloomParams n) :
    params.topProd ≤ params.liftBound :=
  (Nat.le_div_iff_mul_le params.secretMod_pos).mpr
    (mul_comm params.secretMod _ ▸ params.asmuth_bloom_cond.le)

theorem liftBound_pos {n : ℕ} (params : AsmuthBloomParams n) : 0 < params.liftBound :=
  lt_of_lt_of_le
    (Finset.prod_pos (s := (Finset.univ : Finset (Fin (params.threshold - 1))))
      fun _ _ => params.modulus_pos _)
    params.topProd_le_liftBound

instance {n : ℕ} (params : AsmuthBloomParams n) : NeZero params.liftBound :=
  ⟨params.liftBound_pos.ne'⟩

end AsmuthBloomParams

/-- Randomized integer lift `y = s.val + α.val * secretMod` used in Asmuth–Bloom sharing. -/
@[expose] def asmuthBloomLift {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) : ℕ :=
  s.val + α.val * params.secretMod

theorem asmuthBloomLift_lt_botProd {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    asmuthBloomLift params s α < params.botProd := by
  have hα : α.val < params.botProd / params.secretMod := α.isLt
  dsimp only [asmuthBloomLift]
  nlinarith [ZMod.val_lt s, Nat.div_mul_le_self params.botProd params.secretMod]

@[simp] theorem asmuthBloomLift_cast_secretMod {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    ((asmuthBloomLift params s α : ℕ) : ZMod params.secretMod) = s := by
  simp [asmuthBloomLift]

/-- Asmuth–Bloom share held by party `i`. -/
@[expose] def asmuthBloomShare {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) (i : Fin n) :
    ZMod (params.modulus i) :=
  ((asmuthBloomLift params s α : ℕ) : ZMod (params.modulus i))

/-- Distribution of shares observed by coalition `U` when sharing `s : ZMod params.secretMod` with
uniform randomness `α : Fin params.liftBound`. -/
noncomputable def asmuthBloomShareDist {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (s : ZMod params.secretMod) :
    PMF ((i : U) → ZMod (params.modulus i.val)) :=
  (PMF.uniformOfFintype (Fin params.liftBound)).map
    (fun α i => asmuthBloomShare params s α i.val)

/-- Distributional definition of `asmuthBloomShareDist` for rewriting without exposing its body. -/
theorem asmuthBloomShareDist_eq {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (s : ZMod params.secretMod) :
    asmuthBloomShareDist params U s =
      (PMF.uniformOfFintype (Fin params.liftBound)).map
        (fun (α : Fin params.liftBound) (i : U) => asmuthBloomShare params s α i.val) := by rfl

/-- Reconstruct a secret modulo `params.secretMod` from coalition `T`'s Asmuth–Bloom shares via
CRT. -/
noncomputable def asmuthBloomReconstruct {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (σ : (i : T) → ZMod (params.modulus i.val)) :
    ZMod params.secretMod :=
  ((Nat.chineseRemainderOfFinset (liftSharesToNat params.modulus T σ) params.modulus T
    (fun i _ => (params.modulus_pos i).ne')
    (params.modulus_coprime.set_pairwise _)).val : ZMod params.secretMod)

private theorem asmuthBloomReconstruct_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (y : ℕ) (hy : y < ∏ i ∈ T, params.modulus i) :
    asmuthBloomReconstruct params T (fun i => (y : ZMod (params.modulus i.val))) =
      (y : ZMod params.secretMod) :=
  congrArg Nat.cast
    (chineseRemainderOfFinset_natCast params.modulus_coprime params.modulus_pos T hy)

/-- **Asmuth–Bloom CRT Reconstruction**: any authorized coalition `T` (`params.threshold ≤ T.card`)
deterministically reconstructs `s`. -/
theorem asmuthBloomReconstruct_asmuthBloomShare {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    asmuthBloomReconstruct params T (fun i => asmuthBloomShare params s α i.val) = s := by
  have hlt := (asmuthBloomLift_lt_botProd params s α).trans_le <|
    botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone params.threshold_le hT
  exact (asmuthBloomReconstruct_of_lt params T _ hlt).trans (asmuthBloomLift_cast_secretMod ..)

/-- **Additive Homomorphism** when the sum of lifted secrets stays below
`∏ i ∈ T, params.modulus i`. -/
theorem asmuthBloomReconstruct_add_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (s₁ s₂ : ZMod params.secretMod) (α₁ α₂ : Fin params.liftBound)
    (hlt : asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂ <
      ∏ i ∈ T, params.modulus i) :
    asmuthBloomReconstruct params T
        (fun i => asmuthBloomShare params s₁ α₁ i.val + asmuthBloomShare params s₂ α₂ i.val) =
      s₁ + s₂ := by
  simpa only [asmuthBloomShare, Nat.cast_add, asmuthBloomLift_cast_secretMod] using
    asmuthBloomReconstruct_of_lt params T
      (asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂) hlt

/-- **Additive Homomorphism** over any authorized coalition `T` when the lifted sum stays below
`params.botProd`. -/
theorem asmuthBloomReconstruct_add {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s₁ s₂ : ZMod params.secretMod) (α₁ α₂ : Fin params.liftBound)
    (hlt : asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂ < params.botProd) :
    asmuthBloomReconstruct params T
        (fun i => asmuthBloomShare params s₁ α₁ i.val + asmuthBloomShare params s₂ α₂ i.val) =
      s₁ + s₂ :=
  asmuthBloomReconstruct_add_of_lt params T s₁ s₂ α₁ α₂
    (lt_of_lt_of_le hlt (botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone
      params.threshold_le hT))

/-! ### Statistical privacy bounds for Asmuth–Bloom -/

private def residueEquiv (M p : ℕ) (hcop : Nat.Coprime p M) (s : ℕ) : Equiv.Perm (ZMod M) :=
  let u := ZMod.unitOfCoprime p hcop
  { toFun := fun z => (s : ZMod M) + z * (u : ZMod M)
    invFun := fun z => (z - (s : ZMod M)) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)
    left_inv := fun z => by simp [mul_assoc]
    right_inv := fun z => by simp [mul_assoc] }

private theorem dist_map_perm_natCast_le_min {A M : ℕ} [NeZero A] [NeZero M]
    (e₁ e₂ : Equiv.Perm (ZMod M)) :
    let ν := (PMF.uniformOfFintype (Fin A)).map (fun α : Fin A => (α.val : ZMod M))
    dist (ν.map e₁) (ν.map e₂) ≤ ((min (A % M) (M - A % M) : ℕ) : ℝ) / (A : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  intro ν
  let toFin (e : Equiv.Perm (ZMod (m + 1))) : Fin (m + 1) ≃ ZMod (m + 1) := e
  let T (e : Equiv.Perm (ZMod (m + 1))) : Finset (ZMod (m + 1)) :=
    (Finset.Iio (⟨A % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 1))).map
      (toFin e).toEmbedding
  have hcard (e : Equiv.Perm (ZMod (m + 1))) : (T e).card = A % (m + 1) :=
    (Finset.card_map _).trans (Fin.card_Iio _)
  have hval (e : Equiv.Perm (ZMod (m + 1))) (z : ZMod (m + 1)) :
      ((ν.map e) z).toReal = ((A / (m + 1) + if z ∈ T e then 1 else 0 : ℕ) : ℝ) / A := by
    rw [Cslib.Probability.PMF.map_equiv_apply, Cslib.Probability.PMF.toReal_map_natCast_apply]
    simp only [T, Finset.mem_map_equiv, Finset.mem_Iio, Fin.lt_def]
    rfl
  have hsub : Finset.univ.filter (fun z => ((ν.map e₂) z).toReal < ((ν.map e₁) z).toReal) ⊆
      T e₁ \ T e₂ := fun z hz => by
    have hA : (0 : ℝ) < A := Nat.cast_pos.mpr (NeZero.pos A)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval,
      div_lt_div_iff_of_pos_right hA, Nat.cast_lt, add_lt_add_iff_left] at hz
    by_cases h₁ : z ∈ T e₁ <;> by_cases h₂ : z ∈ T e₂ <;> simp_all [Finset.mem_sdiff]
  rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  refine (Finset.sum_le_card_nsmul _ _ ((1 : ℝ) / A) fun z hz => ?_).trans ?_
  · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp (hsub hz)
    rw [hval, hval]
    simp [h₁, h₂, add_div]
  · rw [nsmul_eq_mul, mul_one_div]
    gcongr
    exact (Finset.card_le_card hsub).trans <|
      le_min ((Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard e₁))
        ((Finset.card_le_card (Finset.sdiff_eq_inter_compl (T e₁) (T e₂) ▸
          Finset.inter_subset_right)).trans_eq (by rw [Finset.card_compl, ZMod.card, hcard e₂]))

/-- **Statistical Privacy Bound (Exact Remainder Form)** for Asmuth–Bloom secret sharing: for any
coalition `U`, letting `M_U = ∏ i ∈ U, params.modulus i` and `A = params.liftBound`, the
statistical distance between the share distributions of any two secrets `s₁, s₂` is at most
`min (A % M_U) (M_U - A % M_U) / A`. -/
theorem asmuthBloom_dist_le_min {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (s₁ s₂ : ZMod params.secretMod) :
    let M_U := ∏ i ∈ U, params.modulus i
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((min (params.liftBound % M_U) (M_U - params.liftBound % M_U) : ℕ) : ℝ) /
        (params.liftBound : ℝ) := by
  intro M_U
  have : NeZero M_U := ⟨(Finset.prod_pos fun i _ => params.modulus_pos i).ne'⟩
  have hcop := Nat.coprime_prod_right_iff.mpr fun i (_ : i ∈ U) => params.secretMod_coprime i
  let ν := (PMF.uniformOfFintype (Fin params.liftBound)).map (fun α : Fin _ => (α.val : ZMod M_U))
  let post : ZMod M_U → ((i : U) → ZMod (params.modulus i.val)) := fun z i => ZMod.cast z
  have hfactor (s : ZMod params.secretMod) :
      asmuthBloomShareDist params U s =
        (ν.map (residueEquiv M_U params.secretMod hcop s.val)).map post := by
    rw [asmuthBloomShareDist, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun α => funext fun i => ?_)
    simp only [Function.comp_def, post, residueEquiv, Equiv.coe_fn_mk, ZMod.coe_unitOfCoprime,
      ← Nat.cast_mul, ← Nat.cast_add, asmuthBloomShare, asmuthBloomLift,
      ZMod.cast_natCast (Finset.dvd_prod_of_mem _ i.property)]
  rw [hfactor s₁, hfactor s₂]
  exact (Cslib.Probability.PMF.dist_map_le _ _ post).trans (dist_map_perm_natCast_le_min _ _)

/-- When `M_U` divides `params.liftBound`, coalition `U`'s share distribution is completely
independent of the secret. -/
theorem asmuthBloomShareDist_eq_of_dvd {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (hdvd : (∏ i ∈ U, params.modulus i) ∣ params.liftBound)
    (s₁ s₂ : ZMod params.secretMod) :
    asmuthBloomShareDist params U s₁ = asmuthBloomShareDist params U s₂ := by
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  simpa [Nat.mod_eq_zero_of_dvd hdvd] using asmuthBloom_dist_le_min params U s₁ s₂

/-- **Unauthorized-Coalition Statistical Privacy**: for any unauthorized coalition `U` with
`U.card < params.threshold`, the statistical distance on `U` is at most
`(params.topProd / 2) / params.liftBound`. -/
theorem asmuthBloom_dist_le_topProd_div_two_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (hU : U.card < params.threshold)
    (s₁ s₂ : ZMod params.secretMod) :
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((params.topProd / 2 : ℕ) : ℝ) / (params.liftBound : ℝ) := by
  have hMU : ∏ i ∈ U, params.modulus i ≤ params.topProd :=
    prod_le_topProd params.modulus_pos params.modulus_strictMono.monotone
      (le_trans (Nat.sub_le _ 1) params.threshold_le) (Nat.le_sub_one_of_lt hU)
  have hmod := Nat.mod_lt params.liftBound
    (Finset.prod_pos (s := U) fun i _ => params.modulus_pos i)
  refine (asmuthBloom_dist_le_min params U s₁ s₂).trans ?_
  gcongr
  exact min_le_iff.mpr (by omega)

end AsmuthBloom

end Cslib.Crypto.Protocols.SecretSharing
