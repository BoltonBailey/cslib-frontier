/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight.Core
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hybrid Decoupling Hops (Hops 1–3) for Tight `FO-notbot` QROM IND-CCA Security

This internal submodule proves the first three game hops of the tight `FO-notbot` QROM IND-CCA
proof, removing `dk.fallback` and `sk` from the coherent `(G, H, Decaps_≠c*)` oracle:

1. **Hop 1 (`advantage_foQrom_real_fb_le`)**: replacing implicit-rejection keys `H(dk.fallback, c)`
   with an independent table `Hq(c)` costs at most `2 · q / √|M|` via
   `advantage_o2h_multi_target_hiding`.
2. **Hop 2 (`foQromFbGame_eq_coupled`)**: swapping `H(m', c)` with `Hq(c)` on all accepted
   ciphertexts `c ≠ c*` gives an exact `PMF` identity between `foQromFbGame` and
   `foQromCoupledGame`.
3. **Hop 3 (`advantage_foQrom_coupled_keyless_le`)**: decomposing `S.coinTable` via
   `PMF.eq_coin_bind_filter` and `PMF.pi_bind` into good vs. failing coins removes `sk` from the
   oracle at cost `4 · q · √δ` for any `δ`-correct PKE (`ExplicitCoinPKE.DeltaCorrect δ`).

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFbGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromCoupledGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromKeylessGame`: the three intermediate hybrid
  games.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_real_fb_le`: Hop 1 bound.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFbGame_eq_coupled`: Hop 2 identity.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_coupled_keyless_le`: Hop 3 bound.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 1: Hybrid Games and Hops 1–2 -/

section Hop1And2

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- Hybrid 1 game (`O_fb`): replaces `H(dk.fallback, c)` on rejected ciphertexts `c ≠ c*` with
an independent ciphertext-indexed key table `Hq : CT → K`. -/
@[expose] noncomputable def foQromFbGame [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              fixedOracleGame step (A.alg ch) (A.norm_init ch).le
                (foFbOracle S pk sk cStar G H Hq) (A.acc ch)

/-- Hybrid 2 game (`O_coupled`): answers all `c ≠ c*` decapsulation queries from `Hq(c)` and
couples `H(m, c)` to `Hq(c)` when `c ≠ c*`, `Enc(pk, m; G(m)) = c`, and `Dec(sk, c) = some m`. -/
@[expose] noncomputable def foQromCoupledGame [DecidableEq M] [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              fixedOracleGame step (A.alg ch) (A.norm_init ch).le
                (foCoupledOracle S pk sk cStar G H Hq) (A.acc ch)

/-- Hybrid 3 game (`O_keyless`): completely independent of `sk` and `fallback`. -/
@[expose] noncomputable def foQromKeylessGame [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, _⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              fixedOracleGame step (A.alg ch) (A.norm_init ch).le
                (foKeylessOracle S pk cStar G H Hq) (A.acc ch)

private def foFbTargetSet [DecidableEq M] (fb : M) : Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with | .hashH m _ => decide (m = fb) | _ => false) = true

private theorem mem_foFbTargetSet [DecidableEq M] (fb : M) (q : FOQromQuery M CT) :
    q ∈ foFbTargetSet (CT := CT) fb ↔ ∃ c, q = .hashH fb c := by
  cases q with
  | hashG _ | decaps _ => simp [foFbTargetSet]
  | hashH m c =>
    simp only [foFbTargetSet, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h => ⟨c, h ▸ rfl⟩, fun ⟨_, h⟩ => (FOQromQuery.hashH.inj h).1⟩

private theorem foRealOracle_swap_agree_fb [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (fb : M) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
    let p := swapKeyTables pred (fun _ => fb) (H, Hq)
    ∀ q ∉ foFbTargetSet (CT := CT) fb,
      foRealOracle S ⟨sk, pk, fb⟩ cStar G p.1 q = foFbOracle S pk sk cStar G H Hq q := by
  intro pred p q hq
  cases q with
  | hashG _ => rfl
  | hashH m c =>
    have hm : m ≠ fb := fun h => hq ((mem_foFbTargetSet fb _).mpr ⟨c, h ▸ rfl⟩)
    simp [foRealOracle, foFbOracle, p, swapKeyTables, hm]
  | decaps c =>
    by_cases hc : c = cStar
    · simp [foRealOracle, foFbOracle, hc]
    · cases hdec : decT S.pke G pk sk c <;>
        simp [foRealOracle, foFbOracle, Scheme.decapsNotBot_eq, hc, hdec, p, swapKeyTables, pred]

private theorem advantage_foQrom_multi_target_hiding {Ω : Type} [Fintype Ω]
    [DecidableEq M] [DecidableEq CT]
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (ch : KEM.Challenge PK CT K)
    (H : FOQromQuery M CT → FOQromResp R K) (ν : PMF Ω)
    (G : Ω → FOQromQuery M CT → FOQromResp R K) (S : Ω → Finset (FOQromQuery M CT))
    (hagree : ∀ ω ∈ ν.support, ∀ q ∉ S ω, G ω q = H q) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmarg : ∀ q, (∑ ω : Ω, if q ∈ S ω then (ν ω).toReal else 0) ≤ (Real.toNNReal δ : ℝ≥0)) :
    (Game.advantage
      (ν.bind fun ω => fixedOracleGame step (A.alg ch) (A.norm_init ch).le (G ω) (A.acc ch))
      (fixedOracleGame step (A.alg ch) (A.norm_init ch).le H (A.acc ch)) : ℝ) ≤
      2 * (A.queryBound : ℝ) * Real.sqrt δ := by
  rw [bind_fixedOracleGame_eq_jointQromGame step ν G (fun _ => ()) (fun _ => A.alg ch)
    (fun _ => A.acc ch) (fun _ => (A.norm_init ch).le)]
  have h := NNReal.coe_le_coe.mpr <| advantage_o2h_multi_target_hiding step (A.alg ch)
    (A.norm_init ch).le H ν G S hagree hmarg (A.acc ch)
  have hq : ((A.alg ch).queries : ℝ) ≤ A.queryBound := Nat.cast_le.mpr (A.queries_le ch)
  exact (by simpa [Real.coe_sqrt, Real.coe_toNNReal _ hδ0] using h :
    _ ≤ 2 * ((A.alg ch).queries : ℝ) * Real.sqrt δ).trans (by gcongr)

private theorem advantage_foQrom_real_fb_pointwise [DecidableEq M] [DecidableEq CT] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool)
    (pk : PK) (sk : SK) (G : M → R) (H : M × CT → K) (Hq : CT → K) (mStar : M) (kRand : K) :
    let cStar := encT S.pke G pk mStar
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
    (Game.advantage
      ((Cslib.Probability.PMF.uniformOfFintype M).bind fun fb =>
        fixedOracleGame step (A.alg ch) (A.norm_init ch).le
          (foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
          (A.acc ch))
      (fixedOracleGame step (A.alg ch) (A.norm_init ch).le
        (foFbOracle S pk sk cStar G H Hq) (A.acc ch)) : ℝ) ≤
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by
  intro cStar ch pred
  let ν := Cslib.Probability.PMF.uniformOfFintype M
  have hmarg (q : FOQromQuery M CT) :
      (∑ fb : M, if q ∈ foFbTargetSet (CT := CT) fb then (ν fb).toReal else 0) ≤
        (Real.toNNReal (Fintype.card M : ℝ)⁻¹ : ℝ≥0) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    cases q with
    | hashG _ | decaps _ => simp [mem_foFbTargetSet]
    | hashH m c =>
      rw [sum_eq_single m (fun fb _ hne => by simp [mem_foFbTargetSet, hne.symm])
        (fun h => absurd (mem_univ m) h)]
      simp [mem_foFbTargetSet, ν, Cslib.Probability.PMF.uniformOfFintype_apply]
  exact (advantage_foQrom_multi_target_hiding step A ch (foFbOracle S pk sk cStar G H Hq) ν
    (fun fb => foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
    foFbTargetSet (fun fb _ => foRealOracle_swap_agree_fb S pk sk fb cStar G H Hq)
    (by positivity) hmarg).trans_eq (by rw [Real.sqrt_inv, div_eq_mul_inv])

private theorem foQromGame_swap_keyTables [DecidableEq M] [DecidableEq CT] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool)
    (pk : PK) (sk : SK) (G : M → R) (mStar fb : M) (kRand : K) :
    (S.keyTable (M × CT)).bind (fun H =>
      let cStar := encT S.pke G pk mStar
      let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
      fixedOracleGame step (A.alg ch) (A.norm_init ch).le
        (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch)) =
    (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
      let cStar := encT S.pke G pk mStar
      let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
      let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
      fixedOracleGame step (A.alg ch) (A.norm_init ch).le
        (foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
        (A.acc ch) := by
  let cStar := encT S.pke G pk mStar
  let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
  trans (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun _ =>
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
    fixedOracleGame step (A.alg ch) (A.norm_init ch).le
      (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch)
  · simp only [PMF.bind_const]
    rfl
  rw [bind_keyTable_swap S pred (fun _ => fb)]
  peel_binds H Hq
  simp only [swapKeyTables, pred, cStar, ne_eq, not_true_eq_false, false_and, decide_false,
    Bool.false_eq_true, ↓reduceIte]

/-- **Hop 1 (`foQromGame` → `foQromFbGame`)**: when `S.sampleMsg` is uniform on `M`, replacing
implicit-rejection keys `H(dk.fallback, c)` with `Hq(c)` costs at most `2 · q / √|M|`. -/
theorem advantage_foQrom_real_fb_le [DecidableEq CT]
    [Nonempty M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    (Game.advantage (foQromGame S step A b) (foQromFbGame S step A b) : ℝ) ≤
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by
  classical
  have hreal : foQromGame S step A b =
      (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ => S.coinTable.bind fun G =>
        (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
          (ProbComp.eval S.sampleMsg).bind fun fb => (S.keyTable (M × CT)).bind fun H =>
            let cStar := encT S.pke G pk mStar
            let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
            fixedOracleGame step (A.alg ch) (A.norm_init ch).le
              (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch) := by
    unfold foQromGame Scheme.keyGenNotBot
    pmf_swap
  rw [hreal, foQromFbGame]
  simp_rw [foQromGame_swap_keyTables S step A b]
  peel_binds keys G mStar kRand H Hq
  rw [hmsg]
  exact advantage_foQrom_real_fb_pointwise S step A b keys.1 keys.2 G H Hq mStar kRand

omit [Fintype M] [Fintype CT] in
private theorem foFbOracle_swap_eq_coupled [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (mDefault : M) :
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ (decT S.pke G pk sk c).isSome)
    let mOf : CT → M := fun c => (decT S.pke G pk sk c).getD mDefault
    let p := swapKeyTables pred mOf (H, Hq)
    foFbOracle S pk sk cStar G p.1 p.2 = foCoupledOracle S pk sk cStar G H Hq := by
  intro pred mOf p
  funext q
  cases q with
  | hashG _ => rfl
  | hashH m c =>
    dsimp only [foFbOracle, foCoupledOracle, p, swapKeyTables, pred, mOf]
    by_cases hcond : c ≠ cStar ∧ S.pke.encDet pk m (G m) = c ∧ S.pke.dec sk c = some m
    · rcases hcond with ⟨hc, henc, hdec⟩
      have hdecT : decT S.pke G pk sk c = some m := by simp [decT_eq, hdec, encT, henc]
      simp [hc, henc, hdec, hdecT]
    · have hnot : ¬ ((decide (c ≠ cStar ∧ (decT S.pke G pk sk c).isSome) = true) ∧
          m = (decT S.pke G pk sk c).getD mDefault) := by
        rintro ⟨h1, rfl⟩
        rw [decide_eq_true_eq] at h1
        rcases Option.isSome_iff_exists.mp h1.2 with ⟨m', hm'⟩
        simp only [hm', Option.getD_some] at hcond
        exact hcond ⟨h1.1, encT_of_decT_eq_some hm', dec_of_decT_eq_some hm'⟩
      rw [ite_eq_right hnot, ite_eq_right hcond]
  | decaps c =>
    by_cases hc : c = cStar
    · simp [foFbOracle, foCoupledOracle, hc]
    · dsimp only [foFbOracle, foCoupledOracle]
      rw [ite_eq_right hc, ite_eq_right hc]
      cases hdec : decT S.pke G pk sk c <;> simp [p, swapKeyTables, pred, mOf, hc, hdec]

/-- **Hop 2 (`foQromFbGame = foQromCoupledGame`)**: exact `PMF` identity via `bind_keyTable_swap`
exchanging `H(m', c)` and `Hq(c)` on all accepted ciphertexts `c ≠ c*`. -/
theorem foQromFbGame_eq_coupled [DecidableEq M] [DecidableEq CT]
    [Nonempty M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    foQromFbGame S step A b = foQromCoupledGame S step A b := by
  obtain ⟨mDefault⟩ := ‹Nonempty M›
  unfold foQromFbGame foQromCoupledGame
  pmf_hoist (ProbComp.eval S.sampleMsg)
  pmf_hoist (ProbComp.eval S.sampleKey)
  peel_binds kRand mStar keys G
  let cStar := encT S.pke G keys.1 mStar
  let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ (decT S.pke G keys.1 keys.2 c).isSome)
  let mOf : CT → M := fun c => (decT S.pke G keys.1 keys.2 c).getD mDefault
  rw [bind_keyTable_swap S pred mOf]
  peel_binds H Hq
  have hkey : (swapKeyTables pred mOf (H, Hq)).1 (mStar, encT S.pke G keys.1 mStar) =
      H (mStar, encT S.pke G keys.1 mStar) := by
    simp [swapKeyTables, pred, cStar]
  simp only [hkey]
  rw [foFbOracle_swap_eq_coupled S keys.1 keys.2 (encT S.pke G keys.1 mStar) G H Hq mDefault]

end Hop1And2

/-! ### Section 2: Hop 3 (`foCoupledOracle` → `foKeylessOracle`, Decryption-Failure Decoupling) -/

section Hop3

variable {PK SK M R CT K V W : Type}

private theorem goodEvent_pos_of_fail_lt_one (P : ExplicitCoinPKE PK SK M R CT)
    (pk : PK) (sk : SK) (m : M) (h : P.msgFailProb pk sk m < 1) :
    ∃ r ∈ {r | P.dec sk (P.encDet pk m r) = some m}, r ∈ (ProbComp.eval P.sampleCoins).support := by
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval P.sampleCoins)
    {r | P.dec sk (P.encDet pk m r) = some m}
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp
    (by linarith [show ((ProbComp.eval P.sampleCoins).toOuterMeasure
      {r | P.dec sk (P.encDet pk m r) = some m}ᶜ).toReal = P.msgFailProb pk sk m from rfl])

private theorem pi_coin_mix [Fintype M] [Finite R]
    (μGood μBad : M → PMF R) (p : M → I) :
    PMF.pi (fun m => (Cslib.Probability.PMF.coin (p m)).bind fun f =>
        if f then μBad m else μGood m) =
      (PMF.pi μGood).bind fun Gg => (PMF.pi μBad).bind fun Gb =>
        (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).map fun flag m =>
          if flag m then Gb m else Gg m := by
  have hcoord (m : M) :
      ((Cslib.Probability.PMF.coin (p m)).bind fun f => if f then μBad m else μGood m) =
        (μGood m).bind fun g => (μBad m).bind fun b =>
          (Cslib.Probability.PMF.coin (p m)).map fun f => if f then b else g := by
    have hsw : ((μGood m).bind fun g => (μBad m).bind fun b =>
          (Cslib.Probability.PMF.coin (p m)).map fun f => if f then b else g) =
        (Cslib.Probability.PMF.coin (p m)).bind fun f => (μGood m).bind fun g =>
          (μBad m).bind fun b => PMF.pure (if f then b else g) := by
      pmf_swap
    rw [hsw]
    congr 1 with f
    cases f <;> simp
  simp_rw [hcoord, Cslib.Probability.PMF.pi_bind, Cslib.Probability.PMF.pi_map]

private theorem foCoupled_eq_foKeyless_on_good [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (mStar : M) (rStar : R)
    (Gg : M → R) (hGg : ∀ m, S.pke.dec sk (S.pke.encDet pk m (Gg m)) = some m)
    (H : M × CT → K) (Hq : CT → K) :
    let cStar := S.pke.encDet pk mStar rStar
    let G0 := Function.update Gg mStar rStar
    foCoupledOracle S pk sk cStar G0 H Hq = foKeylessOracle S pk cStar G0 H Hq := by
  funext q
  cases q with
  | hashG _ | decaps _ => rfl
  | hashH m c =>
    dsimp only [foCoupledOracle, foKeylessOracle]
    by_cases h : c ≠ S.pke.encDet pk mStar rStar ∧
        S.pke.encDet pk m (Function.update Gg mStar rStar m) = c
    · have hm : m ≠ mStar := fun h' => h.1 (by simpa [h'] using h.2.symm)
      have hdec : S.pke.dec sk c = some m := h.2 ▸ Function.update_of_ne hm rStar Gg ▸ hGg m
      simp only [h.2, hdec, and_self]
    · have h' : ¬ (c ≠ S.pke.encDet pk mStar rStar ∧
          S.pke.encDet pk m (Function.update Gg mStar rStar m) = c ∧ S.pke.dec sk c = some m) :=
        fun ⟨a, b, _⟩ => h ⟨a, b⟩
      simp only [h, h', ↓reduceIte]

private def foBadFlagSet [Fintype M] [Fintype CT] (flag : M → Bool) : Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with | .hashG m => flag m | .hashH m _ => flag m | .decaps _ => false) = true

private theorem foBadFlagSet_marginal [Fintype M] [Fintype CT] [DecidableEq M] [DecidableEq CT]
    [Nonempty M] (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) (q : FOQromQuery M CT) :
    let p : M → I := fun m =>
      ⟨P.msgFailProb pk sk m, P.msgFailProb_nonneg pk sk m, P.msgFailProb_le_one pk sk m⟩
    let ν := PMF.pi fun m => Cslib.Probability.PMF.coin (p m)
    (∑ flag : M → Bool, if q ∈ foBadFlagSet (CT := CT) flag then (ν flag).toReal else 0) ≤
      (Real.toNNReal (P.keyPairMaxFailProb pk sk) : ℝ≥0) := by
  intro p ν
  rw [Real.coe_toNNReal _ (P.keyPairMaxFailProb_nonneg pk sk)]
  have hle (m : M) : (∑ flag : M → Bool, if flag m = true then (ν flag).toReal else 0) ≤
      P.keyPairMaxFailProb pk sk := by
    have h := (Cslib.Probability.PMF.sum_map_mul ν (· m) (fun b => if b then (1 : ℝ) else 0)).symm
    rw [Cslib.Probability.PMF.pi_map_eval, Fintype.sum_bool] at h
    exact (by simpa [Cslib.Probability.PMF.coin_apply_toReal] using h : _ = P.msgFailProb pk sk m)
      |>.le.trans (Finset.le_sup' (fun m => P.msgFailProb pk sk m) (mem_univ m))
  cases q with
  | decaps _ => simp [foBadFlagSet, ExplicitCoinPKE.keyPairMaxFailProb_nonneg]
  | hashG m => simpa [foBadFlagSet] using hle m
  | hashH m _ => simpa [foBadFlagSet] using hle m

private theorem advantage_flag_oracle_hiding [Fintype M] [Fintype CT] [Fintype V]
    [Fintype W] [DecidableEq M] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (ch : KEM.Challenge PK CT K)
    (pk : PK) (sk : SK) (mStar : M) (rStar : R) (Gg Gb : M → R)
    (mk : (M → R) → FOQromQuery M CT → FOQromResp R K)
    (hmk : ∀ G₁ G₂ q, (match q with | .decaps _ => True | .hashG m | .hashH m _ => G₁ m = G₂ m) →
      mk G₁ q = mk G₂ q) :
    let p : M → I := fun m =>
      ⟨S.pke.msgFailProb pk sk m, S.pke.msgFailProb_nonneg .., S.pke.msgFailProb_le_one ..⟩
    let ν := PMF.pi fun m => Cslib.Probability.PMF.coin (p m)
    let Gof (flag : M → Bool) :=
      Function.update (fun m => if flag m then Gb m else Gg m) mStar rStar
    (Game.advantage
      (ν.bind fun flag => fixedOracleGame step (A.alg ch) (A.norm_init ch).le
        (mk (Gof flag)) (A.acc ch))
      (fixedOracleGame step (A.alg ch) (A.norm_init ch).le
        (mk (Function.update Gg mStar rStar)) (A.acc ch)) : ℝ) ≤
      2 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := by
  classical
  intro p ν Gof
  exact advantage_foQrom_multi_target_hiding step A ch (mk (Function.update Gg mStar rStar)) ν
    (fun flag => mk (Gof flag)) foBadFlagSet (fun flag _ q hq => hmk _ _ q <| by
      cases q with | decaps _ => trivial | hashG m | hashH m _ =>
        by_cases hm : m = mStar <;> simp [Gof, hm, by simpa [foBadFlagSet] using hq])
    (S.pke.keyPairMaxFailProb_nonneg pk sk) (foBadFlagSet_marginal S.pke pk sk)

private theorem fo_coinTable_resample_mix [Fintype M] [Fintype CT] [Fintype V] [Fintype W]
    [DecidableEq M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK)
    (μGood μBad : M → PMF R) (p : M → I)
    (hcoin : S.coinTable = (PMF.pi μGood).bind fun Gg => (PMF.pi μBad).bind fun Gb =>
      (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).map fun flag m =>
        if flag m then Gb m else Gg m)
    (mk : CT → (M → R) → (M × CT → K) → (CT → K) → FOQromQuery M CT → FOQromResp R K) :
    (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
      (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := encT S.pke G pk mStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        fixedOracleGame step (A.alg ch) (A.norm_init ch).le (mk cStar G H Hq) (A.acc ch)) =
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
      (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleKey).bind fun kRand => (PMF.pi μGood).bind fun Gg =>
          (PMF.pi μBad).bind fun Gb =>
            (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).bind fun flag =>
              let cStar := S.pke.encDet pk mStar rStar
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
              let G := Function.update (fun m => if flag m then Gb m else Gg m) mStar rStar
              fixedOracleGame step (A.alg ch) (A.norm_init ch).le (mk cStar G H Hq) (A.acc ch) := by
  rw [foQrom_resample_coinTable]
  peel_binds mStar rStar
  rw [hcoin]
  pmf_swap

private theorem advantage_coupled_keyless_fixed_keys [Fintype M] [Fintype CT] [Fintype V]
    [Fintype W] [DecidableEq M] [DecidableEq CT] [Nonempty M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK) (sk : SK) :
    (Game.advantage
      (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          fixedOracleGame step (A.alg ch) (A.norm_init ch).le
            (foCoupledOracle S pk sk cStar G H Hq) (A.acc ch))
      (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          fixedOracleGame step (A.alg ch) (A.norm_init ch).le
            (foKeylessOracle S pk cStar G H Hq) (A.acc ch)) : ℝ) ≤
      4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := by
  classical
  by_cases hgood : ∀ m : M, S.pke.msgFailProb pk sk m < 1
  · let μ := ProbComp.eval S.pke.sampleCoins
    let μGood (m : M) := μ.filter {r | S.pke.dec sk (S.pke.encDet pk m r) = some m}
      (goodEvent_pos_of_fail_lt_one S.pke pk sk m (hgood m))
    let μBad (m : M) := if hb : ∃ r ∈ {r | S.pke.dec sk (S.pke.encDet pk m r) = some m}ᶜ,
      r ∈ μ.support then μ.filter _ hb else μGood m
    let p (m : M) : I :=
      ⟨S.pke.msgFailProb pk sk m, S.pke.msgFailProb_nonneg .., S.pke.msgFailProb_le_one ..⟩
    have hcoin := (congrArg PMF.pi (funext fun m => Cslib.Probability.PMF.eq_coin_bind_filter μ _
      (goodEvent_pos_of_fail_lt_one S.pke pk sk m (hgood m)) (μBad m) (fun hb => dite_eq_left hb)
      rfl)).trans (pi_coin_mix μGood μBad p)
    rw [fo_coinTable_resample_mix S step A b pk μGood μBad p hcoin (foCoupledOracle S pk sk),
      fo_coinTable_resample_mix S step A b pk μGood μBad p hcoin (foKeylessOracle S pk)]
    peel_binds mStar rStar H Hq kRand Gg Gb
    have hGg (m : M) := ((PMF.mem_support_filter_iff ..).mp
      ((Cslib.Probability.PMF.mem_support_pi_iff μGood Gg).mp Gg_mem m)).1
    let cStar := S.pke.encDet pk mStar rStar
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
    have h1 := foCoupled_eq_foKeyless_on_good S pk sk mStar rStar Gg hGg H Hq ▸
      advantage_flag_oracle_hiding S step A ch pk sk mStar rStar Gg Gb
        (foCoupledOracle S pk sk cStar · H Hq)
        (fun _ _ q h => by cases q <;> simp [foCoupledOracle, h])
    have h2 := advantage_flag_oracle_hiding S step A ch pk sk mStar rStar Gg Gb
      (foKeylessOracle S pk cStar · H Hq) (fun _ _ q h => by cases q <;> simp [foKeylessOracle, h])
    game_trans (fixedOracleGame step (A.alg ch) (A.norm_init ch).le
      (foKeylessOracle S pk cStar (Function.update Gg mStar rStar) H Hq) (A.acc ch)) using [h1, h2]
  · obtain ⟨m₀, hm₀⟩ := not_forall.mp hgood
    rcases Nat.eq_zero_or_pos A.queryBound with hq | hq
    · peel_binds G H Hq mStar kRand
      rw [fixedOracleGame_eq_of_queries_zero step _ _
        (Nat.eq_zero_of_le_zero (hq ▸ A.queries_le _)) _ _ _, Game.advantage_self, NNReal.coe_zero]
      positivity
    · have : (1 : ℝ) ≤ A.queryBound := by exact_mod_cast hq
      have : 1 ≤ Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := Real.sqrt_one ▸
        Real.sqrt_le_sqrt ((not_lt.mp hm₀).trans (Finset.le_sup' _ (mem_univ m₀)))
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans (by nlinarith)

/-- **Hop 3 (`foQromCoupledGame` → `foQromKeylessGame`)**: decoupling the secret key `sk` from
the coupled oracle costs at most `4 · q · √δ` for any `δ`-correct PKE. -/
theorem advantage_foQrom_coupled_keyless_le [Fintype M] [Fintype CT] [Fintype V] [Fintype W]
    [DecidableEq M] [DecidableEq CT] [Nonempty M] [Finite R] [Finite K] [Finite PK] [Finite SK]
    (S : Scheme PK SK M R CT K) {δ : ℝ} (hδ : S.pke.DeltaCorrect δ)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    (Game.advantage (foQromCoupledGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
      4 * (A.queryBound : ℝ) * Real.sqrt δ := by
  have : Fintype PK := Fintype.ofFinite PK
  have : Fintype SK := Fintype.ofFinite SK
  have hjen := Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum (ProbComp.eval S.pke.keyGen)
    (f := fun keys => S.pke.keyPairMaxFailProb keys.1 keys.2) 1
    (fun _ => S.pke.keyPairMaxFailProb_nonneg ..) (fun _ => S.pke.keyPairMaxFailProb_le_one ..)
  rw [ExplicitCoinPKE.DeltaCorrect, ProbComp.expect, tsum_fintype] at hδ
  ennreal_to_real at hδ
  simp only [ENNReal.toReal_ofReal (S.pke.keyPairMaxFailProb_nonneg ..)] at hδ
  rw [foQromCoupledGame, foQromKeylessGame, ← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono (by rw [tsum_fintype]; finiteness)
    (Game.coe_advantage_bind_le_affine_tsum (ProbComp.eval S.pke.keyGen) _ _ (b := 0)
      (c := ENNReal.ofReal (4 * (A.queryBound : ℝ)))
      (err := fun keys => ENNReal.ofReal (Real.sqrt (S.pke.keyPairMaxFailProb keys.1 keys.2)))
      fun keys _ => by
        rw [zero_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal
          (advantage_coupled_keyless_fixed_keys S step A b keys.1 keys.2))).trans ?_
  rw [zero_add, tsum_fintype]
  ennreal_to_real
  rw [tsum_fintype, tsum_fintype] at hjen
  exact mul_le_mul_of_nonneg_left (hjen.trans (Real.sqrt_le_sqrt hδ)) (by positivity)

end Hop3

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
