/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for Packed BFV BSGS Linear Transforms

Extends `bfv_batchEquiv_decrypt_fullLinear`
(`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean`) with probabilistic
decoding-error games, sub-Gaussian tail bounds, and exact `= 1` noise-shift failure at the true
transformed slot vector over the `2 × (2 ^ m / 2)` CRT slot encoding (`batchEquiv`) (background:
[FanVercauteren2012], [GentryHaleviSmart2012], [GentryHaleviSmart2012b], [Hoeffding1963],
[SmartVercauteren2014], [Vershynin2018]):

1. **Evaluation-key law and decoding-error game** (`bfvFullLinearKeyLaw`,
   `bfvFullLinearDecodeErrorGame`): samples an RLWE secret `s` from `sRLWELaw`, a uniform mask `a`
   and input noise `v` from `inErrLaw`, and the `(n₁ - 1) + (n₂ - 1) + 1` active baby-step
   (`τ_{5 ^ (j + 1)}`), giant-step (`τ_{5 ^ ((i + 1) * n₁)}`), and row-swap (`τ_{2 * 2 ^ m - 1}`)
   key-switching keys via `RLWE.kskLaw`;
   encrypts `(batchEquiv hm ζ hprim).symm u` via `BFV.encrypt`, runs `fullLinear`, decrypts with
   `BFV.decrypt t s`, decodes slots via `batchEquiv hm ζ hprim`, and outputs `true` iff the decoded
   slot array differs from `expected`.
2. **General four-source tail bound** (`succProbability_bfvFullLinearDecodeErrorGame_le`): under
   `n₂ * n₁ = 2 ^ m / 2`, `q ≤ 2 ^ (ℓ * b)`, valid diagonal lifts bounded by `B_d`, and the BFV
   `fullLinear` decryption margin, failure to recover `∑ row', (M row row').mulVec (u row') col`
   has probability at most `δ_in + (∑ j, ℓ * δ_baby j) + (∑ i, ℓ * δ_giant i) + ℓ * δ_swap`.
3. **Sub-Gaussian specialization**
   (`succProbability_bfvFullLinearDecodeErrorGame_le_of_subgaussian`):
   bounds the four error sources via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` when input and
   key-switching error coefficients are drawn independently from finite sub-Gaussian laws.
4. **Noise-shift failure at the true output**
   (`succProbability_bfvFullLinearDecodeErrorGame_shift_eq_one`): adding a `BFV.delta`-scaled input
   error shift `Δ • (plainLift m' - plainLift m)` with `M u' ≠ M u` forces exact failure probability
   `1` at the true target `expected := M u` whenever the base input and key-switching errors stay
   within `(B_v, B_ksk)`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` (deterministic
  `fullLinear` noise bounds and `bfv_batchEquiv_decrypt_fullLinear`) and reuses
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean` (`toOuterMeasure_kskLaw_bind_le`,
  `toOuterMeasure_pi_kskLaw_bind_le`) and `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`
  (`toOuterMeasure_polyOfCoeffLaw_le`) without re-implementing `kskLaw` tail peeling.
* `bfvFullLinearKeyLaw` samples only the `(n₁ - 1) + (n₂ - 1) + 1` active key-switching keys
  (`Fin (n₁ - 1)` baby-step keys at shifts `5 ^ (j + 1)`, `Fin (n₂ - 1)` giant-step keys at shifts
  `5 ^ ((i + 1) * n₁)`, and one row-swap key at `2 * 2 ^ m - 1`) via `Probability.PMF.pi` and fills
  the unused shift-`0` slots deterministically with `⟨fun _ => ⟨0, 0⟩⟩`, since `rotStep` skips key
  switching at shift `0`. This works for all `n₁, n₂ : ℕ` (including `0` and `1`) and avoids dead
  shift-`0` hypotheses and phantom tail terms.
* `succProbability_bfvFullLinearDecodeErrorGame_le_of_subgaussian` takes `σ_in, σ_baby, σ_giant,
  σ_swap : ℝ≥0` with no positivity side condition: at `σ = 0`, Lean's division-by-zero convention
  yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF`.
* Computational security (RLWE / circular key-switching key hiding), BGV/CKKS variants, hoisting,
  and prime-power plaintext moduli are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.bfvFullLinearKeyLaw`: product distribution over baby-step,
  giant-step, and row-swap key-switching keys for `fullLinear`.
* `Cslib.Crypto.RLWE.SlotBatching.bfvFullLinearDecodeErrorGame`: probabilistic decoding-error game
  for packed BFV `fullLinear` against target slot vector `expected`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvFullLinearDecodeErrorGame_le`: general
  four-source tail union bound on decoding failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvFullLinearDecodeErrorGame_le_of_subgaussian`:
  exponential tail bound under independent sub-Gaussian input and key-switching error coefficients.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvFullLinearDecodeErrorGame_shift_eq_one`: exact
  `= 1` decoding-failure probability at the true transformed slot vector under a `BFV.delta`-scaled
  input error shift.

## References

Background references only.

* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 465--482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, Springer, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Key-Generation Law and Decoding-Error Game -/

/-- Product distribution over the `(n₁ - 1) + (n₂ - 1) + 1` active baby-step (`τ_{5 ^ (j + 1)}`),
giant-step (`τ_{5 ^ ((i + 1) * n₁)}`), and row-swap (`τ_{2 * 2 ^ m - 1}`) key-switching keys for
`fullLinear` under RLWE secret `s`, generated independently via `RLWE.kskLaw`; unused shift-`0`
slots are filled deterministically with `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def bfvFullLinearKeyLaw {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((Fin n₁ → KeySwitchKey (2 ^ m) q ℓ) ×
      (Fin n₂ → KeySwitchKey (2 ^ m) q ℓ) × KeySwitchKey (2 ^ m) q ℓ) := do
  let babyAct ← Probability.PMF.pi fun j : Fin (n₁ - 1) =>
    kskLaw ℓ b ((babyErrLaw j).map (castPoly (q := q))) s
      (galoisAutomorph (5 ^ (j.val + 1)) (Odd.pow odd_five) s)
  let giantAct ← Probability.PMF.pi fun i : Fin (n₂ - 1) =>
    kskLaw ℓ b ((giantErrLaw i).map (castPoly (q := q))) s
      (galoisAutomorph (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) s)
  let swapKey ← kskLaw ℓ b (swapErrLaw.map (castPoly (q := q))) s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  pure
    (fun j : Fin n₁ =>
      if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩,
     fun i : Fin n₂ =>
      if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩,
     swapKey)

/-- Probabilistic decoding-error game for packed BFV `fullLinear`: samples an RLWE secret `s` from
`sRLWELaw`, a uniform ciphertext mask `a`, input noise `v` from `inErrLaw`, and evaluation keys from
`bfvFullLinearKeyLaw`; encrypts `(batchEquiv hm ζ hprim).symm u`, applies `fullLinear` with integer
diagonal lifts `diagSame` and `diagCross`, decrypts via `BFV.decrypt t s` and `batchEquiv`, and
outputs `true` iff the decoded slot array differs from `expected`. -/
@[expose] noncomputable def bfvFullLinearDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let ⟨babyKeys, giantKeys, swapKey⟩ ←
    bfvFullLinearKeyLaw b ℓ n₁ n₂ s babyErrLaw giantErrLaw swapErrLaw
  let ct := BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)
  let out := fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t s out) ≠ expected))

/-! ### 2. Shared Private Tail Helper -/

private theorem toOuterMeasure_bfvFullLinearGame_le {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (ev : Set Bool)
    (δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0) (δ_swap : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hmargin : 2 * (t * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (hev : decide ((fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col) ≠ expected) ∉
      ev) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw babyErrLaw giantErrLaw
        swapErrLaw diagSame diagCross u expected).toOuterMeasure ev ≤
      ((δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap : ℝ≥0) : ENNReal) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  dsimp only
  rw [bfvFullLinearDecodeErrorGame]
  simp only [bfvFullLinearKeyLaw, pmf_norm, add_assoc]
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ev
      (((∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        ((∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap) : ℝ≥0) : ENNReal)
      fun v _ hv => ?_).trans (add_le_add hin le_rfl)
  refine toOuterMeasure_pi_kskLaw_bind_le b B_ksk babyErrLaw (fun _ => s) _ δ_baby hbaby ev _
      fun babyAct hb =>
    toOuterMeasure_pi_kskLaw_bind_le b B_ksk giantErrLaw (fun _ => s) _ δ_giant hgiant ev _
      fun giantAct hg => ?_
  simpa only [add_zero] using
    toOuterMeasure_kskLaw_bind_le swapErrLaw s _ hswap ev _ (errRest := 0) fun swapKey hsw => by
      choose e_baby_act hbaby_ksk hbaby_bd using hb
      choose e_giant_act hgiant_ksk hgiant_bd using hg
      obtain ⟨e_swap, hswap_ksk, hswap_bd⟩ := hsw
      let babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ :=
        fun j => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩
      let giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ :=
        fun i => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩
      let e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m) :=
        fun j => if h : j.val = 0 then 0 else e_baby_act ⟨j.val - 1, by omega⟩
      let e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m) :=
        fun i => if h : i.val = 0 then 0 else e_giant_act ⟨i.val - 1, by omega⟩
      have hdec : batchEquiv hm ζ hprim (BFV.decrypt t s (fullLinear b ℓ n₁ n₂ babyKeys giantKeys
          swapKey diagSame diagCross (BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)))) =
          fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col :=
        funext fun row => funext fun col =>
          bfv_batchEquiv_decrypt_fullLinear hm ζ hprim hn hq s babyKeys e_baby
            (fun j k idx => by
              dsimp only [e_baby]
              split_ifs
              · simp
              · exact hbaby_bd _ k idx)
            giantKeys e_giant
            (fun i k idx => by
              dsimp only [e_giant]
              split_ifs
              · simp
              · exact hgiant_bd _ k idx)
            (fun j hj => by
              simpa only [babyKeys, e_baby, dite_eq_right hj,
                Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using hbaby_ksk ⟨j.val - 1, by omega⟩)
            (fun i hi => by
              have hi0 : i.val ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left hi
              simpa only [giantKeys, e_giant, dite_eq_right hi0,
                Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hgiant_ksk ⟨i.val - 1, by omega⟩)
            swapKey e_swap hswap_ksk hswap_bd M diagSame diagCross hSame_mod hCross_mod hSame_bd
            hCross_bd _ u v (BFV.phase_encrypt t s a v _) (not_not.mp hv) hmargin row col
      dsimp only [babyKeys, giantKeys] at hdec
      rw [PMF.toOuterMeasure_pure_apply, hdec, ite_eq_right hev, ENNReal.coe_zero]

/-! ### 3. General, Sub-Gaussian, and Noise-Shift Theorems -/

/-- General four-source tail bound for `bfvFullLinearDecodeErrorGame`: under `n₂ * n₁ = 2 ^ m / 2`,
`q ≤ 2 ^ (ℓ * b)`, valid `B_d`-bounded diagonal lifts, and the BFV `fullLinear` decryption margin,
the probability that the decoded slot vector differs from
`fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col` is at most
`δ_in + (∑ j, ℓ * δ_baby j) + (∑ i, ℓ * δ_giant i) + ℓ * δ_swap`. -/
theorem succProbability_bfvFullLinearDecodeErrorGame_le {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0) (δ_swap : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw babyErrLaw giantErrLaw
        swapErrLaw diagSame diagCross u
        (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col)).succProbability ≤
      δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_bfvFullLinearGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_v hn hq sRLWELaw
      inErrLaw babyErrLaw giantErrLaw swapErrLaw M diagSame diagCross hSame_mod hCross_mod hSame_bd
      hCross_bd u _ {true} δ_in δ_baby δ_giant δ_swap hin hbaby hgiant hswap hmargin (by simp))

/-- Sub-Gaussian specialization for `bfvFullLinearDecodeErrorGame`: when input, baby-step,
giant-step, and row-swap error polynomial coefficients are drawn independently from finite
sub-Gaussian laws with variance proxies `σ_in ^ 2`, `σ_baby ^ 2`, `σ_giant ^ 2`, and `σ_swap ^ 2`,
failure probability is bounded by the weighted sum of `2 ^ m * (2 * exp (-(B + 1)² / (2 * σ²)))`
tails via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`. -/
theorem succProbability_bfvFullLinearDecodeErrorGame_le_of_subgaussian
    {m t q : ℕ} [Fact t.Prime]
    {Ω_in Ω_baby Ω_giant Ω_swap : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [Finite Ω_swap] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (hsub_swap :
      ∀ r, HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap r).toMeasure)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hmargin : 2 * (t * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j =>
          (Probability.PMF.pi (μ_baby j)).map fun ω => Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun r => val_swap (ω r))
        diagSame diagCross u
        (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col)).succProbability ≤
      tail B_v σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) +
        (ℓ : ℝ≥0) * tail B_ksk σ_swap := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bfvFullLinearDecodeErrorGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_v hn hq
      sRLWELaw _ _ _ _ M diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd u hmargin _
      (fun _ => _) (fun _ => _) _
      (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v hsub_in)
      (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby B_ksk (hsub_baby j))
      (fun i => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant B_ksk (hsub_giant i))
      (toOuterMeasure_polyOfCoeffLaw_le μ_swap val_swap σ_swap B_ksk hsub_swap)

/-- Exact `= 1` decoding-failure probability at the true transformed slot vector under a
`BFV.delta`-scaled input error shift: when `M u' ≠ M u` and the base input and key-switching errors
are supported within `(B_v, B_ksk)`, shifting `inErrLaw` by
`BFV.delta q t • (plainLift m' - plainLift m)` causes every supported execution to decrypt to
`M u' ≠ M u` against `expected := M u`. -/
theorem succProbability_bfvFullLinearDecodeErrorGame_shift_eq_one {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hne : (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u' row') col) ≠
      fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col)
    (hmargin : 2 * (t * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
    (bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw (inErrLaw.map (shift + ·))
        babyErrLaw giantErrLaw swapErrLaw diagSame diagCross u
        (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col)).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  dsimp only
  have henc (s a : Negacyclic (ZMod q) (2 ^ m)) (v : Negacyclic ℤ (2 ^ m)) :
      BFV.encrypt t s a ((BFV.delta q t : ℤ) • (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
          BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + v) ((batchEquiv hm ζ hprim).symm u) =
        BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u') := by
    simp only [BFV.encrypt]
    congr 3
    rw [smul_sub]
    abel
  have hgame : bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw
        (inErrLaw.map ((BFV.delta q t : ℤ) • (BFV.plainLift ((batchEquiv hm ζ hprim).symm u') -
          BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) + ·))
        babyErrLaw giantErrLaw swapErrLaw diagSame diagCross u
        (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col) =
      bfvFullLinearDecodeErrorGame hm ζ hprim b ℓ n₁ n₂ sRLWELaw inErrLaw
        babyErrLaw giantErrLaw swapErrLaw diagSame diagCross u'
        (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col) := by
    simp only [bfvFullLinearDecodeErrorGame, pmf_norm, PMF.bind_map, henc]
  rw [hgame]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_bfvFullLinearGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_v hn hq sRLWELaw inErrLaw
      babyErrLaw giantErrLaw swapErrLaw M diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd
      u' (fun row col => ∑ row' : Fin 2, (M row row').mulVec (u row') col) {false} 0 (fun _ => 0)
      (fun _ => 0) 0 hin hbaby hgiant hswap hmargin
      (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne,
        not_false_eq_true])

/-! ### 4. Concrete `m = 3` (`8`-Slot, `n₁ = n₂ = 2` BSGS) Non-Degenerate Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private def witM : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  ![![![![1, 2, 0, 3], ![4, 1, 5, 0], ![0, 6, 2, 1], ![7, 0, 1, 3]],
      ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![2, 0, 0, 0]]],
    ![![![1, 0, 1, 0], ![0, 1, 0, 1], ![2, 0, 1, 0], ![0, 2, 0, 1]],
      ![![2, 1, 0, 0], ![0, 2, 1, 0], ![0, 0, 2, 1], ![1, 0, 0, 2]]]]

private def witU : Fin 2 → Fin 4 → ZMod 17 := ![![2, 5, 1, 3], ![1, 4, 0, 2]]

private def witU' : Fin 2 → Fin 4 → ZMod 17 := ![![3, 5, 1, 3], ![1, 4, 0, 2]]

private theorem wit_margin :
    2 * (17 * (2 * (2 * 2 * 2 ^ 3 * 16 * 4) +
        (2 * bsgsKsFactor (2 ^ 3) 2 2 16 + 2 * 2 * 2 ^ 3 * 16) *
          (7 * 2 ^ 3 * (2 ^ 4 - 1) * 4)) +
        (2 ^ 28 % 17) * (2 * (2 * 2 * 2 ^ 3 * 16 * (17 - 1)))) < 2 ^ 28 := by
  unfold bsgsKsFactor
  decide

private theorem wit_coin_tail_zero :
    ((Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun r => witCoinVal (ω r)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (4 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  refine hbad fun i => ?_
  dsimp only [witCoinVal, Negacyclic.coeffs_ofCoeffs]
  cases ω i
  · norm_num
  · norm_num

/-- Non-degenerate strictly `< 1` sub-Gaussian witness for packed BFV `fullLinear` at `m = 3`
(`8` slots, `2 × 4` hypercube, `n₁ = n₂ = 2` nontrivial baby and giant steps plus row swap),
`t = 17`, `ζ = 3`, `q = 2 ^ 28` (`q % 17 = 16`), `b = 4`, `ℓ = 7`, `B_d = 16`, `B_v = B_ksk = 4`,
`σ = 1`, uniform RLWE secret, fair `±1` coin errors, non-diagonal cross-row-mixing matrix `witM`,
and nonzero transformed slot `(witM * witU) 0 0 = 8 ≠ 0`. -/
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let coinLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoinVal (ω r)
    let diagSame i j :=
      BFV.plainLift (diagPoly (by decide) 3 hprim 2 i.val j.val (fun r => witM r r))
    let diagCross i j :=
      BFV.plainLift (diagPoly (by decide) 3 hprim 2 i.val j.val (fun r => witM r r.rev))
    (∑ row' : Fin 2, (witM 0 row').mulVec (witU row') 0) = 8 ∧
      (bfvFullLinearDecodeErrorGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
        (PMF.uniformOfFintype _) coinLaw (fun _ => coinLaw) (fun _ => coinLaw) coinLaw
        diagSame diagCross witU
        (fun row col => ∑ row' : Fin 2, (witM row row').mulVec (witU row') col)).succProbability <
        1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  dsimp only
  let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
  have hle := succProbability_bfvFullLinearDecodeErrorGame_le_of_subgaussian
    (m := 3) (t := 17) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2 4 16 4 (by decide) (by decide)
    (PMF.uniformOfFintype _)
    (fun _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witM _ _ (fun _ _ => BFV.castPoly_plainLift _) (fun _ _ => BFV.castPoly_plainLift _)
    (fun _ _ _ => BFV.abs_plainLift_le _ _) (fun _ _ _ => BFV.abs_plainLift_le _ _)
    witU wit_margin
  have htail : Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) ≤ Real.toNNReal (1 / 256) := by
    refine Real.toNNReal_le_toNNReal ?_
    have hexp : (4096 : ℝ) ≤ Real.exp 12 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h2 12
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have hinv : Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 4096 := by
      refine (Real.exp_le_exp.mpr (by norm_num : _ ≤ (-12 : ℝ))).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp
    push_cast
    linarith
  refine ⟨by decide, lt_of_le_of_lt hle ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  have hc : (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤ 1 / 256 := by
    simpa only [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 256)] using
      NNReal.coe_le_coe.mpr htail
  push_cast
  linarith

/-- Non-degenerate exact `= 1` genuine noise-shift failure witness evaluated at the true transformed
slot vector `expected := witM * witU` on the same `m = 3` (`8`-slot, `n₁ = n₂ = 2`) parameters with
uniform RLWE secret and fair `±1` coin base errors: shifting the input error by
`BFV.delta (2 ^ 28) 17 • (plainLift m' - plainLift m)` shifts slot `(0, 0)` from `8` to `9 ≠ 8`. -/
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let coinLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoinVal (ω r)
    let diagSame i j :=
      BFV.plainLift (diagPoly (by decide) 3 hprim 2 i.val j.val (fun r => witM r r))
    let diagCross i j :=
      BFV.plainLift (diagPoly (by decide) 3 hprim 2 i.val j.val (fun r => witM r r.rev))
    let shift : Negacyclic ℤ (2 ^ 3) := (BFV.delta (2 ^ 28) 17 : ℤ) •
      (BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm witU') -
        BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm witU))
    (bfvFullLinearDecodeErrorGame (m := 3) (q := 2 ^ 28) (by decide) 3 hprim 4 7 2 2
      (PMF.uniformOfFintype _) (coinLaw.map (shift + ·)) (fun _ => coinLaw) (fun _ => coinLaw)
      coinLaw diagSame diagCross witU
      (fun row col => ∑ row' : Fin 2, (witM row row').mulVec (witU row') col)).succProbability =
      1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact succProbability_bfvFullLinearDecodeErrorGame_shift_eq_one (m := 3) (t := 17) (q := 2 ^ 28)
    (by decide) 3 _ 4 7 2 2 4 16 4 (by decide) (by decide) (PMF.uniformOfFintype _) _ _ _ _ witM _
    _ (fun _ _ => BFV.castPoly_plainLift _) (fun _ _ => BFV.castPoly_plainLift _)
    (fun _ _ _ => BFV.abs_plainLift_le _ _) (fun _ _ _ => BFV.abs_plainLift_le _ _) witU witU'
    (by decide) wit_margin wit_coin_tail_zero (fun _ => wit_coin_tail_zero)
    (fun _ => wit_coin_tail_zero) wit_coin_tail_zero

end Cslib.Crypto.RLWE.SlotBatching
