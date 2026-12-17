/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Paillier.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.FNPPSI.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security, finite-control reductions, and sharpness for FNP-PSI

Establishes explicit concrete security surfaces, `< 1` client-privacy operating regimes,
finite-control reduction transfers, concrete-to-asymptotic recovery, and boundary
sharpness/refutation witnesses over `CslibFrontier.Crypto.Protocols.FNPPSI` and
`CslibFrontier.Crypto.Protocols.FNPPSI.Security`:

1. **Concrete correctness bounds and `nY = 1` tightness (fixed-modulus typed model):**
   In the fixed-modulus typed model (`CslibFrontier.Crypto.Protocols.FNPPSI` over
   `Paillier.Finite`, exact uniform draws rather than word-level encodings), `fnpCorrectnessGame`
   packages `fnpRun` failure against `X ∩ Finset.image ys Finset.univ`.
   `fnpCorrectnessGame_succWithin` and `fnpCorrectnessGame_succWithin_of_desc` bound failure
   probability by `fnpCorrectnessError nX nY N = (nX * nY : ℝ≥0) / N`. At `nY = 1` for any
   `(X, fun _ => y)` with `X.card ≤ nX`, `y ∉ X`, and `fnpUnitGuard X y`,
   `succProbability_fnpCorrectnessGame_fin1` shows failure probability is exactly `X.card / N`
   (attaining `fnpCorrectnessError X.card 1 N` when `X.card = nX`, and `N⁻¹` on singletons).
2. **Concrete `0`-error server privacy and guard/injectivity sharpness (fixed-modulus typed
   model):**
   `fnpServerPrivacy_indistinguishableWithin` packages `eval_fnpServerResp_eq_eval_fnpSim` as a
   fixed-modulus typed-model step toward semi-honest, information-theoretic server privacy in
   [FreedmanNissimPinkas2004] (client view only, exact uniform sampling, no efficiency claim for
   `fnpSim`; `#5293`), certifying `0` distinguishing advantage under `Function.Injective ys` and
   `fnpUnitGuard`. Dropping `fnpUnitGuard` at a nontrivial divisor `p ∣ N` yields the `1`-slot
   distinguisher `fnpFactorServerDistinguisher` with exact advantage `1 - p⁻¹`
   (`advantage_fnpFactorServerDistinguisher_eq`, refuting `< 1 - p⁻¹` bounds via
   `Game.IndistinguishableWithin.not_of_lt`) and correctness failure `q⁻¹` exceeding `1 / (p * q)`
   (`succProbability_fnpCorrectnessGame_nonUnit_eq`); dropping injectivity yields
   `fnpRepeatServerDistinguisher` with exact advantage `1 - N⁻¹`
   (`advantage_fnpRepeatServerDistinguisher_eq`).
3. **Word-level finite-control client privacy and asymptotic recovery (standard model, semi-honest,
   single-challenge, client-message-only):**
   `exists_withinStageControl_fnpWordHybridAdversary` lifts `Encryption.WithinStageControl` across
   `fnpWordHybridAdversary` via adversary- and `n`-independent `SampleKeepStageOverhead` pairs.
   Composing with `Paillier.Concrete` transfers concrete Paillier IND-CPA bounds
   (`fnpWordClient_indcpaControlWithin_of_paillier`) and concrete `WithinDCRControl` bounds
   (`fnpWordClient_indcpaControlWithin_of_closeTo`, `fnpWordClient_indcpaControlWithin_paillier`,
   and the conditioned-setup step `fnpWordClient_indcpaControlWithin_nativePaillier`) into
   `fnpConcreteClientError` and `fnpNativeConcreteClientError`, establishes sufficient `< 1`
   operating regimes (`fnpConcreteClientError_lt_one_of_bounds`,
   `fnpNativeConcreteClientError_lt_one_of_bounds`), and recovers uniform strict-PPT
   `Encryption.INDCPAOn` (`fnpWordClientPrivate_of_paillierControlWithin`,
   `fnpWordClientPrivate_of_dcrControlWithin`, `fnpWordClientPrivate_native_of_dcrControlWithin`).
4. **Word-level client-privacy boundaries and concrete breaks (standard model, semi-honest,
   single-challenge, client-message-only):**
   When `nX n = 0`, `advantage_fnpWordClientGame_eq_zero_of_nX_zero` shows `0` IND-CPA advantage.
   When `1 ≤ nX n`, `fnpTotientCPAAdv` distinguishes `[]` from `[0]` with exact advantage `1`
   against any fixed-modulus key generator (`advantage_fnpWordClientGame_totientCPAAdv_eq_one`) and
   against `Paillier.nativeKeyGen` on `n < 3`
   (`advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three`), yielding finite-control refutations
   via `(isPPT_fnpTotientCPAAdv _ _).exists_withinStageControl` and
   `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessError`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame`: concrete fixed-modulus correctness error
  surface and game.
* `Cslib.Crypto.Protocols.FNPPSI.fnpFactorServerDistinguisher`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpRepeatServerDistinguisher`: concrete server-response
  distinguishers for missing unit-guard and injectivity hypotheses.
* `Cslib.Crypto.Protocols.FNPPSI.fnpConcreteClientError`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpNativeConcreteClientError`: concrete finite-control
  client-privacy error surfaces.
* `Cslib.Crypto.Protocols.FNPPSI.fnpTotientCPAAdv`: explicit uniform strict-PPT word-level
  client-privacy attacker delegating to `Paillier.totientCPAAdv`.

## Main results

* `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame_succWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame_succWithin_of_desc`,
  `Cslib.Crypto.Protocols.FNPPSI.succProbability_fnpCorrectnessGame_fin1`,
  `Cslib.Crypto.Protocols.FNPPSI.succProbability_fnpCorrectnessGame_nonUnit_eq`: fixed-modulus
  concrete correctness bounds, exact `nY = 1` attainment, and non-unit failure probability.
* `Cslib.Crypto.Protocols.FNPPSI.fnpServerPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpFactorServerDistinguisher_eq`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpRepeatServerDistinguisher_eq`: fixed-modulus `0`-error
  server-privacy step and quantitative sharpness for `fnpUnitGuard` and injectivity.
* `Cslib.Crypto.Protocols.FNPPSI.exists_withinStageControl_fnpWordHybridAdversary`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_of_paillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_paillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_nativePaillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpConcreteClientError_lt_one_of_bounds`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpNativeConcreteClientError_lt_one_of_bounds`: finite-control
  client-message privacy transfers and `< 1` operating regimes.
* `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_of_paillierControlWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_of_dcrControlWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_native_of_dcrControlWithin`: asymptotic
  `Encryption.INDCPAOn` client-message privacy recovery from finite-control concrete bounds.
* `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_eq_zero_of_nX_zero`,
  `Cslib.Crypto.Protocols.FNPPSI.isPPT_fnpTotientCPAAdv`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_totientCPAAdv_eq_one`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three`:
  word-level client-message privacy boundaries and concrete `advantage = 1` breaks.

## Scope and limitations

* **Model and notion:** Sections 1–2 work in the fixed-modulus typed model (`Paillier.Finite`,
  exact uniform sampling) and treat semi-honest information-theoretic server privacy (client view
  only). Sections 3–4 work in the standard model and treat semi-honest, single-challenge,
  client-message-only privacy (`fnpWordClientMsg`, which is the server's entire view). Full
  two-party semi-honest protocol security of [FreedmanNissimPinkas2004]—including word-level
  server-response evaluation, certified simulator efficiency for `fnpSim`, malicious-party security,
  and hashing-based balanced allocation—remains open in `#5293`.
* **Intermediate steps (`#5293`):** `fnpWordClient_indcpaControlWithin_nativePaillier` and
  `fnpWordClientPrivate_native_of_dcrControlWithin` assume concrete DCR security relative to the
  conditioned law `Paillier.balancedModulusSetup` (`genBalancedModulus n` conditioned on
  `GoodBalancedPair n`, not `genBalancedModulus` itself; closing the setup gap is tracked in
  `#5293`). `fnpWordClient_indcpaControlWithin_of_paillier` and
  `fnpWordClientPrivate_of_paillierControlWithin` are conditional steps assuming concrete
  single-message IND-CPA of `(keyGen, Paillier.encrypt)` against `WithinStageControl encNat`.

## References

* [M. J. Freedman, K. Nissim, B. Pinkas, *Efficient Private Matching and Set
  Intersection*][FreedmanNissimPinkas2004] (algorithmic background as formalized in
  `CslibFrontier.Crypto.Protocols.FNPPSI`; concrete security surfaces, finite-control reductions,
  and separation bounds are this module's formalization).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13 (locators not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FNPPSI

open Cslib Cslib.Crypto Cslib.Probability.ControlTime
open Turing.MultiTapeTM Encoding BalancedModulus Encryption
open scoped ENNReal NNReal

/-! ### Section 1: Concrete correctness bounds and `nY = 1` tightness -/

/-- Concrete correctness-failure error surface `(nX * nY : ℝ≥0) / N` for fixed-modulus FNP-PSI.
Returns `0` when `N = 0` via `ℝ≥0` division; every theorem using this surface guards with
`[NeZero N]` or `BalancedModulus.Desc`. -/
@[expose] noncomputable def fnpCorrectnessError (nX nY N : ℕ) : ℝ≥0 :=
  ((nX * nY : ℕ) : ℝ≥0) / N

/-- Fixed-modulus typed-model correctness game for FNP-PSI (`fnpRun`, exact uniform draws in
`ZMod N` and `(ZMod (N ^ 2))ˣ`, not word-level encodings): an adversary draws `(X, ys)` and wins
when `fnpRun` outputs a set distinct from `X ∩ Finset.image ys Finset.univ`. -/
@[expose] noncomputable def fnpCorrectnessGame (N nX nY : ℕ) [NeZero N]
    (A : ProbComp (Finset (ZMod N) × (Fin nY → ZMod N))) : Game :=
  A.eval.bind fun p =>
    (ProbComp.eval (fnpRun nX p.1 p.2)).map fun out =>
      decide (out ≠ p.1 ∩ Finset.image p.2 Finset.univ)

/-- **Fixed-modulus typed-model concrete correctness of FNP-PSI.** Whenever `N.Coprime N.totient`
and every adversary input pair `(X, ys)` has `X.card ≤ nX` and satisfies `fnpUnitGuard X (ys j)`
outside `X`, `fnpRun` fails with probability at most
`fnpCorrectnessError nX nY N = (nX * nY : ℝ≥0) / N`. -/
theorem fnpCorrectnessGame_succWithin (N : ℕ → ℕ) [∀ κ, NeZero (N κ)]
    (hcop : ∀ κ, (N κ).Coprime (N κ).totient) (nX nY : ℕ → ℕ) :
    Game.SuccWithin
      (fun A κ => fnpCorrectnessGame (N κ) (nX κ) (nY κ) (A κ))
      (fun κ (_ : Unit)
        (A : ∀ κ, ProbComp (Finset (ZMod (N κ)) × (Fin (nY κ) → ZMod (N κ)))) =>
        ∀ p ∈ (A κ).eval.support,
          p.1.card ≤ nX κ ∧ ∀ j, p.2 j ∉ p.1 → fnpUnitGuard p.1 (p.2 j))
      (fun κ _ => fnpCorrectnessError (nX κ) (nY κ) (N κ)) := by
  intro κ _ A hA
  have hbound : ((A κ).eval.bind fun p => (ProbComp.eval (fnpRun (nX κ) p.1 p.2)).map fun out =>
      decide (out ≠ p.1 ∩ Finset.image p.2 Finset.univ)) true ≤
      ((nX κ * nY κ : ℕ) : ℝ≥0∞) / N κ := by
    refine Probability.PMF.bind_apply_le_on_support (A κ).eval fun p hp => ?_
    rcases hA p hp with ⟨hcard, hguard⟩
    rw [Probability.PMF.map_decide_apply_true]
    refine (toOuterMeasure_fnpRun_ne_inter_le (hcop κ) hcard p.2 hguard).trans
      (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast Nat.mul_le_mul hcard ((Finset.card_filter_le Finset.univ _).trans_eq
      (Finset.card_fin (nY κ)))
  ennreal_to_nnreal [Game.succProbability, fnpCorrectnessGame, fnpCorrectnessError] using hbound

/-- **Fixed-modulus typed-model concrete correctness over balanced-modulus descriptions (`Desc`).**
Automatically supplies `NeZero d.modulus`, `gcd(N, φ(N)) = 1`, and `fnpUnitGuard` whenever all
elements of `X ∪ image ys` have least representatives strictly below `min d.p d.q`. -/
theorem fnpCorrectnessGame_succWithin_of_desc (d : ℕ → Desc) (nX nY : ℕ → ℕ) :
    Game.SuccWithin
      (fun A κ => fnpCorrectnessGame (d κ).modulus (nX κ) (nY κ) (A κ))
      (fun κ (_ : Unit)
        (A : ∀ κ, ProbComp (Finset (ZMod (d κ).modulus) × (Fin (nY κ) → ZMod (d κ).modulus))) =>
        ∀ p ∈ (A κ).eval.support,
          p.1.card ≤ nX κ ∧
            (∀ x ∈ p.1, x.val < min (d κ).p (d κ).q) ∧
            (∀ j, (p.2 j).val < min (d κ).p (d κ).q))
      (fun κ _ => fnpCorrectnessError (nX κ) (nY κ) (d κ).modulus) := by
  refine (fnpCorrectnessGame_succWithin (fun κ => (d κ).modulus)
    (fun κ => (d κ).coprime_totient) nX nY).of_within (fun _ r => r) fun κ _ A hA p hp => ?_
  rcases hA p hp with ⟨hcard, hx, hy⟩
  refine ⟨hcard, fun j hj => fnpUnitGuard_of_lt_min_prime (d κ).property.prime_fst
    (d κ).property.prime_snd rfl (fun z hz => ?_) hj⟩
  rcases Finset.mem_insert.mp hz with rfl | hzX
  · exact hy j
  · exact hx z hzX

private theorem eval_pi_fin1 {α : Type} (g : Fin 1 → ProbComp α) :
    ProbComp.eval (OracleComp.pi g) = (ProbComp.eval (g 0)).map fun a _ => a := by
  rw [OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [pmf_norm]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun a => congrArg PMF.pure ?_)
  exact funext fun i => by
    rw [Fin.eq_zero i]
    rfl

private theorem eval_fnpServerRespOne_of_mem_support {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (fnpClientMsg nX X).eval.support) (hX : X.card ≤ nX) (y : ZMod N) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map
        fun r => r * Polynomial.eval y (fnpRootPoly X) + y := by
  rw [eval_fnpServerRespOne hc hX, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  exact Probability.PMF.map_eq_pure_iff.mpr fun _ h => paillierDecrypt_of_mem_support hcop h

private theorem map_paillierDecrypt_fnpServerRespOne_singleton_zero {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support) (y : ZMod N) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map
        fun r => if 1 ≤ nX then r * y + y else y := by
  by_cases hnX : 1 ≤ nX
  · simp only [hnX, ↓reduceIte]
    rw [eval_fnpServerRespOne_of_mem_support hcop hc (by simpa using hnX) y, fnpRootPoly_eval,
      Finset.prod_singleton, sub_zero]
  · have hn0 : nX = 0 := Nat.eq_zero_of_not_pos hnX
    subst hn0
    simp only [hnX, ↓reduceIte]
    have hconst : (Probability.PMF.uniformOfFintype (ZMod N)).map (fun _ : ZMod N => y) =
        PMF.pure y := PMF.map_const _ y
    rw [hconst]
    have hc0 : c 0 ∈ (ProbComp.eval (paillierEncrypt N 0)).support := by
      have hm := (ProbComp.mem_support_pi_iff _ _).mp hc 0
      simpa [fnpRootPoly] using hm
    obtain ⟨r₀, hr₀⟩ := mem_support_paillierEncrypt.mp hc0
    have hhom : fnpHomEval c y = Paillier.powSelfHom N (r₀ ^ (y ^ 0).val) := by
      simp only [fnpHomEval, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, mul_one, hr₀,
        ← map_pow, ofAdd_zero, map_one, one_mul]
    simp only [fnpServerRespOne, ProbComp.eval_uniform, pmf_norm, hhom]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun encY hencY => ?_
    obtain ⟨r₂, hr₂⟩ := mem_support_paillierEncrypt.mp hencY
    rw [hr₂, ← map_pow (Paillier.powSelfHom N), mul_left_comm, ← map_mul (Paillier.powSelfHom N),
      paillierDecrypt_oneAddPowHom_mul hcop, toAdd_ofAdd]

private theorem eval_fnpServerResp_fin1 {N n : ℕ} [NeZero N] (c : Fin n → (ZMod (N ^ 2))ˣ)
    (y : ZMod N) {β : Type} (f : (ZMod (N ^ 2))ˣ → β) :
    (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => y))).map (fun resp => f (resp 0)) =
      (ProbComp.eval (fnpServerRespOne c y)).map f := by
  simp only [fnpServerResp, eval_pi_fin1, ProbComp.eval_uniform, pmf_norm]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun resp0 => ?_)
  exact PMF.bind_const _ _

private theorem eval_fnpSim_empty_fin1_decrypt {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient) :
    (ProbComp.eval (fnpSim (N := N) ∅ 1)).map (fun resp => paillierDecrypt N N.totient (resp 0)) =
      Probability.PMF.uniformOfFintype (ZMod N) := by
  simp only [fnpSim, Finset.toList_empty, List.getElem?_nil, fnpSimSlot, eval_pi_fin1,
    ProbComp.eval_uniform, pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun u => ?_)).trans (PMF.bind_pure _)
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun resp hresp =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      congrArg PMF.pure (paillierDecrypt_of_mem_support hcop hresp)

private theorem natCast_ne_zero_of_lt_mul {p q : ℕ} (hp0 : 0 < p) (hq : 1 < q) :
    (p : ZMod (p * q)) ≠ 0 := fun h0 => by
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_mul_of_one_lt_right hp0 hq), ZMod.val_zero] at hval
  omega

/-- **Exact `nY = 1` correctness failure probability (generalizing singleton tightness).** In the
fixed-modulus typed model, for any modulus `N` with `gcd(N, φ(N)) = 1`, `X` with `X.card ≤ nX`,
and `y ∉ X` obeying `fnpUnitGuard X y`, `fnpCorrectnessGame N nX 1` on `(X, fun _ => y)` fails
with probability exactly `X.card / N` (attaining `fnpCorrectnessError X.card 1 N` when
`X.card = nX`, and `N⁻¹` on singletons). -/
theorem succProbability_fnpCorrectnessGame_fin1 {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {nX : ℕ} {X : Finset (ZMod N)} (hX : X.card ≤ nX)
    {y : ZMod N} (hy : y ∉ X) (hfug : fnpUnitGuard X y) :
    Game.succProbability (fnpCorrectnessGame N nX 1 (pure (X, fun _ => y))) =
      (X.card : ℝ≥0) / N := by
  let ys : Fin 1 → ZMod N := fun _ => y
  have hinter : X ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hy]
  have hne_iff : ∀ resp : Fin 1 → (ZMod (N ^ 2))ˣ,
      fnpClientOutput X resp ≠ ∅ ↔ paillierDecrypt N N.totient (resp 0) ∈ X := fun resp => by
    simp only [fnpClientOutput, ne_eq, Finset.filter_eq_empty_iff, Finset.mem_image,
      Finset.mem_univ, true_and, not_forall, not_not]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ => by rwa [Subsingleton.elim j 0] at hj,
      fun h0 => ⟨_, ⟨0, rfl⟩, h0⟩⟩
  have hprob : (fnpCorrectnessGame N nX 1 (pure (X, ys))) true = (X.card : ℝ≥0∞) / N := by
    simp only [fnpCorrectnessGame, ProbComp.eval_pure, PMF.pure_bind, hinter, eval_fnpRun,
      PMF.map_bind, PMF.bind_apply]
    have hcongr : ∀ c,
        (ProbComp.eval (fnpClientMsg nX X)) c *
          (((Probability.PMF.pi fun j : Fin 1 => ProbComp.eval (fnpServerRespOne c (ys j))).map
            (fnpClientOutput X)).map fun out => decide (out ≠ ∅)) true =
          (ProbComp.eval (fnpClientMsg nX X)) c * ((X.card : ℝ≥0∞) / N) := fun c => by
      by_cases hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support
      · congr 1
        rw [PMF.map_comp]
        simp only [Function.comp_def, hne_iff]
        rw [show (fun resp : Fin 1 → (ZMod (N ^ 2))ˣ =>
            decide (paillierDecrypt N N.totient (resp 0) ∈ X)) =
            (fun u : ZMod N => decide (u ∈ X)) ∘
              (paillierDecrypt N N.totient ∘ fun resp => resp 0) from rfl,
          ← PMF.map_comp, ← PMF.map_comp, Probability.PMF.pi_map_eval,
          Probability.PMF.map_decide_apply_true]
        exact toOuterMeasure_map_paillierDecrypt_fnpServerRespOne hcop hc hX hfug
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hc]
    rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hnn := congrArg ENNReal.toNNReal hprob
  simpa [Game.succProbability, ENNReal.toNNReal_div] using hnn

/-! ### Section 2: Concrete server privacy and unit-guard / injectivity sharpness -/

/-- Concrete fixed-modulus step toward semi-honest, information-theoretic server privacy in
[FreedmanNissimPinkas2004] (typed exact-uniform model, client view only, not word-level, with no
efficiency claim for the simulator `fnpSim`; `#5293`): whenever `X.card ≤ nX`, `c` lies in the
support of `fnpClientMsg nX X`, `ys` is injective, and `fnpUnitGuard X (ys j)` holds outside `X`,
`fnpServerResp c ys` has exact distinguishing advantage `0` from `fnpSim` against arbitrary
unbounded distinguishers. -/
theorem fnpServerPrivacy_indistinguishableWithin (N : ℕ → ℕ) [∀ κ, NeZero (N κ)]
    (nX nY : ℕ → ℕ) (X : ∀ κ, Finset (ZMod (N κ))) (ys : ∀ κ, Fin (nY κ) → ZMod (N κ))
    (c : ∀ κ, Fin (nX κ + 1) → (ZMod ((N κ) ^ 2))ˣ)
    (hX : ∀ κ, (X κ).card ≤ nX κ)
    (hc : ∀ κ, c κ ∈ (ProbComp.eval (fnpClientMsg (nX κ) (X κ))).support)
    (hinj : ∀ κ, Function.Injective (ys κ))
    (hguard : ∀ κ (j : Fin (nY κ)), ys κ j ∉ X κ → fnpUnitGuard (X κ) (ys κ j)) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Fin (nY κ) → (ZMod ((N κ) ^ 2))ˣ) → Game) κ =>
        (ProbComp.eval (fnpServerResp (c κ) (ys κ))).bind (D κ))
      (fun (D : ∀ κ, (Fin (nY κ) → (ZMod ((N κ) ^ 2))ˣ) → Game) κ =>
        (ProbComp.eval (fnpSim (X κ ∩ Finset.image (ys κ) Finset.univ) (nY κ))).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [eval_fnpServerResp_eq_eval_fnpSim (hc κ) (hX κ) (hinj κ) (hguard κ), Game.advantage_self]

/-- `1`-slot server-response distinguisher checking whether decrypted response slot `0` is
divisible by a candidate factor `p`. -/
@[expose] noncomputable def fnpFactorServerDistinguisher (N t p : ℕ) :
    (Fin 1 → (ZMod (N ^ 2))ˣ) → Game :=
  fun resp => PMF.pure (decide ((paillierDecrypt N t (resp 0)).val % p = 0))

private theorem uniform_zmod_mod_eq_zero_apply_true {N d : ℕ} [NeZero N] (hdvd : d ∣ N) :
    ((Probability.PMF.uniformOfFintype (ZMod N)).map
      fun u : ZMod N => decide (u.val % d = 0)) true = (d : ℝ≥0∞)⁻¹ := by
  rw [Probability.PMF.map_decide_apply_true, Probability.PMF.toOuterMeasure_uniformOfFintype,
    ZMod.card]
  have hfilt : (Finset.univ.filter fun u : ZMod N => u ∈ {u : ZMod N | u.val % d = 0}).card =
      N / d := by
    simpa only [Set.mem_ofPred_eq, Nat.dvd_iff_mod_eq_zero] using ZMod.card_filter_dvd_val hdvd
  have hd0 : d ≠ 0 := fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have hq0 : N / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
  rw [hfilt]
  conv_lhs =>
    rhs
    rw [← Nat.mul_div_cancel' hdvd]
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hd0))
    (Or.inl (ENNReal.natCast_ne_top d)), mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast hq0) (ENNReal.natCast_ne_top (N / d)), mul_one]

private theorem succProbability_fnpFactorServerDistinguisher_real {p q nX : ℕ}
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient)
    {c : Fin (nX + 1) → (ZMod ((p * q) ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod (p * q))))).support) :
    Game.succProbability ((ProbComp.eval (fnpServerResp c (fun _ : Fin 1 =>
      (p : ZMod (p * q))))).bind (fnpFactorServerDistinguisher (p * q) (p * q).totient p)) =
      1 := by
  let N := p * q
  have hmap : (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (p : ZMod N)))).bind
      (fnpFactorServerDistinguisher N N.totient p) =
      ((ProbComp.eval (fnpServerRespOne c (p : ZMod N))).map
        (paillierDecrypt N N.totient)).map fun v => decide (v.val % p = 0) := by
    rw [show fnpFactorServerDistinguisher N N.totient p =
        PMF.pure ∘ fun resp : Fin 1 → (ZMod (N ^ 2))ˣ =>
          decide ((paillierDecrypt N N.totient (resp 0)).val % p = 0) from rfl,
      PMF.bind_pure_comp, eval_fnpServerResp_fin1 c (p : ZMod N)
        (fun x => decide ((paillierDecrypt N N.totient x).val % p = 0)),
      show (fun x : (ZMod (N ^ 2))ˣ => decide ((paillierDecrypt N N.totient x).val % p = 0)) =
        (fun v : ZMod N => decide (v.val % p = 0)) ∘ paillierDecrypt N N.totient from rfl,
      ← PMF.map_comp]
  have hall : ∀ r : ZMod N,
      (if 1 ≤ nX then r * (p : ZMod N) + (p : ZMod N) else (p : ZMod N)).val % p = 0 := by
    intro r
    split_ifs
    · have heq : r * (p : ZMod N) + p = (((r.val + 1) * p : ℕ) : ZMod N) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.mul_mod_left]
    · rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.mod_self]
  rw [hmap, map_paillierDecrypt_fnpServerRespOne_singleton_zero hcop hc (p : ZMod N),
    PMF.map_comp]
  simp only [Function.comp_def, hall, decide_true]
  have hconst : (Probability.PMF.uniformOfFintype (ZMod N)).map (fun _ : ZMod N => true) =
      PMF.pure true := PMF.map_const _ true
  rw [hconst]
  simp [Game.succProbability]

/-- **Quantitative sharpness of `fnpUnitGuard` for fixed-modulus server privacy.** For `N = p * q`
with `1 < p`, `1 < q`, and `gcd(N, φ(N)) = 1`, setting `X = {0}` and `ys _ = (p : ZMod N)` violates
`fnpUnitGuard {0} (p : ZMod N)` and allows `fnpFactorServerDistinguisher N N.totient p` to separate
`fnpServerResp c ys` from `fnpSim` with exact distinguishing advantage `1 - p⁻¹`. Callers obtain
concrete `Game.IndistinguishableWithin` refutations below `1 - p⁻¹` directly via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_fnpFactorServerDistinguisher_eq {p q nX : ℕ} (hp : 1 < p) (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient)
    {c : Fin (nX + 1) → (ZMod ((p * q) ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod (p * q))))).support) :
    let N := p * q
    let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
    ¬ fnpUnitGuard ({0} : Finset (ZMod N)) (p : ZMod N) ∧
      Game.advantage
        ((ProbComp.eval (fnpServerResp c ys)).bind (fnpFactorServerDistinguisher N N.totient p))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 1)).bind
          (fnpFactorServerDistinguisher N N.totient p)) = 1 - (p : ℝ≥0)⁻¹ := by
  dsimp only
  let N := p * q
  let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
  have hpne : (p : ZMod N) ≠ 0 := natCast_ne_zero_of_lt_mul (by omega) hq
  have hnotunit : ¬ fnpUnitGuard ({0} : Finset (ZMod N)) (p : ZMod N) := by
    rw [fnpUnitGuard, fnpRootPoly_eval, Finset.prod_singleton, sub_zero, ZMod.isUnit_iff_coprime]
    intro hcop_p
    have hdvd := Nat.dvd_gcd (dvd_refl p) (dvd_mul_right p q)
    rw [hcop_p] at hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by omega)
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hpne.symm]
  have hreal : Game.succProbability
      ((ProbComp.eval (fnpServerResp c ys)).bind (fnpFactorServerDistinguisher N N.totient p)) =
      1 := succProbability_fnpFactorServerDistinguisher_real hcop hc
  have hideal : Game.succProbability
      ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 1)).bind
        (fnpFactorServerDistinguisher N N.totient p)) = (p : ℝ≥0)⁻¹ := by
    rw [hinter, show fnpFactorServerDistinguisher N N.totient p =
        PMF.pure ∘ ((fun u : ZMod N => decide (u.val % p = 0)) ∘
          fun resp : Fin 1 → (ZMod (N ^ 2))ˣ => paillierDecrypt N N.totient (resp 0)) from rfl,
      PMF.bind_pure_comp, ← PMF.map_comp, eval_fnpSim_empty_fin1_decrypt hcop]
    ennreal_to_nnreal [Game.succProbability] using
      uniform_zmod_mod_eq_zero_apply_true (dvd_mul_right p q)
  refine ⟨hnotunit, ?_⟩
  have hinv : (p : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.le)
  rw [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hinv,
    max_eq_left zero_le]

private theorem eval_fnpCorrectnessGame_nonUnit_eq {p q nX : ℕ} (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX) :
    fnpCorrectnessGame (p * q) nX 1 (pure ({0}, fun _ : Fin 1 => (p : ZMod (p * q)))) =
      (Probability.PMF.uniformOfFintype (ZMod (p * q))).map fun u : ZMod (p * q) =>
        decide (u.val % q = 0) := by
  let N := p * q
  let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (p * q)))
  have hpne : (p : ZMod N) ≠ 0 := natCast_ne_zero_of_lt_mul hp0 hq
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hpne.symm]
  have hdec0 : ∀ resp : Fin 1 → (ZMod (N ^ 2))ˣ,
      decide (fnpClientOutput {0} resp ≠ ∅) = decide (paillierDecrypt N N.totient (resp 0) = 0) :=
    fun resp => by
      simp only [fnpClientOutput, decide_eq_decide, ne_eq, Finset.filter_eq_empty_iff,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, not_forall, not_not]
      exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ => by simpa [Subsingleton.elim j 0] using hj,
        fun h0 => ⟨_, ⟨0, rfl⟩, h0⟩⟩
  have hrun : fnpCorrectnessGame N nX 1 (pure ({0}, ys)) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
        decide (r * (p : ZMod N) + (p : ZMod N) = 0) := by
    simp only [fnpCorrectnessGame, fnpRun, hinter, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ =>
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
        decide (r * (p : ZMod N) + (p : ZMod N) = 0)) fun c hc => ?_).trans
      (PMF.bind_const _ _)
    simp_rw [hdec0]
    change PMF.map ((fun u : ZMod N => decide (u = 0)) ∘
        fun resp : Fin 1 → (ZMod (N ^ 2))ˣ => paillierDecrypt N N.totient (resp 0)) _ = _
    rw [← PMF.map_comp, eval_fnpServerResp_fin1 c (p : ZMod N) _,
      eval_fnpServerRespOne_of_mem_support hcop hc (by simpa using hnX) (p : ZMod N),
      PMF.map_comp, fnpRootPoly_eval, Finset.prod_singleton, sub_zero]
    rfl
  have hmul : ∀ u : ZMod N, (u * (p : ZMod N) = 0) ↔ u.val % q = 0 := fun u => by
    have hcast : u * (p : ZMod N) = ((u.val * p : ℕ) : ZMod N) := by simp
    rw [hcast, ZMod.natCast_eq_zero_iff]
    change p * q ∣ u.val * p ↔ u.val % q = 0
    rw [mul_comm p q, Nat.mul_dvd_mul_iff_right hp0, Nat.dvd_iff_mod_eq_zero]
  change fnpCorrectnessGame N nX 1 (pure ({0}, ys)) = _
  rw [hrun, show (fun r : ZMod N => decide (r * (p : ZMod N) + (p : ZMod N) = 0)) =
      fun r => decide ((r + 1) * (p : ZMod N) = 0) from
    funext fun r => by simp [add_mul, one_mul], ← PMF.bind_pure_comp]
  relabel_uniform (Equiv.addRight (1 : ZMod N)) with r
  simp only [Equiv.coe_addRight, hmul]
  rfl

/-- **Correctness failure under `fnpUnitGuard` violation.** At `N = p * q` (`1 < p`, `1 < q`,
`gcd(N, φ(N)) = 1`, `1 ≤ nX`), `X = {0}` and `ys _ = (p : ZMod N)` violate `fnpUnitGuard` and
produce false positive `{0} ≠ ∅` with probability exactly `q⁻¹`, strictly exceeding
`fnpCorrectnessError 1 1 (p * q) = 1 / (p * q)`. -/
theorem succProbability_fnpCorrectnessGame_nonUnit_eq {p q nX : ℕ} (hp : 1 < p) (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX) :
    let N := p * q
    ¬ fnpUnitGuard ({0} : Finset (ZMod N)) (p : ZMod N) ∧
      fnpCorrectnessError 1 1 N < (q : ℝ≥0)⁻¹ ∧
      Game.succProbability
        (fnpCorrectnessGame N nX 1 (pure ({0}, fun _ : Fin 1 => (p : ZMod N)))) =
        (q : ℝ≥0)⁻¹ := by
  dsimp only
  have hnotunit : ¬ fnpUnitGuard ({0} : Finset (ZMod (p * q))) (p : ZMod (p * q)) := by
    rw [fnpUnitGuard, fnpRootPoly_eval, Finset.prod_singleton, sub_zero, ZMod.isUnit_iff_coprime]
    intro hcop_p
    have hdvd : p ∣ 1 := hcop_p ▸ Nat.dvd_gcd (dvd_refl p) (dvd_mul_right p q)
    exact hp.ne' (Nat.dvd_one.mp hdvd)
  have hlt : fnpCorrectnessError 1 1 (p * q) < (q : ℝ≥0)⁻¹ := by
    have hq0 : (0 : ℝ≥0) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
    have hqlt : (q : ℝ≥0) < (p * q : ℕ) := by
      exact_mod_cast lt_mul_of_one_lt_left (Nat.zero_lt_of_lt hq) hp
    simpa [fnpCorrectnessError, one_div] using inv_strictAnti₀ hq0 hqlt
  refine ⟨hnotunit, hlt, ?_⟩
  change (fnpCorrectnessGame (p * q) nX 1
    (pure ({0}, fun _ : Fin 1 => (p : ZMod (p * q))))).succProbability = (q : ℝ≥0)⁻¹
  rw [eval_fnpCorrectnessGame_nonUnit_eq hq hcop hnX]
  ennreal_to_nnreal [Game.succProbability] using
    uniform_zmod_mod_eq_zero_apply_true (dvd_mul_left q p)

/-- Server-response distinguisher testing whether both response slots decrypt to `0`. -/
@[expose] noncomputable def fnpRepeatServerDistinguisher (N t : ℕ) :
    (Fin 2 → (ZMod (N ^ 2))ˣ) → Game :=
  fun resp => PMF.pure
    (decide (paillierDecrypt N t (resp 0) = 0 ∧ paillierDecrypt N t (resp 1) = 0))

private theorem bind_fnpRepeatServerDistinguisher_pi {N : ℕ}
    (g : Fin 2 → ProbComp (ZMod (N ^ 2))ˣ) :
    ((ProbComp.eval (OracleComp.pi g)).bind fun resp =>
      (ProbComp.eval (ProbComp.uniform (Equiv.Perm (Fin 2)))).bind fun π =>
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π)) =
      (ProbComp.eval (g 0)).bind fun c₀ =>
        (ProbComp.eval (g 1)).map fun c₁ =>
          decide (paillierDecrypt N N.totient c₀ = 0 ∧
            paillierDecrypt N N.totient c₁ = 0) := by
  have hperm (f : Fin 2 → (ZMod (N ^ 2))ˣ) (π : Equiv.Perm (Fin 2)) :
      (paillierDecrypt N N.totient (f (π 0)) = 0 ∧ paillierDecrypt N N.totient (f (π 1)) = 0) ↔
        (paillierDecrypt N N.totient (f 0) = 0 ∧ paillierDecrypt N N.totient (f 1) = 0) := by
    rw [show (paillierDecrypt N N.totient (f (π 0)) = 0 ∧
          paillierDecrypt N N.totient (f (π 1)) = 0) ↔
        ∀ i : Fin 2, paillierDecrypt N N.totient (f (π i)) = 0 from
        (Fin.forall_fin_two (p := fun i => paillierDecrypt N N.totient (f (π i)) = 0)).symm,
      show (paillierDecrypt N N.totient (f 0) = 0 ∧ paillierDecrypt N N.totient (f 1) = 0) ↔
        ∀ i : Fin 2, paillierDecrypt N N.totient (f i) = 0 from
        (Fin.forall_fin_two (p := fun i => paillierDecrypt N N.totient (f i) = 0)).symm]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  have hcongr (resp : Fin 2 → (ZMod (N ^ 2))ˣ) :
      ((ProbComp.eval (ProbComp.uniform (Equiv.Perm (Fin 2)))).bind fun π =>
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π)) =
        PMF.pure (decide (paillierDecrypt N N.totient (resp 0) = 0 ∧
          paillierDecrypt N N.totient (resp 1) = 0)) := by
    have heq : ∀ π : Equiv.Perm (Fin 2),
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π) =
          PMF.pure (decide (paillierDecrypt N N.totient (resp 0) = 0 ∧
            paillierDecrypt N N.totient (resp 1) = 0)) := fun π => by
      simp [fnpRepeatServerDistinguisher, hperm resp π]
    simp [heq, PMF.bind_const]
  simp_rw [hcongr]
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [pmf_norm, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  exact PMF.bind_pure_comp _ _

private theorem succProbability_fnpRepeatServerDistinguisher_real {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support) :
    Game.succProbability ((ProbComp.eval (fnpServerResp c (fun _ : Fin 2 => (0 : ZMod N)))).bind
      (fnpRepeatServerDistinguisher N N.totient)) = 1 := by
  let ys : Fin 2 → ZMod N := fun _ => 0
  have hdec_supp : ∀ resp₀ ∈ (ProbComp.eval (fnpServerRespOne c 0)).support,
      paillierDecrypt N N.totient resp₀ = 0 := by
    rw [← Probability.PMF.map_eq_pure_iff,
      map_paillierDecrypt_fnpServerRespOne_singleton_zero hcop hc 0]
    simp only [mul_zero, zero_add, ite_self]
    exact PMF.map_const _ 0
  have hcongr : (ProbComp.eval (fnpServerResp c ys)).bind
      (fnpRepeatServerDistinguisher N N.totient) = PMF.pure true := by
    simp only [fnpServerResp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    rw [bind_fnpRepeatServerDistinguisher_pi]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₀ hc₀ => ?_
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₁ hc₁ => ?_
    simp [hdec_supp c₀ hc₀, hdec_supp c₁ hc₁]
  change Game.succProbability
    ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient)) = 1
  rw [hcongr]
  simp [Game.succProbability]

private theorem succProbability_fnpRepeatServerDistinguisher_ideal {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) :
    Game.succProbability
      ((ProbComp.eval (fnpSim ({0} : Finset (ZMod N)) 2)).bind
        (fnpRepeatServerDistinguisher N N.totient)) = (N : ℝ≥0)⁻¹ := by
  have hlist : ({0} : Finset (ZMod N)).toList = [0] := Finset.toList_singleton 0
  have hmap : (ProbComp.eval (fnpSim ({0} : Finset (ZMod N)) 2)).bind
      (fnpRepeatServerDistinguisher N N.totient) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun u : ZMod N => decide (u = 0) := by
    simp only [fnpSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    rw [bind_fnpRepeatServerDistinguisher_pi, hlist]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, fnpSimSlot, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ =>
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun u : ZMod N => decide (u = 0))
        fun c₀ hc₀ => ?_).trans (PMF.bind_const _ _)
    rw [paillierDecrypt_of_mem_support hcop hc₀]
    simp only [true_and, ← PMF.bind_pure_comp, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₁ hc₁ => by
      simp [paillierDecrypt_of_mem_support hcop hc₁]
  rw [hmap, Game.succProbability, Probability.PMF.map_decide_apply_true,
    Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  simp [Finset.filter_eq']

/-- **Quantitative sharpness of `Function.Injective ys` for fixed-modulus server privacy.** For
any `[NeZero N]` with `gcd(N, φ(N)) = 1`, `X = {0}`, and repeated non-injective query vector
`ys = ![0, 0]`, `fnpRepeatServerDistinguisher N N.totient` separates `fnpServerResp c ys` from
`fnpSim {0} 2` with exact distinguishing advantage `1 - N⁻¹` (`0` at `N = 1`). Callers obtain
concrete `Game.IndistinguishableWithin` refutations below `1 - N⁻¹` directly via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_fnpRepeatServerDistinguisher_eq {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient)
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support) :
    let ys : Fin 2 → ZMod N := fun _ => 0
    ¬ Function.Injective ys ∧
      Game.advantage
        ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 2)).bind
          (fnpRepeatServerDistinguisher N N.totient)) = 1 - (N : ℝ≥0)⁻¹ := by
  dsimp only
  let ys : Fin 2 → ZMod N := fun _ => 0
  have hninj : ¬ Function.Injective ys := fun hinj => absurd (@hinj 0 1 rfl) (by decide)
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = {0} := by
    ext z
    simp [ys]
  have hreal : Game.succProbability
      ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient)) =
      1 := succProbability_fnpRepeatServerDistinguisher_real hcop hc
  have hideal : Game.succProbability
      ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 2)).bind
        (fnpRepeatServerDistinguisher N N.totient)) = (N : ℝ≥0)⁻¹ := by
    rw [hinter]
    exact succProbability_fnpRepeatServerDistinguisher_ideal hcop
  refine ⟨hninj, ?_⟩
  have hinv : (N : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos N)
  rw [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hinv,
    max_eq_left zero_le]

/-! ### Section 3: Word-level finite-control client privacy and asymptotic recovery -/

/-- **Finite-control reduction lift for `fnpWordHybridAdversary`:** there exist fixed overheads
`ovC, ovG : SampleKeepStageOverhead` (independent of `adversary`, `n`, and `B`) lifting every
`WithinStageControl (encList encNat) n B adversary` attacker to
`WithinStageControl encNat n ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
(fnpWordHybridAdversary nX adversary)`. -/
theorem exists_withinStageControl_fnpWordHybridAdversary {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ ovC ovG : SampleKeepStageOverhead,
      ∀ (n : ℕ) (adversary : AdversaryOf (List ℕ)) (B : StageControlProfile),
        WithinStageControl (encList encNat) n B adversary →
        WithinStageControl encNat n ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
          (fnpWordHybridAdversary nX adversary) := by
  obtain ⟨postC, hpostC, hdecompC⟩ := exists_fnpWordHybridAdversary_choose_decomp hnX
  have hsampC : Probability.IsPPTOn (encProd encUnary encBits) encUnary
      (fun x => ProbComp.sampleDyadicIndex (nX x.1 + 1)) := by
    have hbd : ComputableInPolyTime (fun x : ℕ × List Bool => nX x.1 + 1)
        (encProd encUnary encBits) encUnary := by fun_prop
    exact Probability.isPPTOn_sampleDyadicIndex hbd
  obtain ⟨ovC, _, _, _, _, hC⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampC
    (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × ℕ => z.1) _ _) hpostC
  obtain ⟨sampG, prepG, postG, hsampG, hprepG, hpostG, hdecompG⟩ :=
    exists_fnpWordHybridAdversary_guess_decomp
  obtain ⟨ovG, _, _, _, _, hG⟩ :=
    exists_withinControlProfile_sampleKeepPrepPost hsampG hprepG hpostG
  refine ⟨ovC, ovG, fun n adversary B ⟨hchoose, hguess⟩ => ⟨?_, ?_⟩⟩
  · refine (hC n B.choose (fun x => adversary.choose x.1 x.2) hchoose).congr fun ⟨k, pk⟩ => ?_
    exact (hdecompC adversary k pk).symm
  · refine (hG n B.guess (fun ⟨k, st, ct⟩ => adversary.guess k st ct) hguess).congr
      fun ⟨k, st, ct⟩ => ?_
    exact (hdecompG nX adversary k st ct).symm

/-- Concrete finite-control client-privacy error surface for `Paillier.keyGen gen`
(`dyadicSize (d + 1) * (2 * εDCR + 10 / 2 ^ n)`). -/
@[expose] noncomputable def fnpConcreteClientError (d : ℕ) (εDCR : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR + 10 / 2 ^ n)

/-- Concrete finite-control client-privacy error surface for `Paillier.nativeKeyGen`
(`dyadicSize (d + 1) * (2 * εDCR + (12 * n ^ 2 + 12 * n + 14) / 2 ^ n)`). -/
@[expose] noncomputable def fnpNativeConcreteClientError (d : ℕ) (εDCR : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Probability.dyadicSize (d + 1) : ℝ≥0) *
    (2 * εDCR + ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n)

private theorem fnpClientError_lt_one_of_parts {d n k : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 2 * Probability.dyadicSize (d + 1) * k < 2 ^ n) :
    (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR + (k : ℝ≥0) / 2 ^ n) < 1 := by
  have h1 : (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR) ≤ 1 / 2 := by
    calc (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR)
        = 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR := by ring
      _ ≤ 1 / 2 := hε
  have h2 : (Probability.dyadicSize (d + 1) : ℝ≥0) * ((k : ℝ≥0) / 2 ^ n) < 1 / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (by norm_num) n)]
    have hcast : ((2 * Probability.dyadicSize (d + 1) * k : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n := by
      exact_mod_cast hpow
    calc (Probability.dyadicSize (d + 1) : ℝ≥0) * (k : ℝ≥0)
        = ((2 * Probability.dyadicSize (d + 1) * k : ℕ) : ℝ≥0) * (1 / 2) := by
          push_cast
          ring
      _ < (2 : ℝ≥0) ^ n * (1 / 2) := mul_lt_mul_of_pos_right hcast (by norm_num)
      _ = 1 / 2 * (2 : ℝ≥0) ^ n := by ring
  rw [mul_add]
  exact (add_lt_add_of_le_of_lt h1 h2).trans_eq (by norm_num)

/-- Sufficient non-vacuous `< 1` operating regime for `fnpConcreteClientError`: when
`2 * dyadicSize (d + 1) * εDCR ≤ 1 / 2` and `20 * dyadicSize (d + 1) < 2 ^ n`,
`fnpConcreteClientError d εDCR n < 1`. -/
theorem fnpConcreteClientError_lt_one_of_bounds {d n : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 20 * Probability.dyadicSize (d + 1) < 2 ^ n) :
    fnpConcreteClientError d εDCR n < 1 :=
  fnpClientError_lt_one_of_parts hε
    (Nat.mul_right_comm 2 (Probability.dyadicSize (d + 1)) 10 ▸ hpow)

/-- Sufficient non-vacuous `< 1` operating regime for `fnpNativeConcreteClientError`: when
`2 * dyadicSize (d + 1) * εDCR ≤ 1 / 2` and
`2 * dyadicSize (d + 1) * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n`,
`fnpNativeConcreteClientError d εDCR n < 1`. -/
theorem fnpNativeConcreteClientError_lt_one_of_bounds {d n : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 2 * Probability.dyadicSize (d + 1) * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n) :
    fnpNativeConcreteClientError d εDCR n < 1 :=
  fnpClientError_lt_one_of_parts hε hpow

/-- **Conditional finite-control concrete step toward standard-model, semi-honest,
single-challenge client-message-only privacy** (`fnpWordClientMsg`) of [FreedmanNissimPinkas2004]
(full two-party protocol security and word-level server response remain open in `#5293`): lifts
any concrete `Game.IndistinguishableWithin` bound for `(keyGen, Paillier.encrypt)` against
`WithinStageControl encNat` into FNP-PSI word-level client-message privacy with loss
`dyadicSize (nX n + 1)` and adversary-, `keyGen`-, and `εCPA`-independent stage overheads
`ovC, ovG`. -/
theorem fnpWordClient_indcpaControlWithin_of_paillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ ovC ovG : SampleKeepStageOverhead,
      ∀ {keyGen : ℕ → ProbComp (List Bool × List Bool)} {εCPA : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n =>
            ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
          (fun D n =>
            ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
          (WithinStageControl encNat) εCPA →
        Game.IndistinguishableWithin
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A false n))
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => (Probability.dyadicSize (nX n + 1) : ℝ≥0) *
            εCPA n ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩ := by
  obtain ⟨ovC, ovG, hlift⟩ := exists_withinStageControl_fnpWordHybridAdversary hnX
  refine ⟨ovC, ovG, fun {keyGen εCPA} hCPA => ?_⟩
  simpa only [add_zero] using Game.IndistinguishableWithin.of_reduction hCPA
    (fnpWordHybridAdversary nX)
    (fun _ B => ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩)
    (fun n _ => (Probability.dyadicSize (nX n + 1) : ℝ≥0)) (fun _ _ => 0)
    (fun n B A hA => hlift n A B hA)
    (fun n _ A _ => by
      simpa only [Encryption.advantage, add_zero] using
        (advantage_fnpWordClientGame_eq nX keyGen A n).le)

/-- **Step toward standard-model, semi-honest, single-challenge client-message-only privacy via
`CloseTo` DCR** (after [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not
verified; full two-party protocol security and word-level server response remain open in `#5293`):
lifts concrete `WithinDCRControl` security relative to `setup` to any key generator whose
public-key marginal is within `εKey n` statistical distance of
`(setup n).map (fun d => encNat d.modulus)`, existentially hoisting overheads
`(ovC, ovG, kGlue, sGlue, c, d)` outside `keyGen`, `setup`, `εKey`, `εDCR`, and all DCR
hypotheses via `Paillier.exists_withinControlProfile_dcrDistinguisher` and
`fnpWordClient_indcpaControlWithin_of_paillier`. -/
theorem fnpWordClient_indcpaControlWithin_of_closeTo {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
        {εKey : ℕ → ℝ≥0} {εDCR : ℕ → ControlProfile → ℝ≥0},
        (∀ n, Probability.CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
          ((setup n).map fun desc => encNat desc.modulus) (εKey n)) →
        (∀ n, ∀ desc ∈ (setup n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame setup)
          (dcrRandomGame setup) Paillier.WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A false n))
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => (Probability.dyadicSize (nX n + 1) : ℝ≥0) *
            (2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
              ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩) +
              (2 * εKey n + 10 / 2 ^ n)) := by
  obtain ⟨ovC, ovG, hpaillier⟩ := fnpWordClient_indcpaControlWithin_of_paillier hnX
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := Paillier.exists_withinControlProfile_dcrDistinguisher
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, fun {keyGen setup εKey εDCR} hclose hsize hDCR => ?_⟩
  have hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
      (WithinStageControl encNat)
      fun n B => 2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d B) +
        (2 * εKey n + 10 / 2 ^ n) := by
    intro n B adversary hA
    refine (Paillier.advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_
    dsimp only
    rw [two_mul (εDCR n _)]
    exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary B false hA))
      (hDCR n _ _ (htime n adversary B true hA))) le_rfl
  exact hpaillier hCPA

/-- **Finite-control concrete `(k, s, t, ε)` transfer for standard-model, semi-honest,
single-challenge client-message-only privacy** (`fnpWordClientMsg`, `Paillier.keyGen gen`) under
concrete `WithinDCRControl` DCR security (`#5293` tracks full two-party protocol security and
word-level server response). Overheads `(ovC, ovG, kGlue, sGlue, c, d)` are hoisted outside `gen`,
`εDCR`, and DCR hypotheses. -/
theorem fnpWordClient_indcpaControlWithin_paillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ {gen : ℕ → ProbComp Desc} {εDCR : ℕ → ControlProfile → ℝ≥0},
        (∀ n, ∀ desc ∈ (ProbComp.eval (gen n)).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
        Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
          (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) (Paillier.keyGen gen) (fnpWordClientMsg nX) A false n))
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) (Paillier.keyGen gen) (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => fnpConcreteClientError (nX n)
            (εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
              ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩)) n := by
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hof⟩ := fnpWordClient_indcpaControlWithin_of_closeTo hnX
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, fun {gen εDCR} hsize hDCR => ?_⟩
  have hclose : ∀ n, Probability.CloseTo
      ((ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst)
      ((ProbComp.eval (gen n)).map fun desc => encNat desc.modulus) 0 := fun n => by
    have hmap : (ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun desc => encNat desc.modulus := by
      simp only [Paillier.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    exact hmap.symm ▸ Probability.CloseTo.refl _
  simpa only [mul_zero, zero_add, fnpConcreteClientError] using hof hclose hsize hDCR

/-- **Step toward finite-control concrete `(k, s, t, ε)` standard-model, semi-honest,
single-challenge client-message-only privacy for native Paillier** (`Paillier.nativeKeyGen`;
closing the setup gap and full two-party protocol security are tracked in `#5293`): assumes
concrete `WithinDCRControl` DCR security relative to the conditioned law
`Paillier.balancedModulusSetup` (the output law of `genBalancedModulus n` conditioned on
`GoodBalancedPair n`, whereas [KatzLindell2020] states DCR relative to `GenModulus` itself),
hoisting overheads `(ovC, ovG, kGlue, sGlue, c, d)` outside `εDCR` and `hDCR`. -/
theorem fnpWordClient_indcpaControlWithin_nativePaillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ {εDCR : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (dcrRealGame Paillier.balancedModulusSetup)
          (dcrRandomGame Paillier.balancedModulusSetup) Paillier.WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX) A false n))
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => fnpNativeConcreteClientError (nX n)
            (εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
              ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩)) n := by
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hof⟩ := fnpWordClient_indcpaControlWithin_of_closeTo hnX
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, fun {εDCR} hDCR => ?_⟩
  have h := hof Paillier.closeTo_nativeKeyGen_idealKeyGen
    Paillier.mem_support_balancedModulusSetup_size hDCR
  convert h using 4
  dsimp only [fnpNativeConcreteClientError, Paillier.nativeModulusErr]
  push_cast
  ring

/-- **Conditional concrete-to-asymptotic step for standard-model, semi-honest, single-challenge
client-message-only privacy** (`Encryption.INDCPAOn`, `#5293`): assuming concrete finite-control
single-message IND-CPA of `(keyGen, Paillier.encrypt)` against `WithinStageControl encNat` with
negligible bounds along polynomially bounded `StageControlProfile`s, derives asymptotic
`INDCPAOn` client-message privacy for FNP-PSI. -/
theorem fnpWordClientPrivate_of_paillierControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {εCPA : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
      (WithinStageControl encNat) εCPA)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
        Negligible fun n => εCPA n B) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) keyGen (fnpWordClientMsg nX) := by
  obtain ⟨ovC, ovG, hconc⟩ := fnpWordClient_indcpaControlWithin_of_paillier hnX
  have hconc' := hconc hCPA
  intro adversary hA
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinStageControl
  have hpoly : PolynomiallyBounded (fun n => Probability.dyadicSize (nX n + 1)) :=
    Probability.dyadicSize_polynomiallyBounded.comp (hnX.polynomiallyBounded.add (.const 1))
  have hnegMul := (hneg ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
    (ovC.polynomiallyBounded_profile hBc)
    (ovG.polynomiallyBounded_profile hBg)).polynomiallyBounded_mul hpoly
  negligible using fun n => hconc' n B adversary (hwB n)

/-- **Standard-model, semi-honest, single-challenge client-message-only privacy**
(`Encryption.INDCPAOn`, `Paillier.keyGen gen`) recovered from concrete `WithinDCRControl` DCR
bounds negligible along polynomially bounded `ControlProfile`s (client-privacy half of
[FreedmanNissimPinkas2004]; full two-party protocol security and word-level server response remain
open in `#5293`). -/
theorem fnpWordClientPrivate_of_dcrControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) {gen : ℕ → ProbComp Desc}
    {εDCR : ℕ → ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRControl εDCR)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDCR n b) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) (Paillier.keyGen gen) (fnpWordClientMsg nX) :=
  DCR.fnpWordClientPrivate hnX hsize (Paillier.dcr_of_controlWithin hDCR hneg)

/-- **Step toward standard-model, semi-honest, single-challenge client-message-only privacy**
(`Encryption.INDCPAOn`, `Paillier.nativeKeyGen`; closing the setup gap and full two-party protocol
security are tracked in `#5293`): assumes concrete `WithinDCRControl` DCR bounds relative to the
conditioned law `Paillier.balancedModulusSetup` (`genBalancedModulus n` conditioned on
`GoodBalancedPair n`, whereas [KatzLindell2020] states DCR relative to `GenModulus` itself)
negligible along polynomially bounded `ControlProfile`s. -/
theorem fnpWordClientPrivate_native_of_dcrControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) {εDCR : ℕ → ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame Paillier.balancedModulusSetup)
      (dcrRandomGame Paillier.balancedModulusSetup) Paillier.WithinDCRControl εDCR)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDCR n b) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) Paillier.nativeKeyGen
      (fnpWordClientMsg nX) :=
  INDCPAOn.fnpWordClientPrivate hnX
    (Paillier.DCR.indcpaOn_nativePaillier (Paillier.dcr_of_controlWithin hDCR hneg))

/-! ### Section 4: Client-privacy boundaries, sharpness, and concrete breaks -/

/-- **Zero-capacity boundary (`nX n = 0`).** When `nX n = 0`, `fnpValidClientSets` admits only
`(∅, ∅)` (`([], [])`), so every key generator and adversary achieves exact advantage `0` at `n` in
the standard-model, semi-honest, single-challenge client-message-only game. -/
theorem advantage_fnpWordClientGame_eq_zero_of_nX_zero {nX : ℕ → ℕ}
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (adv : AdversaryOf (List ℕ)) {n : ℕ}
    (h0 : nX n = 0) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv) n = 0 := by
  have heq : ProbComp.eval
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv false n) =
      ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv true n) := by
    simp only [Encryption.eval_gameOn]
    refine congrArg (PMF.bind _) (funext fun pk =>
      congrArg (PMF.bind _) (funext fun choice => ?_))
    by_cases hv : fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ = true
    · have hm0 : choice.msg₀ = [] := by
        have h := (decide_eq_true_iff.mp hv).1
        rw [h0, Nat.le_zero, List.length_eq_zero_iff] at h
        exact h
      have hm1 : choice.msg₁ = [] := by
        have h := (decide_eq_true_iff.mp hv).2.1
        rw [h0, Nat.le_zero, List.length_eq_zero_iff] at h
        exact h
      simp [hm0, hm1]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  unfold Encryption.advantage
  rw [heq, Game.advantage_self]

/-- Explicit computable two-stage word-level FNP-PSI IND-CPA distinguisher delegating its guess
stage to `Paillier.totientCPAAdv` on the decoded head ciphertext of `fnpWordClientMsg` to
distinguish `[]` (`fnpRootCoeffs` head `1`) from `[0]` (`fnpRootCoeffs` head `0`). -/
@[expose] def fnpTotientCPAAdv (p q : ℕ) : AdversaryOf (List ℕ) where
  choose _ pk := pure { msg₀ := [], msg₁ := [0], state := pk }
  guess _ pk ct := (Paillier.totientCPAAdv p q).guess 0 pk ((Decoder.bits.list.decode ct).headD [])

/-- Uniform strict-PPT certificate for `fnpTotientCPAAdv p q`, delegating to
`Paillier.isPPT_totientCPAAdv`. -/
theorem isPPT_fnpTotientCPAAdv (p q : ℕ) : (fnpTotientCPAAdv p q).IsPPT (encList encNat) := by
  have hguess := (Paillier.isPPT_totientCPAAdv p q).guess
  exact ⟨by realize_ppt [fnpTotientCPAAdv], by realize_ppt [fnpTotientCPAAdv]⟩

/-- Whenever `keyGen n` produces public key `encNat d.modulus` almost surely and `1 ≤ nX n`,
`fnpTotientCPAAdv d.p d.q` distinguishes `[]` from `[0]` with exact IND-CPA advantage `1` at `n` in
the standard-model, semi-honest, single-challenge client-message-only game. Callers obtain concrete
`Game.IndistinguishableWithin` refutations directly via
`(isPPT_fnpTotientCPAAdv d.p d.q).exists_withinStageControl` and
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_fnpWordClientGame_totientCPAAdv_eq_one {nX : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {n : ℕ} (d : Desc)
    (hpk : (ProbComp.eval (keyGen n)).map Prod.fst = PMF.pure (encNat d.modulus))
    (hnX : 1 ≤ nX n) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv d.p d.q)) n = 1 := by
  have hvalid : fnpValidClientSets nX n (encNat d.modulus) [] [0] = true := by
    simp only [fnpValidClientSets, ofBits_encNat, List.length_nil, List.length_cons,
      Nat.zero_add, decide_eq_true_eq]
    exact ⟨Nat.zero_le _, hnX, Nat.zero_lt_of_lt d.one_lt_modulus⟩
  have hpValid : Paillier.validMessages n (encNat d.modulus) 0 1 = true := by
    simp only [Paillier.validMessages, ofBits_encNat, decide_eq_true_eq]
    exact ⟨Nat.zero_lt_of_lt d.one_lt_modulus, d.one_lt_modulus⟩
  have hcoeffs0 : fnpRootCoeffs d.modulus (nX n) [] = 1 :: List.replicate (nX n) 0 := by
    simp [fnpRootCoeffs, NeZero.ne d.modulus, Nat.mod_eq_of_lt d.one_lt_modulus]
  have hcoeffs1 : ∃ tail, fnpRootCoeffs d.modulus (nX n) [0] = 0 :: tail := by
    simp [fnpRootCoeffs, NeZero.ne d.modulus, Nat.mod_eq_of_lt d.one_lt_modulus]
  have heval (bit : Bool) :
      ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv d.p d.q) bit n) =
      ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt
        (Paillier.totientCPAAdv d.p d.q) (!bit) n) := by
    rw [Encryption.eval_gameOn, Encryption.eval_gameOn, hpk]
    simp only [fnpTotientCPAAdv, Paillier.totientCPAAdv, fnpWordClientMsg, pmf_norm, hvalid,
      hpValid, ↓reduceIte, ofBits_encNat]
    cases bit
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, hcoeffs0, List.mapM_cons, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
      simp only [Decoder.bits.list.decode_enc, List.headD_cons, PMF.bind_const]
    · rcases hcoeffs1 with ⟨tail, htail⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htail, List.mapM_cons, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
      simp only [Decoder.bits.list.decode_enc, List.headD_cons, PMF.bind_const]
  rw [Encryption.advantage, heval false, heval true, Game.advantage_comm]
  exact Paillier.advantage_gameOn_totientCPAAdv_eq_one d hpk

/-- For `n < 3` and `1 ≤ nX n`, `Paillier.nativeKeyGen n` falls back deterministically to `(5, 7)`
(`N = 35`), so `fnpTotientCPAAdv 5 7` achieves exact word-level FNP-PSI IND-CPA advantage `1`.
Callers obtain concrete `Game.IndistinguishableWithin` refutations directly via
`(isPPT_fnpTotientCPAAdv 5 7).exists_withinStageControl` and
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three {nX : ℕ → ℕ} {n : ℕ}
    (hn : n < 3) (hnX : 1 ≤ nX n) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv 5 7)) n = 1 := by
  let d : Desc := ⟨Paillier.balancedFallback, Paillier.valid_balancedFallback⟩
  have hpk : (ProbComp.eval (Paillier.nativeKeyGen n)).map Prod.fst =
      PMF.pure (encNat d.modulus) := by
    simp only [Paillier.nativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map,
      Paillier.eval_genBalancedModulus_lt_three hn, PMF.pure_bind]
    rfl
  exact advantage_fnpWordClientGame_totientCPAAdv_eq_one d hpk hnX

end Cslib.Crypto.Protocols.FNPPSI
