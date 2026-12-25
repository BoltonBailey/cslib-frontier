/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Pairing.BDN.Forking
public import CslibFrontier.Crypto.Computational.Pairing.BDN.Security
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Existential finite-control KOSK step, recovery, and concrete refutations for `Pairing.BDN`

Provides an intermediate existential finite-control saved-coin co-CDH step, asymptotic KOSK
recovery via `Pairing.ControlConcrete`, and `0`-query concrete lower bounds and `Game.SuccWithin`
refutations for the intermediate BDN multi-signature models in
`CslibFrontier.Crypto.Computational.Pairing.BDN`,
`CslibFrontier.Crypto.Computational.Pairing.BDN.Security`, and
`CslibFrontier.Crypto.Computational.Pairing.BDN.Forking`:

* **Intermediate model and scope boundaries:**
  - `koskWordGame` / `KoskWordUnforgeable` formalizes an intermediate unweighted KOSK step (after
    [Boldyreva2003], with co-signer secret keys output directly, no proof-of-possession
    registration, and a deterministic group-description schedule `PMF.pure (description n)`),
    **not** the full plain-public-key or proof-of-possession multi-signature theorem of
    [BonehDrijversNeven2018].
  - Plain-public-key `BDN.eufCmaGame`
    (`CslibFrontier/Crypto/Computational/Pairing/BDN/Forking.lean`) has its word-level certified
    asymptotic co-CDH reduction in
    `CslibFrontier/Crypto/Computational/Pairing/BDN/ForkingSecurity.lean`
    (`bdnForkCoCDHAdversary`, `coCdhGame_bdnForkCoCDHAdversary_eq`, `CoCDH.plainWordEufCma_bdn`),
    while finite-control extraction for plain-public-key BDN is not included here.
  - `exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT` is an intermediate existential step
    falling short of a concrete `(t, Qs, Qro) ↦ (t', ε')` bound: it assumes asymptotic
    `A.IsOraclePPT`, derives the saved-coin native machine `(k, Control, machine)`, polynomial
    parameters `(c, e, keyC, keyD)` (hence `budget := savedCoinBudget c e keyC keyD n`), and
    pointwise Coron inequality (with factor `5.44 * (budget + 1)` and `2 ^ (-n)` sampling slack)
    from `DecodablePairingGroupFamily.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh` in
    `CslibFrontier/Crypto/Computational/Pairing/BLSSecurity.lean`, and extracts a finite-control
    `ControlProfile` `B` via `exists_withinControlProfile_of_isPPTOn`. Both `(c, e, keyC, keyD)`
    and `B` are existentially chosen *after* `A` and `description` with no adversary-independent
    bound from `A`'s runtime, control size, or query counts, so this step cannot yield a fixed-`n`
    bound or transfer `Game.SuccWithin` from `coCdhGame` to `koskWordGame`; an explicit
    `(t, Qs, Qro) ↦ (B, budget)` overhead map remains open under `#4088` and `#5285`.
  - `koskWordUnforgeable_of_controlWithin` recovers asymptotic `KoskWordUnforgeable` from concrete
    `PairingGroupFamily.WithinCoCDHControl` hardness via
    `PairingGroupFamily.cocdh_of_controlWithin`.
* **`0`-query guessing lower bound, exact floors, and `Game.SuccWithin` refutations** (original
  concrete witnesses, not endpoints of the cited papers):
  - `koskZeroSigWordForger` (`0`-query uniform strict oracle-PPT word forger) achieves win
    probability lower bound `(P.G₀.order (description n))⁻¹` in `koskWordGame`
    (`succProbability_koskWordGame_zeroSig_ge`), refuting concrete `Game.SuccWithin` below
    `(P.G₀.order (description n))⁻¹` (`not_succWithin_koskWordGame_of_zeroSig`).
  - `koskZeroSigForger` (`0`-query `CallBounded 0 0` typed KOSK forger) achieves exact win
    probability `(2 * q - 1) / q ^ 2` in `koskGame` (`succProbability_koskGame_zeroSig_eq`),
    refuting `Game.SuccWithin` below `(2 * q - 1) / q ^ 2` (`not_succWithin_koskGame_of_zeroSig`).
  - `bdnZeroSigForger` (`0`-query `CallBounded 0 0 0` plain-PK BDN forger) achieves exact win
    probability `(q ^ 3 - (q - 1) ^ 3) / q ^ 3` in `BDN.eufCmaGame`
    (`succProbability_bdnEufCmaGame_zeroSig_eq`), refuting `Game.SuccWithin` below
    `(q ^ 3 - (q - 1) ^ 3) / q ^ 3` (`not_succWithin_bdnEufCmaGame_of_zeroSig`).

## Main definitions

* `Cslib.Crypto.BDN.koskZeroSigWordForger`, `Cslib.Crypto.BDN.koskZeroSigForger`,
  `Cslib.Crypto.BDN.bdnZeroSigForger`: explicit `0`-query signature-guessing forgers for
  `koskWordGame`, `koskGame`, and `BDN.eufCmaGame`.

## Main results

* `Cslib.Crypto.BDN.exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT`,
  `Cslib.Crypto.BDN.koskWordUnforgeable_of_controlWithin`: intermediate existential finite-control
  saved-coin KOSK step and asymptotic recovery under `PairingGroupFamily.WithinCoCDHControl`.
* `Cslib.Crypto.BDN.isOraclePPT_koskZeroSigWordForger`,
  `Cslib.Crypto.BDN.isQueryBounded_koskZeroSigWordForger`,
  `Cslib.Crypto.BDN.succProbability_koskWordGame_zeroSig_ge`,
  `Cslib.Crypto.BDN.not_succWithin_koskWordGame_of_zeroSig`: `0`-query word-level KOSK guessing
  lower bound and `Game.SuccWithin` refutation.
* `Cslib.Crypto.BDN.succProbability_koskGame_zeroSig_eq`,
  `Cslib.Crypto.BDN.not_succWithin_koskGame_of_zeroSig`,
  `Cslib.Crypto.BDN.succProbability_bdnEufCmaGame_zeroSig_eq`,
  `Cslib.Crypto.BDN.not_succWithin_bdnEufCmaGame_of_zeroSig`: exact `0`-query guessing floors
  and `Game.SuccWithin` refutations for `koskGame` and plain-PK `BDN.eufCmaGame`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Boldyreva2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (pp. 627–629).
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Existential finite-control saved-coin KOSK step and asymptotic recovery -/

/-- **Intermediate existential step (falling short of a concrete `(t, Qs, Qro) ↦ (t', ε')` bound;
open under `#4088` and `#5285`)**: for every uniform strict oracle-PPT word-level KOSK forger `A`
and deterministic polynomial-time group description schedule `description`, there exist a compiled
saved-coin native machine `(k, Control, machine)`, polynomial parameters `(c, e, keyC, keyD)`, and
a polynomially bounded `ControlProfile` `B` (all existentially chosen *after* both `A` and
`description`, with no adversary-independent bound from `A`'s running time, control size, or query
counts) such that `P.blsBankedCoCDHAdversary machine c e keyC keyD` satisfies
`WithinCoCDHControl P.toPairingGroupFamily n B` at every `n`, and `koskWordGame` obeys the
pointwise saved-coin Coron inequality with factor `5.44 * (budget + 1)` and `2 ^ (-n)` sampling
slack (`budget := savedCoinBudget c e keyC keyD n`). Because `(c, e, keyC, keyD)` and `B` depend
existentially on `A`, this step cannot yield a fixed-`n` concrete bound or transfer
`Game.SuccWithin` from `coCdhGame` to `koskWordGame`. -/
theorem exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : KoskWordForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ,
        PairingGroupFamily.WithinCoCDHControl P.toPairingGroupFamily n B
          (P.blsBankedCoCDHAdversary machine c e keyC keyD)) ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (koskWordGame P description A n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
                (P.blsBankedCoCDHAdversary machine c e keyC keyD) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  obtain ⟨k, Control, hfin, machine, c, e, keyC, keyD, hbls⟩ :=
    P.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh hdescPB
      (isOraclePPT_koskToBlsWord P hdesc hA)
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    exists_withinControlProfile_of_isPPTOn (P.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD)
  exact ⟨k, Control, hfin, machine, c, e, keyC, keyD, B, hBpoly, hBwithin, fun n =>
    (NNReal.coe_le_coe.mpr (succProbability_koskWordGame_le_bls P description A n)).trans (hbls n)⟩

/-- **Asymptotic recovery of word-level KOSK unforgeability from finite-control co-CDH**: if
`P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))` satisfies `Game.SuccWithin` against
`PairingGroupFamily.WithinCoCDHControl P.toPairingGroupFamily` with negligible concrete error along
every polynomially bounded `ControlProfile`, then `KoskWordUnforgeable P description` holds. -/
theorem koskWordUnforgeable_of_controlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin
      (P.G₀.coCdhGame P.G₁ fun m => PMF.pure (description m))
      (PairingGroupFamily.WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    KoskWordUnforgeable P description :=
  CoCDH.koskWordUnforgeable P
    (PairingGroupFamily.cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdesc

/-! ### `0`-query guessing lower bound, exact floors, and `Game.SuccWithin` refutations -/

/-- Explicit `0`-query uniform strict oracle-PPT word-level KOSK guesser outputting `mult = 1`,
`coSignerSks = []`, `msg = []`, and `sig = encode 0`. -/
@[expose] def koskZeroSigWordForger (P : PairingGroupFamily) : KoskWordForger P :=
  fun _ d _ => pure ⟨1, [], [], P.G₀.encode d 0⟩

/-- `koskZeroSigWordForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_koskZeroSigWordForger (P : PairingGroupFamily) :
    (koskZeroSigWordForger P).IsOraclePPT := by
  realize_ppt [KoskWordForger.IsOraclePPT, koskZeroSigWordForger]

/-- `koskZeroSigWordForger` issues zero random-oracle queries at every `(n, d, pk)`. -/
theorem isQueryBounded_koskZeroSigWordForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (koskZeroSigWordForger P n d pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `koskZeroSigWordForger` wins `koskWordGame` with probability at least
`(P.G₀.order (description n))⁻¹` (lower bound since `H₀([]) = 0` suffices, while honestly sampled
degenerate `α = 0` keys can also accept). -/
theorem succProbability_koskWordGame_zeroSig_ge (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    ((P.G₀.order (description n) : ℝ≥0)⁻¹) ≤
      Game.succProbability
        (koskWordGame P description (koskZeroSigWordForger P.toPairingGroupFamily) n) := by
  let d := description n
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [koskWordGame, koskZeroSigWordForger, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  have hq : 1 < P.G₀.order d := (P.G₀.prime_order d).one_lt
  have helem : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  have h0 : (P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) &&
      decide (1 % P.G₀.order d ≠ 0) &&
      decide (P.pairEncoded (d, P.G₀.encode d (0 : P.G₀.Carrier d),
          koskAggKeyWord P.toPairingGroupFamily d
            (P.G₁.encode d (α • P.G₁.generator d)) 1 []) =
        P.pairEncoded (d, P.G₀.encode d (0 : P.G₀.Carrier d),
          P.G₁.encode d (P.G₁.generator d)))) = true := by
    simp only [helem, Nat.mod_eq_of_lt hq, ne_eq, one_ne_zero, not_false_eq_true, decide_true,
      Bool.and_true, koskAggKeyWord, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
      map_zero, LinearMap.zero_apply]
  rw [show ROMSignature.oracle (P.G₀.Carrier d) [] [] =
      (ROMSignature.oracle (P.G₀.Carrier d) []).run [] from rfl,
    run_oracle_of_lookup_eq_none (by rfl)]
  simp only [List.contains_nil, Bool.not_false, Bool.and_true, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [Nat.card_eq_fintype_card] using P.G₀.card_carrier d
  change _ ≤ _ * PMF.pure _ true
  rw [show (P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) &&
      decide (1 % P.G₀.order d ≠ 0) &&
      decide (P.pairEncoded (d, P.G₀.encode d (0 : P.G₀.Carrier d),
          koskAggKeyWord P.toPairingGroupFamily d
            (P.G₁.encode d (α • P.G₁.generator d)) 1 []) =
        P.pairEncoded (d, P.G₀.encode d (0 : P.G₀.Carrier d),
          P.G₁.encode d (P.G₁.generator d)))) = true from h0]
  simp [d, PMF.uniformOfFintype_apply, hcard]

/-- Any concrete resource predicate `Within` admitting `koskZeroSigWordForger` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(P.G₀.order (description n))⁻¹`. -/
theorem not_succWithin_koskWordGame_of_zeroSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → KoskWordForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (koskZeroSigWordForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A k => koskWordGame P description A k) Within ε :=
  Game.SuccWithin.not_of_lt n r (koskZeroSigWordForger P.toPairingGroupFamily) hwithin
    (hε.trans_le (succProbability_koskWordGame_zeroSig_ge P description n))

/-- Explicit `0`-query typed `KoskForger` outputting `mult = 1`, `coSignerSks = []`, `msg = []`,
and `sig = 0`. -/
@[expose] noncomputable def koskZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure ⟨1, [], [], 0⟩

/-- `koskZeroSigForger` makes zero signing and zero hash queries. -/
theorem callBounded_koskZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (koskZeroSigForger P d).CallBounded 0 0 := fun _ _ =>
  ⟨.pure _ 0, .pure _ 0⟩

/-- Exact success probability of `koskZeroSigForger` in `koskGame`:
`(2 * q - 1) / q ^ 2` where `q = P.G₀.order d`. -/
theorem succProbability_koskGame_zeroSig_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    Game.succProbability (koskGame P d (koskZeroSigForger P d)) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hgame : koskGame P d (koskZeroSigForger P d) =
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d []) := by
    rw [koskGame_eq]
    simp only [koskZeroSigForger, ROMSignature.eufCmaGame,
      PairingGroupFamily.blsZeroSigForger, PairingGroupFamily.blsTypedROMScheme, interp_norm,
      StateT.run_pure, run_oracle_of_lookup_eq_none List.lookup_nil, List.contains_nil,
      Bool.not_false, Bool.and_true, pmf_norm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun α => ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (P.G₀.Carrier d))) (funext fun h => ?_)
    apply congrArg PMF.pure
    refine decide_eq_decide.mpr ?_
    simp [KoskWins, multiVerify, koskKeys, keyAgg, eq_comm]
  rw [hgame, P.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq d []]

/-- Any concrete resource predicate `Within` admitting `koskZeroSigForger P d` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(2 * q - 1) / q ^ 2`. -/
theorem not_succWithin_koskGame_of_zeroSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → KoskForger P d → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (koskZeroSigForger P d))
    (hε : ε n r < ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin (fun A _ => koskGame P d A) Within ε :=
  Game.SuccWithin.not_of_lt n r (koskZeroSigForger P d) hwithin
    (by rwa [succProbability_koskGame_zeroSig_eq])

/-- Explicit `0`-query plain-PK BDN `Forger` outputting `pks = [pk]`, `msg = []`, `sig = 0`. -/
@[expose] noncomputable def bdnZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := pure ⟨[pk], [], 0⟩

/-- `bdnZeroSigForger` makes zero signing, `H₀`, and `H₁` queries. -/
theorem callBounded_bdnZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (bdnZeroSigForger P d).CallBounded 0 0 0 := fun _ _ =>
  ⟨.pure _ 0, .pure _ 0, .pure _ 0⟩

/-- Exact success probability of `bdnZeroSigForger` in plain-PK `BDN.eufCmaGame`:
`(q ^ 3 - (q - 1) ^ 3) / q ^ 3` where `q = P.G₀.order d` (strictly larger than `(2 * q - 1) / q ^ 2`
for all prime `q ≥ 2`, since `(q - 1) ^ 2 / q ^ 3 > 0` due to `H₁([pk])(pk) = 0`). -/
theorem succProbability_bdnEufCmaGame_zeroSig_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    Game.succProbability (eufCmaGame P d (bdnZeroSigForger P d)) =
      ((P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 3 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let e₀ : ZMod q ≃ P.G₀.Carrier d := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  let U := PMF.uniformOfFintype (ZMod q)
  have hwin_iff (α γ : ZMod q) (w : P.G₁.Carrier d → ZMod q) :
      Wins (α • P.G₁.generator d) ⟨⟨[α • P.G₁.generator d], [], 0⟩, e₀ γ, w⟩ [] ↔
        α = 0 ∨ γ = 0 ∨ w (α • P.G₁.generator d) = 0 := by
    simp only [Wins, plainMultiVerify, ne_eq, List.cons_ne_nil, List.nodup_singleton,
      List.mem_singleton, List.not_mem_nil, not_false_eq_true, true_and, multiVerify, keyAgg,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_zero,
      LinearMap.zero_apply, e₀, Equiv.ofBijective_apply, map_smul, LinearMap.smul_apply,
      P.pair_generator, smul_smul]
    rw [eq_comm, ← zero_smul (ZMod q) (P.GT.generator d),
      (P.GT.toFamily.smul_generator_injective d).eq_iff, mul_eq_zero, mul_eq_zero]
    tauto
  have heq : eufCmaGame P d (bdnZeroSigForger P d) = U.bind fun α => U.bind fun γ =>
      U.bind fun w₀ => PMF.pure (decide (α = 0 ∨ γ = 0 ∨ w₀ = 0)) := by
    rw [eufCmaGame_eq]
    refine congrArg (PMF.bind U) (funext fun α => ?_)
    have h0 : ROMSignature.oracle (P.G₀.Carrier d) [] [] = _ :=
      run_oracle_of_lookup_eq_none (q := ([] : List Bool)) (cache := []) (by rfl)
    have h1 : ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d))
        [α • P.G₁.generator d] [] = _ :=
      run_oracle_of_lookup_eq_none (q := [α • P.G₁.generator d]) (cache := []) (by rfl)
    simp only [bdnZeroSigForger, bdnRun, pure_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
      StateT.run_pure, gameHandler]
    simp only [StateT.run, h0, h1, pmf_norm]
    rw [← PMF.uniformOfFintype_map_equiv e₀]
    simp only [pmf_norm]
    refine congrArg (PMF.bind U) (funext fun γ => ?_)
    simp_rw [decide_eq_decide.mpr (hwin_iff α γ _)]
    simpa only [← PMF.bind_pure_comp, Function.comp_def, PMF.map_comp, pmf_norm] using
      congrArg (PMF.map fun w₀ => decide (α = 0 ∨ γ = 0 ∨ w₀ = 0))
        (PMF.uniformOfFintype_pi_map_eval (π := fun _ => ZMod q) (α • P.G₁.generator d))
  have hqpos : 0 < q := (P.G₀.prime_order d).pos
  rw [Game.succProbability, heq, Probability.PMF.uniformOfFintype_bind_apply, ZMod.card,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    show (U.bind fun γ => U.bind fun w₀ => PMF.pure (decide ((0 : ZMod q) = 0 ∨ γ = 0 ∨ w₀ = 0)))
        true = 1 from by simp [PMF.bind_const],
    Finset.sum_congr rfl (g := fun _ => (2 * (q : ℝ≥0∞) - 1) / (q : ℝ≥0∞) ^ 2) fun α hα => by
      simpa only [(Finset.mem_erase.mp hα).1, false_or, ZMod.card] using
        Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true (0 : ZMod q) 0,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  ennreal_to_nnreal
  rw [ENNReal.toNNReal_sub ENNReal.one_ne_top]
  ennreal_to_nnreal
  rw [show q ^ 3 - (q - 1) ^ 3 = q ^ 2 + (q - 1) * (2 * q - 1) from by
      zify [hqpos, Nat.pow_le_pow_left (Nat.sub_le q 1) 3, (by omega : 1 ≤ 2 * q)]
      ring,
    show (2 : ℝ≥0) * (q : ℝ≥0) - 1 = ((2 * q - 1 : ℕ) : ℝ≥0) from by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ 2 * q)), NNReal.coe_natCast,
        Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast
      ring]
  push_cast
  rw [show (q : ℝ≥0) = ((q - 1 : ℕ) : ℝ≥0) + 1 from by exact_mod_cast (by omega : q = q - 1 + 1)]
  field_simp

/-- Any concrete resource predicate `Within` admitting `bdnZeroSigForger P d` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(q ^ 3 - (q - 1) ^ 3) / q ^ 3`. -/
theorem not_succWithin_bdnEufCmaGame_of_zeroSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → Forger P d → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (bdnZeroSigForger P d))
    (hε : ε n r <
      ((P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 3) :
    ¬ Game.SuccWithin (fun A _ => eufCmaGame P d A) Within ε :=
  Game.SuccWithin.not_of_lt n r (bdnZeroSigForger P d) hwithin
    (by rwa [succProbability_bdnEufCmaGame_zeroSig_eq])

end Cslib.Crypto.BDN
