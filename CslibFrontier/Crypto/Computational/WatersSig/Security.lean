/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.WatersSig.Security.Hops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Waters (2005) Standard-Model Signatures: Adaptive EUF-CMA Security from CDH

This module proves asymptotic adaptive existential unforgeability (`SignatureScheme.EUFCMA`) of
the fixed-length scheme `watersSignatureScheme` under `P.G₀.CDH (fun n => PMF.pure (description n))`
alone—with no random oracle and no auxiliary hardness assumptions—and derives
arbitrary-length `WordSignatureScheme.EUFCMA` for `watersWordScheme` (`HashAndSign.scheme`) under
both `P.G₀.CDH` and a polynomial-time collision-resistant `HashFamily H`.

The fixed-length reduction follows Waters (EUROCRYPT 2005), §7.1 (construction) and §7.2, Theorem 2
together with the immediately following paragraph (p. 125; not yet verified against PDF, tracking in
#5293): the published Theorem 2 statement is phrased with a concrete decisional BDH bound, whereas
the following paragraph notes that an existential forgery solves CDH directly and that no artificial
abort is needed. Accordingly, `CDH.eufCma_watersSignatureScheme` formalizes that CDH claim via an
abort-free integer-programming counting reduction rather than the literal decisional-BDH formula
in Theorem 2, and is not yet registered in `CslibFrontierResults`
(primary-source PDF verification and registration deferred; tracking in #5293).

Source-to-Lean mapping and formalization-specific setup choices:
* Symmetric pairing (`§7.1`) ↦ `P : DecodablePairingGroupFamily` with `hSym : P.G₁ = P.G₀.self`.
* Group setup ↦ deterministic polynomial-time `description : ℕ → P.G₀.Desc` (`hDesc`) supplied as
  `fun n => PMF.pure (description n)` to `P.G₀.CDH`;
  `PrimeOrderGroupFamily.CDH.negligible_inv_order` ensures `K n * m n < P.G₀.order (description n)`
  for all sufficiently large `n`.
* Fixed message length (`§7.1`) ↦ `n`-bit `List Bool` messages at security parameter `n` via
  `SignatureScheme` (`watersWordScheme` lifts to arbitrary `List Bool` via `HashFamily H`).
* Admitted forgers ↦ uniform strict oracle-PPT word forgers (`IsOraclePPT (encProd encBits encBits)`
  in `SignatureScheme.EUFCMA`) with asymptotic `Negligible` success probability.
* Formalization-specific setup choices: saved-coin query budget `Q n`
  (`IsOraclePPTOn.exists_savedCoins`), dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)`, `P.G₀.sampleExp` exponent sampling, canonical word
  encoders/decoders with `DecodablePairingGroupFamily.elem₀OrZero`, and a pre-sampled signing
  randomness bank (`bank` of `Q` exponents) in `watersCDHWordAdversary`.

Internal algebraic embedding, word-level simulator primitives, and game-hop proofs live in the
privately imported companion modules `WatersSig.Security.Algebra` and `WatersSig.Security.Hops`.

## Main definitions

* `Cslib.Crypto.Waters.watersQueryBudget`: replay query and coin-length budget `Q` for a `WatersSig`
  forger at security parameter `n`.
* `Cslib.Crypto.Waters.watersCDHWordAdversary`: explicit uniform strict-PPT word-level CDH
  reduction adversary.

## Main results

* `Cslib.Crypto.Waters.computableInPolyTime_watersQueryBudget`,
  `Cslib.Crypto.Waters.isPPTOn_watersCDHWordAdversary`: efficiency certificates.
* `Cslib.Crypto.Waters.succProbability_eufCmaGame_waters_le`: concrete EUF-CMA-to-CDH reduction
  inequality.
* `Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme`: adaptive `SignatureScheme.EUFCMA` of
  fixed-length `watersSignatureScheme` under `P.G₀.CDH` alone (unregistered CDH step following
  Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following paragraph, p. 125, not yet verified
  against PDF; not yet registered in `CslibFrontierResults`, tracking in #5293).
* `Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme`: adaptive `WordSignatureScheme.EUFCMA` of
  `watersWordScheme` under `P.G₀.CDH` and `hH : HashFamily H` (Waters, EUROCRYPT 2005, §7.1, not
  yet verified against PDF; [KatzLindell2020], Theorem 13.4, p. 468, locator not verified;
  tracking in #5293).

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Theorem 13.4, p. 468, locator not verified; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

private theorem eventually_lt_order_of_cdh (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hCDH : F.CDH fun n => PMF.pure (description n))
    {bound : ℕ → ℕ} (hbound : PolynomiallyBounded bound) :
    ∀ᶠ n in Filter.atTop, bound n < F.order (description n) := by
  have hneg : Negligible fun n => ((F.order (description n) : ℝ≥0))⁻¹ :=
    PrimeOrderGroupFamily.CDH.negligible_inv_order hCDH
  have hpoly : PolynomiallyBounded fun n => bound n + 1 := hbound.add (.const 1)
  have hev := hneg.eventually_le_inv_polynomial hpoly fun _ => Nat.succ_pos _
  filter_upwards [hev] with n hn
  have hord : (0 : ℝ) < F.order (description n) := by exact_mod_cast (F.prime_order _).pos
  have h1 : (1 : ℝ) / (F.order (description n) : ℝ) ≤ 1 / (bound n + 1 : ℝ) := by
    simpa [one_div] using hn
  have h2 : (bound n + 1 : ℝ) ≤ F.order (description n) :=
    (one_div_le_one_div hord (by positivity)).mp h1
  exact_mod_cast (by linarith : (bound n : ℝ) < F.order (description n))

/-- Replay query and coin-length budget `Q` for a `WatersSig` forger at security parameter `n`. -/
def watersQueryBudget (cCoins degCoins cEnc kEnc : ℕ) (n descLen : ℕ) : ℕ :=
  let e := cEnc * (descLen + 1) ^ kEnc
  cCoins * (2 * n + 2 + watersPKLenBound e n) ^ degCoins

/-- `watersQueryBudget` is polynomial-time computable in unary `n` when `description` is
polynomial-time computable. -/
theorem computableInPolyTime_watersQueryBudget (P : PrimeOrderGroupFamily)
    {description : ℕ → P.Desc} (hDesc : ComputableInPolyTime description encUnary P.encDesc)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ComputableInPolyTime
      (fun n => watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.encDesc (description n)).length)
      encUnary encUnary := by
  realize_ppt [watersQueryBudget, watersPKLenBound]

private theorem waters_coinsLen_le_budget (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (g₁ g₂ u' : P.G₀.Carrier (description n)) (us : List (P.G₀.Carrier (description n)))
    (hus : us.length = n) :
    let d := description n
    let pkWord := encWatersPK ⟨n, P.G₀.encode d g₁, P.G₀.encode d g₂, P.G₀.encode d u',
      us.map (P.G₀.encode d)⟩
    watersCoinsLen cCoins degCoins n pkWord ≤
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length := by
  intro d pkWord
  have hpkBound := @length_watersPK_le_of_bound n
    (cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc) (P.G₀.encode d g₁)
    (P.G₀.encode d g₂) (P.G₀.encode d u') (us.map (P.G₀.encode d))
    (hlen d g₁) (hlen d g₂) (hlen d u') (by simpa using hus)
    (List.forall_mem_map.mpr fun _ _ => hlen d _)
  dsimp only [watersCoinsLen, watersQueryBudget, pkWord]
  refine Nat.mul_le_mul_left cCoins (Nat.pow_le_pow_left ?_ degCoins)
  enc_len

/-- Explicit word-level CDH reduction adversary extracted from a saved-coin realization
`(machine, cCoins, degCoins)` of a `WatersSig` forger. -/
noncomputable def watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ℕ → P.G₀.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n input => do
    let (d, uWord, vWord) := input
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let k ← ProbComp.sampleDyadicIndex n
    let x' ← ProbComp.sampleDyadicIndex (2 * Q)
    let xs ← (ProbComp.sampleDyadicIndex (2 * Q)).replicate n
    let y' ← P.G₀.sampleExp n d
    let ys ← (P.G₀.sampleExp n d).replicate n
    let bank ← (P.G₀.sampleExp n d).replicate Q
    watersCDHWordTail P machine cCoins degCoins n d uWord vWord
      ⟨k, dyadicSize (2 * Q), x', xs, y', ys⟩ bank

/-- `watersCDHWordAdversary` is uniformly strict PPT on `P.G₀.encWordCDHInput`. -/
theorem isPPTOn_watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {kPT : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    IsPPTOn P.G₀.encWordCDHInput encBits (fun x =>
      watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc x.1 x.2) := by
  have _ := isPPTOn_watersSimReplay P machine
  have _ := computableInPolyTime_watersCDHWordFinish P
  have _ : IsPPTOn encUnary encNat ProbComp.sampleDyadicIndex :=
    ((Probability.isPPTOn_sampleDyadicIndex (ComputableInPolyTime.id' (encIn := encUnary))).map
      ComputableInPolyTime.unary_to_binary).congr fun _ => by simp
  have _ : ComputableInPolyTime dyadicSize encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.unary_dyadicSize
  realize_ppt [watersCDHWordAdversary, watersCDHWordTail, watersSimPKWord, watersCoinsLen,
    watersQueryBudget, watersPKLenBound, PrimeOrderGroupFamily.encWordCDHInput]

private theorem simIdeal_le_cdhWordGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    Game.advantage
      (watersSimNoLogGame P description machine cCoins degCoins Q n)
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro advWord Q
  let d := description n
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  have hcdh : P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                (ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
                  (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
                    (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
                      watersCDHWordTailGame P machine cCoins degCoins n d α β
                        ⟨k.val, m, x'.val, List.ofFn fun i => (xs i).val, y', List.ofFn ys⟩
                        (List.ofFn bank) := by
    dsimp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup,
      advWord, watersCDHWordAdversary, watersCDHWordTailGame, K, m, d, Q]
    simp only [ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex,
      ProbComp.eval_replicate_iid, PMF.iid_map, PMF.iid_uniformOfFintype, pmf_norm]
    rfl
  rw [hcdh]
  dsimp only [watersSimNoLogGame]
  peel_binds α β k x' xs
  exact simIdealInner_le_cdhWord P description machine cCoins degCoins Q n α β k x' xs

/-- Concrete EUF-CMA reduction inequality for `watersSignatureScheme`: bounds the forging
probability of any saved-coin-realized `adversary` at parameter `n` in terms of the CDH word-game
success probability of `watersCDHWordAdversary` whenever `K * m < P.G₀.order (description n)`. -/
theorem succProbability_eufCmaGame_waters_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ a (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary a.1 a.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits a).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits a)) s)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      2 * (K : ℝ) * m *
        ((Game.succProbability
          (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
          (1 + n + Q : ℝ) / 2 ^ n) + (3 + n + Q : ℝ) / 2 ^ n := by
  intro advWord Q K m
  have hcoins := waters_coinsLen_le_budget P description cCoins degCoins cEnc kEnc n hlen
  have hadv1 : (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) +
        (3 + n + Q : ℝ) / 2 ^ n :=
    Game.coe_succProbability_le_add_of_advantage_le <| by
      exact_mod_cast eufCmaGame_waters_le_realIdeal P hSym description hDesc adversary machine
        cCoins degCoins Q n hcoins hrunCoins
  have hreal := realIdeal_le_simIdeal P hSym description machine cCoins degCoins Q n hcoins hOrd.le
  have hadv2 : (Game.succProbability
        (watersSimNoLogGame P description machine cCoins degCoins Q n) : ℝ) ≤
      (Game.succProbability
        (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
        (1 + n + Q : ℝ) / 2 ^ n :=
    Game.coe_succProbability_le_add_of_advantage_le <| by
      exact_mod_cast simIdeal_le_cdhWordGame P description machine cCoins degCoins cEnc kEnc n
  nlinarith [show (0 : ℝ) ≤ 2 * (K : ℝ) * m by positivity]

/-- **Unregistered adaptive EUF-CMA security step for the fixed-length `watersSignatureScheme` in
the standard model** (not yet verified against PDF; tracking in #5293): if
`P.G₀.CDH (fun n => PMF.pure (description n))` holds for a symmetric pairing group family `P`
(`hSym : P.G₁ = P.G₀.self`) and a deterministic polynomial-time group-description family
`description : ℕ → P.G₀.Desc` (`hDesc`), then `watersSignatureScheme P hSym description hDesc` is
`SignatureScheme.EUFCMA`-secure under `P.G₀.CDH` alone (no random oracle or auxiliary hardness
assumptions; cf. `CDH.eufCma_watersWordScheme`, which additionally uses `hH : HashFamily H`).

* **Literature correspondence (Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following
  paragraph, p. 125, not yet verified against PDF; tracking in #5293):** §7.1 gives the fixed-length
  construction and §7.2 states the security result and sketches how the reduction differs from IBE;
  the published Theorem 2 statement prints a concrete decisional-BDH bound, while the immediately
  following paragraph notes that an existential forgery solves CDH directly and that no artificial
  abort step is needed. This theorem formalizes that CDH claim via an abort-free counting
  reduction rather than Theorem 2's literal decisional-BDH bound, and is not yet registered in
  `CslibFrontierResults` (primary-source PDF verification and registration deferred; tracking in
  #5293).
* **Source-to-Lean mapping:** symmetric pairing `G × G → G_T` ↦ `P : DecodablePairingGroupFamily`
  with `hSym : P.G₁ = P.G₀.self`; setup at `n` ↦ `fun n => PMF.pure (description n)` via `hDesc`;
  fixed message length `n` ↦ `n`-bit `List Bool` messages in `SignatureScheme` (`msg.length = n`);
  admitted forgers ↦ uniform strict oracle-PPT word forgers
  (`IsOraclePPT (encProd encBits encBits)` in `SignatureScheme.EUFCMA`); conclusion ↦ asymptotic
  `Negligible` forgery probability matching asymptotic `P.G₀.CDH`.
* **Formalization-specific setup choices:** dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)` for the replay query budget `Q n = watersQueryBudget ...`
  from `IsOraclePPTOn.exists_savedCoins`; `P.G₀.sampleExp` sampling (contributing negligible gaps
  `(1 + n + Q n) / 2 ^ n` and `(3 + n + Q n) / 2 ^ n`); canonical bit-string encodings/decoders and
  `DecodablePairingGroupFamily.elem₀OrZero` for unconditional word-length bounds; a pre-sampled bank
  of `Q` signing exponents in `watersCDHWordAdversary`; and
  `PrimeOrderGroupFamily.CDH.negligible_inv_order` deriving `K n * m n < p` eventually from
  `P.G₀.CDH`. -/
theorem CDH.eufCma_watersSignatureScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n)) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  apply SignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  obtain ⟨cEnc, kEnc, hlen⟩ := P.G₀.exists_length_encode_le
  obtain ⟨kPT, Control, hfin, machine, cCoins, degCoins, _, hrunCoins⟩ :=
    hadversary.on.exists_savedCoins
  let Q (n : ℕ) : ℕ :=
    watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  let K (n : ℕ) : ℕ := Probability.dyadicSize n
  let m (n : ℕ) : ℕ := Probability.dyadicSize (2 * Q n)
  let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
  have hQPoly : ComputableInPolyTime Q encUnary encUnary :=
    computableInPolyTime_watersQueryBudget P.G₀ hDesc cCoins degCoins cEnc kEnc
  have hQPb : PolynomiallyBounded fun n =>
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length := by
    obtain ⟨cQ, dQ, hQle⟩ := hQPoly.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨cQ, dQ, fun n => by simpa using hQle n⟩
  have hKmPoly : PolynomiallyBounded fun n => K n * m n := by fun_prop
  have hOrd := eventually_lt_order_of_cdh P.G₀ hCDH hKmPoly
  have hcdhNeg : Negligible fun n => Game.succProbability
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) :=
    (P.toDecodableG₀.cdh_iff_encoded _).mp hCDH advWord
      (isPPTOn_watersCDHWordAdversary P hDesc machine cCoins degCoins cEnc kEnc)
  negligible eventually (hOrd.mono fun n hn =>
    succProbability_eufCmaGame_waters_le P hSym description hDesc adversary machine
      cCoins degCoins cEnc kEnc n hlen hrunCoins hn)

/-- **Standard-model EUF-CMA security on arbitrary-length messages** (Waters, EUROCRYPT 2005,
§7.1, not yet verified against PDF; [KatzLindell2020], Theorem 13.4, p. 468, locator not
verified; tracking in #5293): unlike the fixed-length `watersSignatureScheme`, arbitrary-length
`WordSignatureScheme.EUFCMA` for `watersWordScheme` requires **both**
`hCDH : P.G₀.CDH fun n => PMF.pure (description n)` and a polynomial-time length-preserving
collision-resistant `hH : HashFamily H` (via `SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily` and
`HashAndSign.scheme`). -/
theorem CDH.eufCma_watersWordScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n))
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (watersWordScheme P hSym description hDesc H hH.polyTime hH.length_eq).EUFCMA :=
  (CDH.eufCma_watersSignatureScheme P hSym description hDesc hCDH).wordEUFCMA_of_hashFamily hH

end Cslib.Crypto.Waters
