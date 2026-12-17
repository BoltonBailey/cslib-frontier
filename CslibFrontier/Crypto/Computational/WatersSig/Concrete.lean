/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.WatersSig.Security
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete bounds and refutations for Waters (2005) signatures

This module complements `CslibFrontier/Crypto/Computational/WatersSig/Security.lean` with
concrete finite-control bounds and sharpness/attack refutations for Waters (2005) standard-model
signatures (Waters, EUROCRYPT 2005, §7.1–7.2):

* **Concrete `watersSignatureScheme` and `watersWordScheme` transfers:** defines the explicit error
  surface `watersConcreteError` and fixed-length signature length bound `watersSigLenBound`
  (`length_watersSign_le`, `computableInPolyTime_watersSigLenBound`), and derives concrete
  `WithinWordCDHControl` and `WithinCollisionControl` bounds for any uniform strict oracle-PPT
  forger without caller-supplied reduction profiles
  (`succProbability_watersSignatureScheme_le_of_controlWithin`,
  `succProbability_watersWordScheme_le_of_controlWithin`).
* **Concrete signature breaks and sharpness:** `watersZeroForger` is a `0`-query uniform
  oracle-PPT forger achieving advantage at least `(order (description n))⁻¹ - 2⁻ⁿ`
  (`inv_order_sub_le_succProbability_watersZeroForger`), refuting concrete `Game.SuccWithin` and
  asymptotic `EUFCMA` on bounded-order setups
  (`not_watersSignatureScheme_succWithin_of_order_le`,
  `not_eufCma_watersSignatureScheme_of_bounded_order`);
  `not_watersWordScheme_succWithin_of_collision` lifts `WordSignatureScheme.fixedPairForger` to a
  `1`-query `= 1` concrete refutation of `watersWordScheme` under key-independent hash collisions.

For asymptotic `EUFCMA` recovery from finite-control `WithinWordCDHControl` and
`WithinCollisionControl` bounds, compose `CDH.eufCma_watersSignatureScheme` /
`CDH.eufCma_watersWordScheme` (`CslibFrontier/Crypto/Computational/WatersSig/Security.lean`) with
`PrimeOrderGroupFamily.cdh_of_wordControlWithin`
(`CslibFrontier/Crypto/Computational/DiffieHellman/WordControlConcrete.lean`, which also houses
`PrimeOrderGroupFamily.inv_le_succProbability_cdhWordGame_wordZeroCDHSolver`) and
`collisionResistantForOn_of_controlWithin`
(`CslibFrontier/Crypto/Computational/CollisionResistant/Concrete.lean`). Finite-control
adversary-class lifting for interactive oracle forgers awaits `#5285`.

## Main definitions

* `Cslib.Crypto.Waters.watersConcreteError`: concrete CDH-to-Waters EUF-CMA error surface.
* `Cslib.Crypto.Waters.watersSigLenBound`: bit-length upper bound on `watersSign` signatures.
* `Cslib.Crypto.Waters.watersZeroForger`: `0`-query uniform oracle-PPT identity-signature forger.

## Main results

* `Cslib.Crypto.Waters.succProbability_watersSignatureScheme_le_of_controlWithin`,
  `Cslib.Crypto.Waters.succProbability_watersWordScheme_le_of_controlWithin`: concrete
  `WithinWordCDHControl` / `WithinCollisionControl` transfers for uniform strict oracle-PPT
  forgers, deriving reduction `ControlProfile`s internally.
* `Cslib.Crypto.Waters.length_watersSign_le`: explicit bit-length bound for `watersSign`.
* `Cslib.Crypto.Waters.inv_order_sub_le_succProbability_watersZeroForger`,
  `Cslib.Crypto.Waters.not_watersSignatureScheme_succWithin_of_order_le`,
  `Cslib.Crypto.Waters.not_eufCma_watersSignatureScheme_of_bounded_order`: `0`-query lower bound
  and bounded-order refutations for `watersSignatureScheme`.
* `Cslib.Crypto.Waters.not_watersWordScheme_succWithin_of_collision`: `1`-query concrete
  collision refutation for `watersWordScheme`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign composition, locator not verified; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Probability.ControlTime Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Concrete `watersSignatureScheme` and `watersWordScheme` bounds -/

/-- Explicit concrete EUF-CMA error surface
`2 * (K * m) * (εCDH + (1 + n + Q) / 2 ^ n) + (3 + n + Q) / 2 ^ n` for `watersSignatureScheme`.
-/
@[expose] noncomputable def watersConcreteError (K m Q n : ℕ) (εCDH : ℝ≥0) : ℝ≥0 :=
  2 * ((K * m : ℕ) : ℝ≥0) * (εCDH + ((1 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) +
    ((3 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)

/-- **Concrete CDH-to-Waters EUF-CMA transfer:** any finite-control `WithinWordCDHControl` bound
`εCDH` induces, for every uniform strict oracle-PPT `Forger`, a polynomial query schedule `Q` and
a polynomially bounded `ControlProfile` `B` (derived internally for `watersCDHWordAdversary`)
bounding the forging probability of `adversary` against `watersSignatureScheme` by
`watersConcreteError` whenever `dyadicSize n * dyadicSize (2 * Q n) < P.G₀.order (description n)`
(falling back to `1` otherwise). -/
theorem succProbability_watersSignatureScheme_le_of_controlWithin
    (P : DecodablePairingGroupFamily) (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (PrimeOrderGroupFamily.WithinWordCDHControl P.G₀) εCDH)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ (Q : ℕ → ℕ) (B : ControlProfile),
      PolynomiallyBounded Q ∧ PolynomiallyBounded B.profile ∧
      ∀ n,
        let K := Probability.dyadicSize n
        let m := Probability.dyadicSize (2 * Q n)
        Game.succProbability (ProbComp.eval
          ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) ≤
          if K * m < P.G₀.order (description n) then
            watersConcreteError K m (Q n) n (εCDH n B)
          else 1 := by
  obtain ⟨cEnc, kEnc, hlen⟩ := P.G₀.exists_length_encode_le
  obtain ⟨kPT, Control, hfin, machine, cCoins, degCoins, _, hrunCoins⟩ :=
    hadversary.on.exists_savedCoins
  let Q (n : ℕ) : ℕ :=
    watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  have hQPoly : ComputableInPolyTime Q encUnary encUnary :=
    computableInPolyTime_watersQueryBudget P.G₀ hDesc cCoins degCoins cEnc kEnc
  have hQPb : PolynomiallyBounded Q := by
    obtain ⟨cQ, dQ, hQle⟩ := hQPoly.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨cQ, dQ, fun n => by simpa using hQle n⟩
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPTOn_watersCDHWordAdversary P hDesc machine cCoins degCoins cEnc kEnc)
  refine ⟨Q, B, hQPb, hB, fun n => ?_⟩
  dsimp only
  split_ifs with hOrd
  · have hraw := succProbability_eufCmaGame_waters_le P hSym description hDesc adversary
      machine cCoins degCoins cEnc kEnc n hlen hrunCoins hOrd
    have hcdh := hCDH n B
      (watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc) (hw n)
    rw [← NNReal.coe_le_coe]
    refine hraw.trans ?_
    push_cast [watersConcreteError]
    have hcdhR :
        (Game.succProbability (P.G₀.cdhWordGame (fun j => PMF.pure (description j))
          (watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc) n) : ℝ) ≤
          (εCDH n B : ℝ) := by
      exact_mod_cast hcdh
    rw [mul_assoc (2 : ℝ) (Probability.dyadicSize n : ℝ)]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hcdhR _) ?_) _
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact Game.succProbability_le_one _

/-- Explicit bit-length upper bound on signatures produced by `watersSign` at parameter `n`. -/
@[expose] def watersSigLenBound (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (cEnc kEnc n : ℕ) : ℕ :=
  3 * (cEnc * ((P.G₀.encDesc (description n)).length + 1) ^ kEnc) + 1

private theorem list_smul_encode_map (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (αs : List ℕ) :
    (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d (P.G₀.generator d))) =
      (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • P.G₀.generator d).map
        (P.G₀.encode d) := by
  rw [List.map_map]
  exact List.map_congr_left fun αi _ => P.G₀.smul_encode d αi (P.G₀.generator d)

/-- Every signature in the support of `watersSign` under a supported `watersKeyGen` key pair has
bit-length at most `watersSigLenBound P description cEnc kEnc n`. -/
theorem length_watersSign_le (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (watersKeyGen P description n)).support)
    (msg : List Bool) (sigWord : List Bool)
    (hsig : sigWord ∈ (ProbComp.eval (watersSign P description keys.2 msg)).support) :
    sigWord.length ≤ watersSigLenBound P description cEnc kEnc n := by
  supp_cases hkeys [watersKeyGen] with ⟨a, _, b, _, α', _, αs, _, rfl⟩
  dsimp only [watersKeyPairOfExps] at hsig
  rw [watersSign, watersSKDecoder.decode_enc] at hsig
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  rcases hsig with ⟨r, _, rfl⟩
  let d := description n
  obtain ⟨y₁, hy₁⟩ := P.elem₀OrZero_mem_range d (P.G₀.smul (d, a * b, P.G₀.encode d
    (P.G₀.generator d)))
  have hhash := watersHashWord_encode_eq P d
    ((α' : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • P.G₀.generator d) msg
  have hus := list_smul_encode_map P d αs
  have h1 : (P.G₀.add (d, P.elem₀OrZero d (P.G₀.smul (d, a * b, P.G₀.encode d (P.G₀.generator d))),
      P.G₀.smul (d, r, watersHashWord P d (P.G₀.smul (d, α', P.G₀.encode d (P.G₀.generator d)))
        (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d (P.G₀.generator d))) msg))).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := by
    rw [← hy₁, P.G₀.smul_encode, hus, hhash, P.G₀.smul_encode, P.G₀.add_encode]
    exact hlen d _
  have h2 : (P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := by
    rw [P.G₀.smul_encode]
    exact hlen d _
  dsimp only [watersSigLenBound]
  rw [encWatersSig_apply, length_encProd, encBits_apply, encBits_apply]
  dsimp only [d] at h1 h2 ⊢
  omega

/-- `watersSigLenBound` is polynomial-time computable in unary `n` when `description` is
polynomial-time computable. -/
theorem computableInPolyTime_watersSigLenBound (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cEnc kEnc : ℕ) :
    ComputableInPolyTime (watersSigLenBound P description cEnc kEnc) encUnary encUnary := by
  realize_ppt [watersSigLenBound]

/-- **Concrete `(CDH, CRHF)`-to-`watersWordScheme` transfer:** finite-control
`WithinWordCDHControl` and `WithinCollisionControl` bounds yield, for every uniform strict
oracle-PPT `Forger`, a polynomial query schedule `Q` and polynomially bounded `ControlProfile`s
`Bcdh` and `Bcoll` (derived internally for `watersCDHWordAdversary` on `HashAndSign.baseForger`
and `HashAndSign.collisionFinder`) bounding `watersWordScheme.eufCmaGame` at every `n`. -/
theorem succProbability_watersWordScheme_le_of_controlWithin
    (P : DecodablePairingGroupFamily) (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    {εCDH εColl : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (PrimeOrderGroupFamily.WithinWordCDHControl P.G₀) εCDH)
    (hCR : Game.SuccWithin (fun c k => ProbComp.eval (collisionGame H (fun _ _ => true) c k))
      (WithinCollisionControl encBits) εColl)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ (Q : ℕ → ℕ) (Bcdh Bcoll : ControlProfile),
      PolynomiallyBounded Q ∧ PolynomiallyBounded Bcdh.profile ∧
      PolynomiallyBounded Bcoll.profile ∧
      ∀ n,
        let K := Probability.dyadicSize n
        let m := Probability.dyadicSize (2 * Q n)
        Game.succProbability (ProbComp.eval
          ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame adversary n)) ≤
          (if K * m < P.G₀.order (description n) then
            watersConcreteError K m (Q n) n (εCDH n Bcdh)
          else 1) + εColl n Bcoll := by
  obtain ⟨cEnc, kEnc, hlen⟩ := P.G₀.exists_length_encode_le
  have hBasePPT := HashAndSign.isOraclePPT_baseForger H hH
    (computableInPolyTime_watersSigLenBound P hDesc cEnc kEnc) hadversary
  obtain ⟨Q, Bcdh, hQ, hBcdh, hsig⟩ :=
    succProbability_watersSignatureScheme_le_of_controlWithin P hSym description hDesc hCDH hBasePPT
  have hCollPPT := HashAndSign.isPPT_collisionFinder
    (watersSignatureScheme P hSym description hDesc) H hH hlenEq hadversary
  obtain ⟨Bcoll, hBcoll, hwColl⟩ := exists_withinControlProfile_of_isPPTOn hCollPPT
  refine ⟨Q, Bcdh, Bcoll, hQ, hBcdh, hBcoll, fun n => ?_⟩
  have hle := HashAndSign.succProbability_eufCmaGame_le
    (watersSignatureScheme P hSym description hDesc) H hH hlenEq adversary n
    fun keys hkeys msg _ sig hsig =>
      length_watersSign_le P description hlen n keys hkeys msg sig hsig
  exact hle.trans (add_le_add (hsig n) (hCR n Bcoll _ (hwColl n)))

/-! ### Explicit `0`-query and collision attacks and sharpness refutations -/

/-- Explicit `0`-query uniform oracle-PPT `Forger` outputting `(0ⁿ, (encode 0, encode 0))`. -/
@[expose] noncomputable def watersZeroForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) : Forger := fun n _ =>
  let gZero := P.G₀.encode (description n) 0
  pure (List.replicate n false, encWatersSig ⟨gZero, gZero⟩)

/-- `watersZeroForger` is uniformly strict oracle-PPT when `description` is polynomial-time
computable. -/
theorem isOraclePPT_watersZeroForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT (encProd encBits encBits) (watersZeroForger P description) := by
  have _ := P.G₀.computableInPolyTime_encode_zero
    (hDesc.comp (ComputableInPolyTime.fst encUnary encBits))
  realize_ppt [watersZeroForger]

/-- **`0`-query lower bound on `watersSignatureScheme`:** `watersZeroForger` wins
`watersSignatureScheme.eufCmaGame` whenever the sampled secret exponent `a` vanishes modulo
`P.G₀.order (description n)`, achieving probability at least
`(P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_watersZeroForger (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) (n : ℕ) :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n ≤
      Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame
          (watersZeroForger P description) n)) := by
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  let gZero := P.G₀.encode d 0
  let tail (a : ZMod p) : Game :=
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
          let pk := (watersKeyPairOfExps P n d a.val b α' (List.ofFn αs)).1
          PMF.pure (watersVerify P description pk (List.replicate n false)
            (encWatersSig ⟨gZero, gZero⟩))
  have hgame :
      ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame
          (watersZeroForger P description) n) =
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a => tail (a : ZMod p) := by
    simp only [SignatureScheme.eufCmaGame, watersSignatureScheme, watersKeyGen, watersZeroForger,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicate_iid, List.contains_nil, List.length_replicate, beq_self_eq_true,
      Bool.not_false, Bool.true_and, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    have haVal : ((a : ZMod p)).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (P.G₀.lt_order_of_mem_support_sampleExp ha)]
    simp only [tail, haVal, d, gZero]
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have htail0 : tail 0 = PMF.pure true := by
    refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun α' _ => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun αs _ => ?_).trans (PMF.bind_const _ _)
    have hpk : (watersKeyPairOfExps P n d (0 : ZMod p).val b α' (List.ofFn αs)).1 =
        encWatersPK ⟨n, P.G₀.encode d ((0 : ZMod p) • g), P.G₀.encode d ((b : ZMod p) • g),
          P.G₀.encode d ((α' : ZMod p) • g),
          ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d)⟩ := by
      dsimp only [watersKeyPairOfExps]
      rw [ZMod.val_zero, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode,
        list_smul_encode_map P d (List.ofFn αs)]
      simp only [Nat.cast_zero, g]
    rw [hpk]
    refine congrArg PMF.pure ((watersVerify_eq_true_iff P hSym description n
      ((0 : ZMod p) • g) ((b : ZMod p) • g) ((α' : ZMod p) • g)
      ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g)
      (List.replicate n false) (encWatersSig ⟨gZero, gZero⟩)).mpr ?_)
    obtain ⟨sg₀, hsg₀⟩ := P.G₀.smul_generator_surjective d
      (watersHashElem P d ((α' : ZMod p) • g)
        ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) (List.replicate n false))
    exact ⟨by simp, 0, 0, rfl, 0, b, sg₀, rfl, rfl, hsg₀.symm, 0, 0,
      by simp, by simp, by ring⟩
  have hunif : (p : ℝ≥0)⁻¹ ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod p)).bind fun a => tail a) := by
    refine Game.le_succProbability_iff_le_apply_true.mpr ?_
    rw [PMF.bind_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hpPos.ne'), ENNReal.coe_natCast]
    have h0 := le_tsum (f := fun a : ZMod p => PMF.uniformOfFintype (ZMod p) a * tail a true) 0
    refine le_trans ?_ h0
    simp [htail0, PMF.uniformOfFintype_apply, ZMod.card]
  have hadv := P.G₀.advantage_bind_sampleExp_le n d tail
  rw [← hgame, Game.advantage_comm] at hadv
  rw [tsub_le_iff_right]
  exact hunif.trans (Game.succProbability_le_add_of_advantage_le hadv)

/-- **Concrete `watersSignatureScheme` refutation:** whenever `P.G₀.order (description n) ≤ M`,
`watersZeroForger` refutes every `Game.SuccWithin` bound strictly below
`(M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n` at `(n, r)` for any resource predicate `Within` admitting it.
-/
theorem not_watersSignatureScheme_succWithin_of_order_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n M : ℕ} {r : Resource}
    (hle : P.G₀.order (description n) ≤ M)
    (hw : Within n r (watersZeroForger P description))
    (hε : ε n r < (M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adv m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (watersZeroForger P description) hw ?_
  have hord : (M : ℝ≥0)⁻¹ ≤ (P.G₀.order (description n) : ℝ≥0)⁻¹ :=
    inv_anti₀ (by exact_mod_cast (P.G₀.prime_order _).pos) (by exact_mod_cast hle)
  exact lt_of_lt_of_le hε ((tsub_le_tsub_right hord _).trans
    (inv_order_sub_le_succProbability_watersZeroForger P hSym description hDesc n))

/-- **Bounded-order impossibility for `EUFCMA`:** if a deterministic group setup has
eventually bounded order (`∀ᶠ n, P.G₀.order (description n) ≤ M`), then
`watersSignatureScheme` is not `EUFCMA` secure (proved via the `0`-query forger
`watersZeroForger`). -/
theorem not_eufCma_watersSignatureScheme_of_bounded_order (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (M : ℕ) (hM : ∀ᶠ n in Filter.atTop, P.G₀.order (description n) ≤ M) :
    ¬ (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  intro heuf
  have hMpos : 0 < M := by
    obtain ⟨n, hn⟩ := hM.exists
    exact lt_of_lt_of_le (P.G₀.prime_order _).pos hn
  have hneg := heuf.negligible _ (isOraclePPT_watersZeroForger P hDesc)
  have hsub : Negligible fun n => (M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n := by
    refine negligible_of_eventually_le hneg (hM.mono fun n hn => ?_)
    have hord : (M : ℝ≥0)⁻¹ ≤ (P.G₀.order (description n) : ℝ≥0)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (P.G₀.prime_order _).pos) (by exact_mod_cast hn)
    exact (tsub_le_tsub_right hord _).trans
      (inv_order_sub_le_succProbability_watersZeroForger P hSym description hDesc n)
  have hconst : Negligible fun _ : ℕ => (M : ℝ≥0)⁻¹ := by
    have hpow : Negligible fun n : ℕ => (1 : ℝ≥0) / 2 ^ n := by negligible
    refine negligible_of_le (hsub.add hpow) fun n => ?_
    exact le_tsub_add
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr hMpos.ne')) hconst

/-- **Concrete `watersWordScheme` collision break:** if two distinct messages `m₀ ≠ m₁` collide
under every hash key `s` (`∀ s, H s m₀ = H s m₁`), then
`WordSignatureScheme.fixedPairForger (watersSigLenBound P description cEnc kEnc) m₀ m₁` refutes
every concrete `Game.SuccWithin` bound strictly below `1` for any resource predicate `Within`
admitting it. -/
theorem not_watersWordScheme_succWithin_of_collision (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀) (hcoll : ∀ s, H s m₀ = H s m₁)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r
      (WordSignatureScheme.fixedPairForger (watersSigLenBound P description cEnc kEnc) m₀ m₁))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun a k => ProbComp.eval
        ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame a k))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r _ hw ?_
  unfold watersWordScheme
  rw [HashAndSign.succProbability_eufCmaGame_fixedCollisionForger
    (watersSignatureScheme P hSym description hDesc) H hH hlenEq
    (fun keys hkeys msg _ sig hsig =>
      length_watersSign_le P description hlen n keys hkeys msg sig hsig)
    hne fun s _ => hcoll s]
  exact hε

end Cslib.Crypto.Waters
