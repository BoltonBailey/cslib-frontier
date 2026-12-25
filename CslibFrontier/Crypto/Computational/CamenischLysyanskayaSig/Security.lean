/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Conditional EUF-CMA security of word-level Camenisch–Lysyanskaya Scheme A under `LRSWHard`

Formalizes the interactive asymmetric bilinear LRSW assumption (`LRSWHard`, novel to this library)
over any `DecodablePairingGroupFamily`, the adaptive chosen-message unforgeability game
(`clEufCmaGame`, `CLEufCmaSecure`) for word-level Camenisch-Lysyanskaya Scheme A signatures over
any `BiDecodablePairingGroupFamily`, a direct uniform strict-oracle-PPT reduction
(`clToLrswAdversary`) proving `LRSWHard.clEufCmaSecure` with quantitative loss
`(Q + 2) / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal`,
and a direct zero-query LRSW adversary constructed from a discrete-logarithm solver
(`dlogToLrswAdversary`) proving that `LRSWHard` implies `PrimeOrderGroupFamily.DiscreteLog` on
`P.G₁.toFamily` (`LRSWHard.discreteLog`) and negligibly small expected inverse group order
(`LRSWHard.negligible_expected_inv_order`).

## Scope and limitations

`LRSWHard` admits arbitrary canonical messages `m : ZMod q`, including `m = 0` (matching
`Cslib.Crypto.CamenischLysyanskayaSig` and `CamenischLysyanskayaSig.Scheme`), and samples secret
exponents `x, y` uniformly from all of `ZMod q`. Admitting `m = 0` strictly strengthens the
assumption relative to LRSW variants requiring `m ≠ 0`: since `sign ⟨x, y⟩ 0 g₀ = ⟨g₀, y • g₀,
x • g₀⟩`, on any symmetric pairing family (`G₁ = G₀`) or any family admitting an efficient map
`G₁ → G₀`, a zero-query adversary trivially forges `(0, ⟨g₀, φ(Y), φ(X)⟩)` with probability `1`.
Consequently `LRSWHard` fails on symmetric families (witnessed in tests on `primeDecodablePairing`)
and `LRSWHard.clEufCmaSecure` is vacuous there; plausibility of `LRSWHard` is restricted to
asymmetric Type-3 pairing families with no efficient map `G₁ → G₀`. Unconditional security or a
reduction from a source-verified standard LRSW assumption excluding `m = 0` stays open in `#5293`.

## Main definitions

* `Cslib.Crypto.CamenischLysyanskayaSig.WordForgery`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordForgery`: framed `(message, signature)` pair.
* `Cslib.Crypto.CamenischLysyanskayaSig.LRSWInput`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encLRSWInput`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswOracle`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswKeyedGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswFixedGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard`: interactive asymmetric bilinear LRSW assumption.
* `Cslib.Crypto.CamenischLysyanskayaSig.CLForger`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSigningOracle`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clEufCmaFixedGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clEufCmaGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.CLEufCmaSecure`: adaptive EUF-CMA experiment and security
  predicate for word-level Scheme A.
* `Cslib.Crypto.CamenischLysyanskayaSig.clToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.dlogToLrswAdversary`: uniform strict-oracle-PPT
  adversary constructions.

## Main results

* `Cslib.Crypto.CamenischLysyanskayaSig.isOraclePPT_clToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.succProbability_clEufCmaGame_le_lrsw`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard.clEufCmaSecure`: efficiency, concrete bound, and
  conditional EUF-CMA security under `LRSWHard`.
* `Cslib.Crypto.CamenischLysyanskayaSig.isOraclePPT_dlogToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.sq_succProbability_discreteLogGame_le_lrsw`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard.discreteLog`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard.negligible_expected_inv_order`: `LRSWHard`
  implies `DiscreteLog` on `P.G₁.toFamily` and negligible expected inverse group order.
-/

public section

namespace Cslib.Crypto.CamenischLysyanskayaSig

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Forgery record and asymmetric bilinear LRSW interactive assumption -/

/-- Forgery candidate `(message, signature)` returned by `LRSWAdversary` and `CLForger`. -/
structure WordForgery where
  /-- Forged message word. -/
  message : List Bool
  /-- Forged signature word. -/
  signature : List Bool
  deriving DecidableEq

/-- Encoding of `WordForgery` as the framed pair `(message, signature)`. -/
enc_structure encWordForgery : WordForgery where
  message : encBits, signature : encBits

/-- Input to an asymmetric bilinear LRSW adversary: unary security parameter `secParam` and
word-level Scheme A public key `publicKey`. -/
structure LRSWInput (P : PairingGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Word-level Scheme A public key `(d, x • g₁, y • g₁)`. -/
  publicKey : WordPublicKey P

/-- Encoding of `LRSWInput P` as `(secParam, publicKey)`. -/
enc_structure encLRSWInput (P : PairingGroupFamily) : LRSWInput P where
  secParam : encUnary, publicKey : (encWordPublicKey P)

/-- Adaptive function-oracle adversary for the asymmetric bilinear LRSW problem. -/
abbrev LRSWAdversary (P : PairingGroupFamily) : Type :=
  LRSWInput P → FunctionOracleComp Unit WordForgery

/-- Uniform strict-oracle-PPT predicate on `LRSWAdversary`. -/
@[expose] def LRSWAdversary.IsOraclePPT {P : PairingGroupFamily}
    (adversary : LRSWAdversary P) : Prop :=
  IsOraclePPTOn (encLRSWInput P) encWordForgery adversary

/-- Exact algebraic LRSW oracle: on canonical message word `msg` decoding to `m : ZMod q`, sample a
uniform unit `u : (ZMod q)ˣ`, return `encodeSig (sign sk m (u • g₀))`, and record `m`. Non-canonical
queries receive `[]` without updating the query log. -/
@[expose] noncomputable def lrswOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    match decodeMsg P.G₀ d req.2 with
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun (u : (ZMod (P.G₀.order d))ˣ) =>
        (encodeSig P d (sign sk m ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)), m :: queried)
    | none => PMF.pure ([], queried)

/-- Fixed-key LRSW experiment at descriptor `d` and secret exponents `(x, y)`. -/
@[expose] noncomputable def lrswKeyedGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (adversary : LRSWAdversary P.toPairingGroupFamily)
    (x y : ZMod (P.G₀.order d)) : Game := do
  let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
  let pk := encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey sk)
  let ⟨out, queried⟩ ←
    ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk) (adversary ⟨n, pk⟩) []
  match decodeMsg P.G₀ d out.message, decodeSig P d out.signature with
  | some m, some σ => return decide (m ∉ queried ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a)
  | _, _ => return false

/-- Fixed-descriptor LRSW experiment at `d`: sample uniform `x, y : ZMod q` and run
`lrswKeyedGame`. -/
@[expose] noncomputable def lrswFixedGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (adversary : LRSWAdversary P.toPairingGroupFamily) : Game := do
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let y ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  lrswKeyedGame P n d adversary x y

/-- Exact algebraic LRSW experiment: draw `d ← setup n` and run `lrswFixedGame`. -/
@[expose] noncomputable def lrswGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : LRSWAdversary P.toPairingGroupFamily)
    (n : ℕ) : Game :=
  (setup n).bind fun d => lrswFixedGame P n d adversary

/-- Asymmetric bilinear LRSW interactive hardness assumption over a `DecodablePairingGroupFamily`
and setup law `setup`: every uniform strict-oracle-PPT adversary has negligible winning probability
in `lrswGame`. This assumption is novel to this library.

Admits all canonical scalars `m : ZMod q` including `m = 0` (and uniform `x, y : ZMod q`),
strictly strengthening LRSW formulations that forbid `m = 0`: because `sign ⟨x, y⟩ 0 g₀ = ⟨g₀,
y • g₀, x • g₀⟩`, a zero-query adversary wins with probability `1` on any symmetric pairing family
(`G₁ = G₀`) or any family with an efficient map `G₁ → G₀`. `LRSWHard` implies `DiscreteLog` on
`P.G₁.toFamily` (`LRSWHard.discreteLog`), and is plausible only for asymmetric Type-3 pairing
families where no efficient homomorphism `G₁ → G₀` exists. -/
@[expose] def LRSWHard (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : LRSWAdversary P.toPairingGroupFamily, adversary.IsOraclePPT →
    Negligible fun n => Game.succProbability (lrswGame P setup adversary n)

/-! ### Word-level adaptive EUF-CMA experiment for Scheme A -/

/-- Adaptive chosen-message word forger for Camenisch–Lysyanskaya Scheme A. -/
abbrev CLForger (P : PairingGroupFamily) : Type :=
  ℕ → WordPublicKey P → FunctionOracleComp Unit WordForgery

/-- Uniform strict-oracle-PPT predicate on `CLForger`. -/
@[expose] def CLForger.IsOraclePPT {P : PairingGroupFamily} (forger : CLForger P) : Prop :=
  IsOraclePPTOn (encProd encUnary (encWordPublicKey P)) encWordForgery (fun p => forger p.1 p.2)

/-- Stateful word-level signing oracle for Scheme A: signs canonical messages via `clSignWord` and
logs the queried message word; answers non-canonical queries with `[]` without logging. -/
@[expose] noncomputable def clSigningOracle (P : PairingGroupFamily) (n : ℕ)
    (sk : WordSecretKey P) (req : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queried =>
    if isValidMsg P.G₀ sk.groupParameters req.2 then do
      let sig ← clSignWord P n sk req.2
      return (sig, req.2 :: queried)
    else
      return ([], queried)

/-- Fixed-descriptor adaptive EUF-CMA experiment at `d`: sample `⟨pk, sk⟩ ← clKeyGenWord`, run
`forger` with `clSigningOracle`, and accept valid forgeries on unqueried message words. -/
@[expose] noncomputable def clEufCmaFixedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) : Game := do
  let ⟨pk, sk⟩ ← ProbComp.eval (clKeyGenWord P.toPairingGroupFamily n d)
  let ⟨out, queried⟩ ← ProbComp.eval
    ((ProbOracleComp.runState (forger n pk) (clSigningOracle P.toPairingGroupFamily n sk)).run [])
  return !queried.contains out.message && clVerifyWord P pk out.message out.signature

/-- Adaptive EUF-CMA experiment for word-level Camenisch-Lysyanskaya Scheme A: sample
`d ← setupGen n` and run `clEufCmaFixedGame`. -/
@[expose] noncomputable def clEufCmaGame (P : BiDecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (n : ℕ) : Game :=
  (ProbComp.eval (setupGen n)).bind fun d => clEufCmaFixedGame P n d forger

/-- Adaptive existential unforgeability under chosen-message attack (EUF-CMA) for word-level
Camenisch-Lysyanskaya Scheme A signatures. -/
@[expose] def CLEufCmaSecure (P : BiDecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) : Prop :=
  ∀ forger : CLForger P.toPairingGroupFamily, forger.IsOraclePPT →
    Negligible fun n => Game.succProbability (clEufCmaGame P setupGen forger n)

/-! ### Direct uniform strict-oracle-PPT reduction from EUF-CMA to LRSW -/

/-- Direct `LRSWAdversary` running a word-level Scheme A EUF-CMA `forger` on `(inp.secParam,
inp.publicKey)` (used to establish `LRSWHard → CLEufCmaSecure`). -/
@[expose] def clToLrswAdversary (P : PairingGroupFamily) (forger : CLForger P) :
    LRSWAdversary P :=
  fun inp => forger inp.secParam inp.publicKey

/-- `clToLrswAdversary` preserves uniform strict-oracle-PPT efficiency. -/
theorem isOraclePPT_clToLrswAdversary (P : PairingGroupFamily) {forger : CLForger P}
    (hF : forger.IsOraclePPT) :
    (clToLrswAdversary P forger).IsOraclePPT :=
  hF.preprocess ((encLRSWInput_secParam_polyTime P ComputableInPolyTime.id').prod
    (encLRSWInput_publicKey_polyTime P ComputableInPolyTime.id'))

/-! ### Adaptive oracle simulation and fixed-descriptor EUF-CMA bound -/

/-- Exact-uniform version of `clSigningOracle` logging message words. -/
private noncomputable def clIdealFunctionOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (List Bool)) PMF (List Bool) :=
  fun queried =>
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    if isValidMsg P.G₀ d req.2 then
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun (u : (ZMod (P.G₀.order d))ˣ) =>
        (encodeSig P d (sign sk (ofBits req.2 : ZMod (P.G₀.order d))
          ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)), req.2 :: queried)
    else
      PMF.pure ([], queried)

/-- One step of `clSigningOracle` is within `1 / 2 ^ n` of `clIdealFunctionOracle`. -/
private theorem closeTo_clSigningOracle_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x y : ℕ) (req : Unit × List Bool) (queried : List (List Bool)) :
    CloseTo (ProbComp.eval (clSigningOracle P n ⟨d, x, y⟩ req queried))
      (clIdealFunctionOracle P d ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩ req queried)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold clSigningOracle clIdealFunctionOracle
  by_cases hv : isValidMsg P.G₀ d req.2 = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, eval_clSignWord_eq,
      PMF.bind_map]
    have h := (P.G₀.closeTo_sampleNonzeroExp_units n d).map
      (fun r => (encodeSig P d (sign ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩
        (ofBits req.2 : ZMod (P.G₀.order d)) (r • P.G₀.generator d)), req.2 :: queried))
    simp only [PMF.map_comp, Function.comp_def] at h
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using h
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Projecting the word query log of `clIdealFunctionOracle` via `filterMap (decodeMsg P.G₀ d)`
yields exact `lrswOracle` execution. -/
private theorem map_runWith_clIdeal_eq_lrsw (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) {β : Type} (comp : FunctionOracleComp Unit β)
    (queried : List (List Bool)) :
    (ProbOracleComp.runWith (clIdealFunctionOracle P d sk) comp queried).map
        (fun (a, s) => (a, s.filterMap (decodeMsg P.G₀ d))) =
      ProbOracleComp.runWith (lrswOracle P d sk) comp (queried.filterMap (decodeMsg P.G₀ d)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ProbOracleComp.runWith_map_state (clIdealFunctionOracle P d sk) (lrswOracle P d sk)
    (List.filterMap (decodeMsg P.G₀ d)) (fun req s => ?_) comp queried
  unfold clIdealFunctionOracle lrswOracle
  by_cases hv : isValidMsg P.G₀ d req.2 = true
  · have hdec : decodeMsg P.G₀ d req.2 = some (ofBits req.2 : ZMod (P.G₀.order d)) := by
      simp [decodeMsg, hv]
    simp only [hv, ↓reduceIte, hdec, PMF.map_comp, Function.comp_def, List.filterMap_cons]
  · have hdec : decodeMsg P.G₀ d req.2 = none := by simp [decodeMsg, hv]
    simp only [hv, Bool.false_eq_true, ↓reduceIte, hdec]
    simp [PMF.map]

/-- Acceptance predicate implication from word-level verification/log check to the algebraic
LRSW winning condition. -/
private theorem clWin_imp_lrswWin (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (out : WordForgery) (queried : List (List Bool))
    (h : (!queried.contains out.message &&
        clVerifyWord P (encodePK P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).publicKey sk)) out.message out.signature) = true) :
    ∃ m σ, decodeMsg P.G₀ d out.message = some m ∧
      decodeSig P.toDecodablePairingGroupFamily d out.signature = some σ ∧
      m ∉ queried.filterMap (decodeMsg P.G₀ d) ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨_, _, m, σ, hm, hσ, hv⟩ :=
    (clVerifyWord_iff_verify P d _ out.message out.signature).mp h.2
  obtain ⟨ha, hsign⟩ := ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
    (fun u hu => P.pair_right_generator_injective d (by simpa [toParams] using hu)) sk m σ).mp hv
  refine ⟨m, σ, hm, hσ, fun hmem => ?_, ha, hsign⟩
  rcases List.mem_filterMap.mp hmem with ⟨msg', hmem', hm'⟩
  rw [decodeMsg_injective P.G₀ d hm' hm] at hmem'
  exact absurd (List.contains_iff_mem.mpr hmem') (Bool.eq_false_iff.mp h.1)

/-- Intermediate game at fixed descriptor `d` and exact secret key `(x, y)` using
`clIdealFunctionOracle`. -/
private noncomputable def clIdealFixedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (x y : ZMod (P.G₀.order d)) : Game := do
  let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
  let pk := encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey sk)
  let ⟨out, queried⟩ ←
    ProbOracleComp.runWith (clIdealFunctionOracle P.toPairingGroupFamily d sk) (forger n pk) []
  return !queried.contains out.message && clVerifyWord P pk out.message out.signature

/-- Replacing `clSigningOracle` by `clIdealFunctionOracle` at fixed `d` costs at most
`Q / 2 ^ n`. -/
private theorem advantage_clReal_idealOracle_fixed (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ X Y : P.G₁.Carrier d,
      (forger n (encodePK P.toPairingGroupFamily d ⟨X, Y⟩)).IsQueryBounded Q) :
    Game.advantage (clEufCmaFixedGame P n d forger)
      (do
        let x ← ProbComp.eval (P.G₀.sampleNonzeroExp n d)
        let y ← ProbComp.eval (P.G₀.sampleNonzeroExp n d)
        clIdealFixedGame P n d forger (x : ZMod (P.G₀.order d)) (y : ZMod (P.G₀.order d))) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  simp only [clEufCmaFixedGame, clKeyGenWord, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm, PMF.bind_bind, PMF.pure_bind]
  peel_binds x y
  have hpk : (⟨d, P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)),
        P.G₁.smul (d, y, P.G₁.encode d (P.G₁.generator d))⟩ :
          WordPublicKey P.toPairingGroupFamily) =
      encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩) := by
    simp [encodePK, toParams, Params.publicKey, P.G₁.smul_encode]
  rw [hpk, ProbOracleComp.eval_runState]
  have hc := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (closeTo_clSigningOracle_ideal P.toPairingGroupFamily n d x y)
    (hQ ((x : ZMod (P.G₀.order d)) • P.G₁.generator d)
      ((y : ZMod (P.G₀.order d)) • P.G₁.generator d)) []
  have hadv := Game.coe_advantage_map_le_of_closeTo hc
    (fun res => !res.2.contains res.1.message && clVerifyWord P
      (encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩))
      res.1.message res.1.signature)
  have hcast : (Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (((Q : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]
  rw [hcast] at hadv
  have hadv' := ENNReal.coe_le_coe.mp hadv
  change Game.advantage ((ProbOracleComp.runWith _ _ _).bind fun _ => PMF.pure _)
      ((ProbOracleComp.runWith _ _ _).bind fun _ => PMF.pure _) ≤ _
  simpa only [← PMF.bind_pure_comp, Function.comp_def, clIdealFixedGame, encodePK, toParams,
    Params.publicKey, pmf_norm] using hadv'

/-- At fixed `d` and exact secret key `(x, y)`, every winning trace of `clIdealFixedGame` also wins
`lrswKeyedGame` run on `clToLrswAdversary`. -/
private theorem succProbability_clIdealFixedGame_le_lrsw_fixed (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (x y : ZMod (P.G₀.order d)) :
    Game.succProbability (clIdealFixedGame P n d forger x y) ≤
      Game.succProbability (lrswKeyedGame P.toDecodablePairingGroupFamily n d
        (clToLrswAdversary P.toPairingGroupFamily forger) x y) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  simp only [clIdealFixedGame, lrswKeyedGame, clToLrswAdversary, pmf_norm]
  set pk := encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey ⟨x, y⟩)
  have hproj := map_runWith_clIdeal_eq_lrsw P.toPairingGroupFamily d ⟨x, y⟩ (forger n pk) []
  rw [List.filterMap_nil] at hproj
  rw [← hproj, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum (α := ℝ≥0∞) fun ⟨out, queried⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  dsimp only [Function.comp_def]
  by_cases hwin : (!queried.contains out.message && clVerifyWord P pk out.message out.signature) =
      true
  · obtain ⟨m, σ, hm, hσ, hfresh, ha, hsign⟩ := clWin_imp_lrswWin P d ⟨x, y⟩ out queried hwin
    simp only [hwin, hm, hσ, decide_eq_true (And.intro hfresh (And.intro ha hsign)), le_rfl]
  · simp only [Bool.eq_false_iff.mpr hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- Concrete adaptive EUF-CMA security bound reducing to `lrswGame`: for any `Q`-query-bounded
forger at parameter `n`, the EUF-CMA success probability exceeds the LRSW success probability of
`clToLrswAdversary` by at most
`(Q + 2) / 2 ^ n + 2 * (∑' d, ProbComp.eval (setupGen n) d * (P.G₀.order d)⁻¹).toNNReal`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem succProbability_clEufCmaGame_le_lrsw (P : BiDecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) (n Q : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support, ∀ X Y : P.G₁.Carrier d,
      (forger n (encodePK P.toPairingGroupFamily d ⟨X, Y⟩)).IsQueryBounded Q) :
    Game.succProbability (clEufCmaGame P setupGen forger n) ≤
      Game.succProbability
        (lrswGame P.toDecodablePairingGroupFamily (fun m => ProbComp.eval (setupGen m))
          (clToLrswAdversary P.toPairingGroupFamily forger) n) +
        ((Q : ℝ≥0) + 2) / 2 ^ n +
        2 * (∑' d, ProbComp.eval (setupGen n) d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let midFixed (d : P.G₀.Desc) : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
        clIdealFixedGame P n d forger x y
  let midGame : Game := (ProbComp.eval (setupGen n)).bind midFixed
  have hadv : Game.advantage (clEufCmaGame P setupGen forger n) midGame ≤
      ((Q : ℝ≥0) + 2) / 2 ^ n +
        2 * (∑' d, ProbComp.eval (setupGen n) d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
    refine P.G₀.advantage_bind_le_add_mul_expected_inv_order (ProbComp.eval (setupGen n))
      (((Q : ℝ≥0) + 2) / 2 ^ n) 2 (fun d => clEufCmaFixedGame P n d forger) midFixed
      fun d hd => ?_
    have h1 := advantage_clReal_idealOracle_fixed P n d forger (hQ d hd)
    have h2 := P.G₀.advantage_bind_sampleNonzeroExp_le n d fun x =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun y =>
        clIdealFixedGame P n d forger x (y : ZMod (P.G₀.order d))
    have h3 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _ _
      fun x => P.G₀.advantage_bind_sampleNonzeroExp_le n d (clIdealFixedGame P n d forger x)
    game_trans using [h1, h2, h3]
  have hmono : Game.succProbability midGame ≤
      Game.succProbability
        (lrswGame P.toDecodablePairingGroupFamily (fun m => ProbComp.eval (setupGen m))
          (clToLrswAdversary P.toPairingGroupFamily forger) n) := by
    refine Game.succProbability_bind_mono_on_support _ fun d _ => ?_
    refine Game.succProbability_bind_mono_on_support _ fun x _ => ?_
    refine Game.succProbability_bind_mono_on_support _ fun y _ => ?_
    exact succProbability_clIdealFixedGame_le_lrsw_fixed P n d forger x y
  rw [add_assoc]
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans (add_le_add hmono le_rfl)

/-- Uniform polynomial query-count bound for an oracle-PPT `CLForger` under a polynomially
length-bounded setup generator. -/
private theorem exists_poly_query_bound_cl (P : PairingGroupFamily)
    {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    {forger : CLForger P} (hF : forger.IsOraclePPT) :
    ∃ cq kq : ℕ, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ X Y : P.G₁.Carrier d,
        (forger n (encodePK P d ⟨X, Y⟩)).IsQueryBounded (cq * (n + 1) ^ kq) := by
  obtain ⟨cd, kd, hdl⟩ := hdesc
  obtain ⟨cg, kg, hgl⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cf, kf, hfl⟩ := hF.query_bounds
  have hpoly : PolynomiallyBounded (fun n =>
      cf * (2 * n + 4 * (cd * (n + 1) ^ kd) +
        16 * (cg * (cd * (n + 1) ^ kd + 1) ^ kg) + 12) ^ kf) := by
    fun_prop
  obtain ⟨cq, kq, hck⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨cq, kq, fun n d hd X Y => ?_⟩
  have hdl' : (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd := hdl n d hd
  have hdl1 : (P.G₀.encDesc d).length + 1 ≤ cd * (n + 1) ^ kd + 1 := Nat.succ_le_succ hdl'
  have hx : (P.G₁.encode d X).length ≤ cg * (cd * (n + 1) ^ kd + 1) ^ kg :=
    (hgl d X).trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hdl1 kg))
  have hy : (P.G₁.encode d Y).length ≤ cg * (cd * (n + 1) ^ kd + 1) ^ kg :=
    (hgl d Y).trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hdl1 kg))
  have hin : (encProd encUnary (encWordPublicKey P) (n, encodePK P d ⟨X, Y⟩)).length + 1 ≤
      2 * n + 4 * (cd * (n + 1) ^ kd) + 16 * (cg * (cd * (n + 1) ^ kd + 1) ^ kg) + 12 := by
    enc_len [encWordPublicKey_apply, encodePK]
  exact (hfl (n, encodePK P d ⟨X, Y⟩)).1.mono
    ((Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hin kf)).trans (hck n))

/-! ### Relation to standard DiscreteLog (`LRSWHard.discreteLog`) -/

/-- Direct zero-query LRSW adversary constructed from a discrete-logarithm solver in
`P.G₁.toFamily` (used to establish `LRSWHard → DiscreteLog`): runs the discrete-log solver
independently on `X` and `Y` and outputs a forged signature tuple on message `0`. -/
@[expose] noncomputable def dlogToLrswAdversary (P : PairingGroupFamily)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) : LRSWAdversary P :=
  fun inp => ProbOracleComp.sample do
    let d := inp.publicKey.groupParameters
    let xBits ← dlogAdv inp.secParam (d, inp.publicKey.pubX)
    let yBits ← dlogAdv inp.secParam (d, inp.publicKey.pubY)
    let g₀ := P.G₀.encode d (P.G₀.generator d)
    let bW := P.G₀.smul (d, ofBits yBits, g₀)
    let cW := P.G₀.smul (d, ofBits xBits, g₀)
    return ⟨encNat 0, encWordSig ⟨g₀, bW, cW⟩⟩

/-- `dlogToLrswAdversary` preserves uniform strict-PPT efficiency. -/
theorem isOraclePPT_dlogToLrswAdversary (P : PairingGroupFamily)
    {dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun input => dlogAdv input.1 input.2)) :
    (dlogToLrswAdversary P dlogAdv).IsOraclePPT := by
  realize_ppt [LRSWAdversary.IsOraclePPT, dlogToLrswAdversary]

/-- Per-pair winning bound for `dlogToLrswAdversary` at fixed `(d, x, y)`. -/
private theorem dlog_pair_le_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) (x y : ZMod (P.G₀.order d)) :
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (x • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = x))) true *
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (y • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = y))) true ≤
    (lrswKeyedGame P n d (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv) x y) true := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  simp only [lrswKeyedGame, dlogToLrswAdversary, encodePK, toParams, Params.publicKey,
    ProbOracleComp.runWith_sample, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_apply]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum (α := ℝ≥0∞) fun gx => ?_
  rw [mul_assoc, ← ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (tsum_le_tsum (α := ℝ≥0∞) fun gy => ?_) zero_le
  by_cases hgx : (ofBits gx : ZMod (P.G₀.order d)) = x
  · by_cases hgy : (ofBits gy : ZMod (P.G₀.order d)) = y
    · have hsig :
          encWordSig ⟨P.G₀.encode d (P.G₀.generator d),
            P.G₀.smul (d, ofBits gy, P.G₀.encode d (P.G₀.generator d)),
            P.G₀.smul (d, ofBits gx, P.G₀.encode d (P.G₀.generator d))⟩ =
          encodeSig P.toPairingGroupFamily d (sign ⟨x, y⟩ 0 (P.G₀.generator d)) := by
        simp [encodeSig, sign, P.G₀.smul_encode, hgx, hgy]
      have hm0 : decodeMsg P.G₀ d [] = some (0 : ZMod (P.G₀.order d)) := by
        simpa using decodeMsg_encNat P.G₀ d hq
      simp [hgx, hgy, hsig, hm0, decodeSig_encodeSig, sign, P.G₀.generator_ne_zero d]
    · simp [hgy]
  · simp [hgx]

/-- Per-descriptor quadratic bound for `dlogToLrswAdversary`. -/
private theorem sq_dlog_fixed_le_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) :
    let p := ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
        PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true
    p * p ≤ (lrswFixedGame P n d (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv)) true := by
  let q (α : ZMod (P.G₀.order d)) : ℝ≥0∞ :=
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true
  have hprod :
      (∑' x : ZMod (P.G₀.order d), PMF.uniformOfFintype (ZMod (P.G₀.order d)) x * q x) *
      (∑' y : ZMod (P.G₀.order d), PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * q y) =
      ∑' x, PMF.uniformOfFintype (ZMod (P.G₀.order d)) x *
        (∑' y, PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * (q x * q y)) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => by ring
  change (∑' x, PMF.uniformOfFintype (ZMod (P.G₀.order d)) x * q x) *
      (∑' y, PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * q y) ≤ _
  rw [hprod]
  simp only [lrswFixedGame, pmf_norm, PMF.bind_apply]
  exact tsum_le_tsum (α := ℝ≥0∞) fun x => mul_le_mul_of_nonneg_left
    (tsum_le_tsum (α := ℝ≥0∞) fun y => mul_le_mul_of_nonneg_left
      (dlog_pair_le_lrsw_fixed P n d dlogAdv x y) zero_le) zero_le

/-- Concrete quadratic reduction bound from `DiscreteLog` in `P.G₁.toFamily` to `LRSWHard`. -/
theorem sq_succProbability_discreteLogGame_le_lrsw (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (P.G₁.toFamily.discreteLogGame setup dlogAdv n)) ^ 2 ≤
      Game.succProbability
        (lrswGame P setup (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv) n) := by
  let dlogFixed (d : P.G₀.Desc) : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
        PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))
  have hbind := Game.sq_sub_mul_le_bind (setup n) dlogFixed
    (fun d => lrswFixedGame P n d (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv))
    (κ := 0) fun d _ => by
      have hsq := sq_dlog_fixed_le_lrsw_fixed P n d dlogAdv
      dsimp only at hsq
      ennreal_to_real at hsq
      simpa only [sq, Game.succProbability, zero_mul, sub_zero,
        ENNReal.coe_toNNReal_eq_toReal] using hsq
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  simpa only [zero_mul, sub_zero, PrimeOrderGroupFamily.discreteLogGame, lrswGame,
    pmf_norm, dlogFixed] using hbind

/-- Step relating `LRSWHard` to the standard discrete-logarithm assumption: for every
`DecodablePairingGroupFamily` `P` and setup law `setup`, `LRSWHard P setup` implies
`P.G₁.toFamily.DiscreteLog setup`. -/
theorem LRSWHard.discreteLog (P : DecodablePairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    (hLRSW : LRSWHard P setup) :
    P.G₁.toFamily.DiscreteLog setup := by
  intro dlogAdv hA
  have _ := hLRSW (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv)
    (isOraclePPT_dlogToLrswAdversary P.toPairingGroupFamily hA)
  negligible using fun n =>
    (le_of_eq (by rw [NNReal.sqrt, OrderIso.eq_symm_apply]; rfl)).trans
      (NNReal.sqrt_le_sqrt.mpr (sq_succProbability_discreteLogGame_le_lrsw P setup dlogAdv n))

/-- Expected inverse group order is negligible under `LRSWHard`: derived from
`LRSWHard.discreteLog` via the constant-`[]` zero-guessing PPT adversary. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem LRSWHard.negligible_expected_inv_order {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hLRSW : LRSWHard P setup) :
    Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let zeroAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool) := fun _ _ => pure []
  have hPPT : IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun input => zeroAdv input.1 input.2) :=
    (ComputableInPolyTime.const (encIn := encProd encUnary (encProd P.G₀.encDesc encBits))
      (encOut := encBits) ([] : List Bool)).isPPTOn
  refine (LRSWHard.discreteLog P hLRSW zeroAdv hPPT).congr fun n => ?_
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
    ENNReal.coe_toNNReal (P.G₀.expected_inv_order_ne_top (setup n))]
  simp only [PrimeOrderGroupFamily.discreteLogGame, zeroAdv, pmf_norm, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_apply]
  refine tsum_congr fun d => congrArg (setup n d * ·) ?_
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [tsum_eq_single (0 : ZMod (P.G₀.order d))]
  · simp [PMF.uniformOfFintype_apply, ZMod.card, ofBits]
  · intro α hα
    simp [ofBits, hα.symm]

/-- Step toward Scheme A EUF-CMA security under the novel assumption `LRSWHard` (open in `#5293`
for a source-verified standard LRSW assumption excluding `m = 0`): for any
`BiDecodablePairingGroupFamily` `P` and polynomially length-bounded setup generator `setupGen`,
`LRSWHard` implies `CLEufCmaSecure P setupGen`. Vacuous when `P` is symmetric or admits an efficient
map `G₁ → G₀`, since `LRSWHard` fails there; intended for asymmetric Type-3 pairing families. -/
theorem LRSWHard.clEufCmaSecure (P : BiDecodablePairingGroupFamily)
    {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    (hLRSW : LRSWHard P.toDecodablePairingGroupFamily fun n => ProbComp.eval (setupGen n)) :
    CLEufCmaSecure P setupGen := by
  intro forger hF
  obtain ⟨cq, kq, hQ⟩ := exists_poly_query_bound_cl P.toPairingGroupFamily hdesc hF
  have _ := hLRSW (clToLrswAdversary P.toPairingGroupFamily forger)
    (isOraclePPT_clToLrswAdversary P.toPairingGroupFamily hF)
  have _ := hLRSW.negligible_expected_inv_order
  negligible using fun n =>
    succProbability_clEufCmaGame_le_lrsw P setupGen forger n (cq * (n + 1) ^ kq) (hQ n)

end Cslib.Crypto.CamenischLysyanskayaSig
