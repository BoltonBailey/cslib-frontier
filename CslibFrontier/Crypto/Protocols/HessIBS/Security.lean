/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS.Games
public import CslibFrontier.Crypto.Protocols.HessIBS.ForkPass
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.FiniteDomain
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive EUF-ID-CMA security of identity-bound asymmetric word-level Hess IBS under co-CDH

This module proves asymptotic adaptive chosen-identity chosen-message unforgeability
(`HessIBSEufIdCma`, `PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma`) for the identity-bound
asymmetric word-level Hess identity-based signature variant
(`CslibFrontier.Crypto.Protocols.HessIBS.Scheme`) in the random-oracle model under the existing
co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH` ([BonehShoup2023], Attack
Game 15.1 and Definition 15.3, p. 628), introducing **zero new hardness assumptions**.

This module formalizes an **unregistered identity-bound asymmetric variant / intermediate step**
structured after Florian Hess (*Efficient Identity Based Signature Schemes Based on Pairings*,
SAC 2002 / LNCS 2595, 2003) and Bellare–Namprempre–Neven (*Security Proofs for Identity-Based
Identification and Signature Schemes*, J. Cryptology 2009), **not** a registered deviations-free
formalization of Hess (SAC 2002) Scheme 1 (full deviations-free Hess Scheme 1 and primary-source
bibliography / `CslibFrontierResults/` registration remain open under `#5293` and `#640`,
alongside `Pairing.BLSSecurity`).

## Deviations from Hess (SAC 2002) Scheme 1

1. **Identity-bound Fiat–Shamir hash `H₂(id, msg, r)`:** `encodeHashPoint` binds `(id, msg, r)`
   rather than Hess's `h(m, r)`. This eliminates target-identity guessing (`q_H1` loss) and ensures
   equal-index forks automatically share `(id*, msg*, r*)` for a direct reduction to native BLS
   EUF-CMA (`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`).
2. **Asymmetric Type-3 pairing with fixed `p₁ = g₀` under `CoCDH`:** formulated over a
   `DecodablePairingGroupFamily` `(G₀, G₁, GT)` with `p₁ = P.G₀.generator d` and
   `g₂ = P.G₁.generator d` (`toParams`) under `PrimeOrderGroupFamily.CoCDH`, rather than Hess's
   symmetric `G₁ = G₂` pairing with arbitrary `P₁ ∈ G₁*` under CDH.
3. **Deterministic polynomial-time group description family:** `CoCDH.hessIBSEufIdCma` fixes a
   deterministic polynomial-time sequence `description : ℕ → P.G₀.Desc`
   (`PMF.pure (description n)`), inherited from `CoCDH.eufCma_blsNativeROMScheme` (and used by
   `hessToBlsForger` to compute `description n` from `(n, mpkWord)`), rather than a randomized
   group-generation algorithm.
4. **Approximate-uniform `sampleExp` key and nonce sampling:** master setup
   (`hessSetupWord = P.G₁.toFamily.schnorrSigKeyGen`) and signing nonces (`P.G₀.sampleExp n d`)
   use `sampleExp` (within `1 / 2 ^ n` statistical distance of uniform on `ZMod q`) rather than
   exact uniform draws on `ZMod q`.

## Proof architecture

1. **Adaptive EUF-ID-CMA game (`Games.lean`):** defines `HessOracleOp`, `HessIBSForger`,
   `hessIBSEufIdCmaGame`, `HessIBSEufIdCma`, the ideal-nonce/key oracle (`hessIdealOracle`), and
   the zero-knowledge signing simulator (`hessSimOracle`), proving Game 0 → Game 1 step closeness
   (`closeTo_hessGameOracle_ideal_step`) and Game 1 → Game 2 ZK signing simulation
   (`closeTo_runWith_hessIdeal_sim`) at cost `B ^ 2 / q`.
2. **Forking reduction & two-oracle model (`ForkPass.lean`):** defines the uniform strict
   oracle-PPT two-pass BLS word forger `hessToBlsForger` (`isOraclePPT_hessToBlsForger`),
   presampling equivalence (`runWith_evalH2Tape_eq_presample`), simulated-pass equivalence
   (`run_hessH1H2From_eq_simPresampled`), and query-log / tag bounds
   (`hessH2ForkProg_runWithAnswers_spec`, `hessH2ForkProg_tag_bounds`).
3. **Two-pass reduction & asymptotic security (this module):** proves deterministic fork extraction
   (`evalPure_hessTwoPassH1Prog_of_fork`), connects `hessToBlsForger` under `blsLoggedWordHandler`
   to `hessIdealBlsGame` (`wordEufCmaGame_hessToBlsForger_eq_ideal_banks`), applies
   `Probability.Forking.le_add_sqrt_fork` (`succProbability_hessSimGame_le_idealBlsGame`), assembles
   the concrete bound `succProbability_hessIBSEufIdCmaGame_le_bls`, and composes with
   `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` for `CoCDH.hessIBSEufIdCma`.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessOracleOp`, `Cslib.Crypto.Protocols.HessIBS.encHessOracleOp`:
  four-channel adaptive IBS oracle interface (re-exported from `Games`).
* `Cslib.Crypto.Protocols.HessIBS.HessIBSForger`, `Cslib.Crypto.Protocols.HessIBS.encHessInput`,
  `Cslib.Crypto.Protocols.HessIBS.HessIBSForger.IsOraclePPT`: adaptive word-level IBS forger
  interface and uniform strict oracle-PPT predicate (re-exported from `Games`).
* `Cslib.Crypto.Protocols.HessIBS.HessGameState`, `Cslib.Crypto.Protocols.HessIBS.hessGameOracle`,
  `Cslib.Crypto.Protocols.HessIBS.hessGameFinish`,
  `Cslib.Crypto.Protocols.HessIBS.hessIBSEufIdCmaGame`,
  `Cslib.Crypto.Protocols.HessIBS.HessIBSEufIdCma`: adaptive EUF-ID-CMA game and asymptotic
  unforgeability predicate (re-exported from `Games`).
* `Cslib.Crypto.Protocols.HessIBS.hessToBlsForger`: explicit uniform strict oracle-PPT two-pass
  forking reduction to native BLS EUF-CMA (re-exported from `ForkPass`).

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isOraclePPT_hessToBlsForger`: uniform strict oracle-PPT
  certificate for `hessToBlsForger` (re-exported from `ForkPass`).
* `Cslib.Crypto.Protocols.HessIBS.succProbability_hessIBSEufIdCmaGame_le_bls`: concrete forking
  advantage bound relating `hessIBSEufIdCmaGame` to `wordEufCmaGame` of `hessToBlsForger`.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma`: asymptotic adaptive EUF-ID-CMA
  security of this identity-bound asymmetric word-level Hess IBS variant under
  `PrimeOrderGroupFamily.CoCDH` (tracked under `#5293` and `#640`).

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), LNCS 2595, 2003. No `references.bib` or `register_result` entry is
  added here (left open for primary-source Hess / BNN bibliography and registry verification
  under `#5293` and `#640`).
* M. Bellare, C. Namprempre, G. Neven, *Security Proofs for Identity-Based Identification and
  Signature Schemes*, Journal of Cryptology, 2009.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 15.1 & Definition 15.3 (p. 628), and Section 15.5.1,
  Theorem 15.1 (pp. 627–629).
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Two-pass BLS reduction, bank closeness, and concrete security bound -/

section Reduction

/-- Convert a bound lazy `ROMSignature.oracle G` run into an eager uniform function on `dom`. -/
private theorem bind_runWith_h1_eq_uniform {G ι α : Type} [Fintype G] [Nonempty G] [Zero G]
    (μ : PMF ι) (dom : Finset (List Bool)) (prog : ι → OracleComp (fun _ : List Bool => G) α)
    (hdom : ∀ x ∈ μ.support, (prog x).QueriesSatisfy (· ∈ dom)) :
    μ.bind (fun x => (OracleComp.runWith (ROMSignature.oracle G) (prog x) []).map Prod.fst) =
      (PMF.uniformOfFintype (dom → G)).bind fun fDom =>
        μ.map fun x => OracleComp.evalPure (fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0)
          (prog x) :=
  @RandomOracle.bind_map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ _
    instBEqOfDecidableEq inferInstance _ _ μ dom 0 prog hdom

/-- Deterministic saved-coin replay program of `machine` on `(n, P.G₁.encode d (s • g₁))`. -/
private def hessSavedProg (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e n : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) :=
  let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
  machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    (coins.take (c * (inp.length + 1) ^ e)) inp

/-- Verify `(msg, sigW)` under native BLS and check freshness against `ext`. -/
private noncomputable def hessBlsVerifyFresh (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (msg sigW : List Bool) (ext : List (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool :=
  (fun ver => ver && !ext.contains msg) <$>
    (P.blsNativeROMScheme 0 d).verify (P.G₁.encode d (s • P.G₁.generator d)) msg sigW

/-- Two-pass + BLS-verify `H₁`-only program matching `hessToBlsForger` on ideal banks. -/
private noncomputable def hessTwoPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool := do
  let (r₁, ext₁) ← hessPassH1Prog P d s simA simV h2₁ prog
  if h : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 then
    let (r₂, ext₂) ← hessPassH1Prog P d s simA simV
      (Probability.Forking.splice ⟨r₁.tag - 1, h.2⟩ h2₁ h2₂) prog
    hessBlsVerifyFresh P d s r₁.idStar
      (hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord r₂.uWord r₂.vWord)
      (ext₂ ++ ext₁)
  else
    hessBlsVerifyFresh P d s [] [] ext₁

private theorem tag_eq_of_validIndex {B len t : ℕ} {j : Fin (B + 1)}
    (hidx : OracleComp.validIndex (B + 1) len (if t = 0 then none else some (t - 1)) = some j) :
    t = j.val + 1 := by
  have hp := (OracleComp.validIndex_eq_some hidx).1
  by_cases h0 : t = 0
  · simp [h0] at hp
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hp
    omega

/-- **Deterministic fork extraction**: whenever `Probability.Forking.onTapes` succeeds on
`OracleComp.forkingAlgorithm 0 (B + 1) (hessH2ForkProg ...)`, `hessTwoPassH1Prog` evaluates to
`true` under `OracleComp.evalPure f`. -/
private theorem evalPure_hessTwoPassH1Prog_of_fork (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hfork : (Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm 0 (B + 1)
        (fun _ : Unit => hessH2ForkProg P d s simA simV f prog)) () h2₁ h2₂).isSome = true) :
    OracleComp.evalPure f (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) = true := by
  obtain ⟨⟨j₀, out₁, out₂⟩, hsome⟩ := Option.isSome_iff_exists.mp hfork
  dsimp only [Probability.Forking.onTapes, OracleComp.forkingAlgorithm] at hsome
  cases hidx₁ : OracleComp.validIndex (B + 1) _ _ with
  | none =>
      rw [hidx₁] at hsome
      cases hsome
  | some j =>
      rw [hidx₁] at hsome
      dsimp only at hsome
      split_ifs at hsome with h3
      rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, h12⟩
      rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
      set h2S := Probability.Forking.splice j h2₁ h2₂ with hh2S
      let o (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :=
        OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog) (List.ofFn h2)
      have htake : (o h2₁).2.take (j.val + 1) = (o h2S).2.take (j.val + 1) :=
        OracleComp.take_runWithAnswers 0 _ (by
          rw [Probability.Forking.ofFn_splice,
            List.take_append_of_le_length (by simp [j.isLt.le]), List.take_take, min_self])
      have htag (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) {len : ℕ}
          (hidx : OracleComp.validIndex (B + 1) len (OracleComp.forkNamedPosition (o h2)) =
            some j) : (o h2).1.2.1.tag = j.val + 1 := by
        simp only [o, OracleComp.forkNamedPosition, hessH2ForkProg,
          OracleComp.runWithAnswers_map] at hidx ⊢
        exact tag_eq_of_validIndex hidx
      have htag₁ := htag h2₁ hidx₁
      have htag₂ := htag h2S h3.1
      obtain ⟨sig₁, msg₁, hdec₁, hver₁, hne₁, hq₁⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2₁ rfl).2 j htag₁
      obtain ⟨sig₂, msg₂, hdec₂, hver₂, hne₂, hq₂⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2S rfl).2 j htag₂
      have hqEq : (o h2₁).2[j.val]? = (o h2S).2[j.val]? := by
        simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] using
          congrArg (·[j.val]?) htake
      obtain ⟨hidEq, _, hrec⟩ := encodeHashPoint_eq_iff.mp
        (Option.some.inj (hq₁.symm.trans (hqEq.trans hq₂)))
      have hextr := hessExtractKeyWord_of_fork P d s _ hver₁ hver₂
        (by
          rw [hdec₁, hdec₂]
          rw [← hidEq] at hrec
          exact hrec)
        (by simpa [h2S, Probability.Forking.splice] using h3.2)
      rw [hdec₁, hdec₂] at hextr
      have he (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
          OracleComp.evalPure f (hessPassH1Prog P d s simA simV h2 prog) = (o h2).1.2 := by
        dsimp only [o]
        rw [hessPassH1Prog, evalPure_evalH2Tape, hessH2ForkProg, OracleComp.runWithAnswers_map]
      have hfresh : (!((o h2S).1.2.2 ++ (o h2₁).1.2.2).contains (o h2₁).1.2.1.idStar) = true := by
        dsimp only [o]
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
          List.mem_append, not_or]
        exact ⟨hidEq ▸ hne₂, hne₁⟩
      simp only [hessTwoPassH1Prog, OracleComp.evalPure_bind, he, htag₁, Nat.succ_pos,
        Nat.add_sub_cancel, j.isLt, and_self, ↓reduceDIte, Fin.eta, ← hh2S, hessBlsVerifyFresh,
        DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.evalPure_map,
        OracleComp.evalPure_query, hfresh]
      dsimp only [o]
      simp only [hextr, P.pairEncoded_encode, map_smul, LinearMap.smul_apply, decide_true,
        Bool.and_true]
      exact P.toDecodableG₀.isElem_encode d _

private theorem runCoins_probQuery_eq_liftRight {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (coins input : List Bool) :
    machine.runCoins (fun op w => ProbOracleComp.query
        (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w)) coins input =
      OracleComp.liftRight (machine.runCoins (fun op w => OracleComp.query
        (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w)) coins input) := by
  rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret,
    Turing.MultiTapePTM.interpret_runCoins]
  rfl

private theorem runWith_blsLogged_hessForkLoop_bind (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded rem) (st : HessForkState)
    (pairs : List (List Bool × List Bool)) (h1 : List (List Bool × P.G₀.Carrier d))
    (base : List (List Bool)) (hcnt : st.h2Count + rem ≤ B)
    (hlog : pairs.map Prod.fst = st.extracted ++ base) :
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn fun i => (simA i).val, List.ofFn fun i => (simV i).val,
        List.ofFn fun i => (h2 i).val⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
      (((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (hessForkStep P.toPairingGroupFamily caller))
        (OracleComp.liftRight prog)).run st) >>=
        fun p => hessForkFinish P caller p.1 p.2) (pairs, h1)).map
      (fun p => (p.1, p.2.2, p.2.1.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (evalH2Tape (hessH1H2From P d s simA simV prog st) ((List.ofFn h2).drop st.h2Count)) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ base)) := by
  intro caller
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hval (v : ZMod (P.G₀.order d)) : (v.val % P.G₀.order d).bits = P.G₀.encScalar d v := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt v)]
    rfl
  simp only [OracleComp.interpret_sumHandler_liftRight]
  induction hb generalizing st pairs h1 with
  | pure out _ =>
      simp only [OracleComp.run_interpret_pure, pure_bind, hessH1H2From_pure, hessForkFinish,
        hessH1H2Finish]
      rw [evalH2Tape_query_inl_bind]
      simp only [runWith_norm, PairingGroupFamily.blsLoggedWordHandler, pmf_norm, Function.comp_def]
      peel_binds qh
      dsimp only [Function.comp_def, Prod.map, id, caller]
      rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d qh.1), hlog]
      dsimp only [hessForkFinishPost]
      cases hfind : st.h2Table.find? _ with
      | some e => simp only [evalH2Tape_pure, runWith_norm, pmf_norm]
      | none =>
          have hlt : st.h2Count < B + 1 := by omega
          rw [map_eq_bind_pure_comp, bind_assoc, evalH2Tape_query_inr_bind,
            List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
          simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, hval,
            List.headD_cons, Function.comp_def, pure_bind, evalH2Tape_pure, runWith_norm, pmf_norm]
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, bind_assoc,
        hessH1H2From_query_bind, ProbOracleComp.runWith_bind]
      cases op with
      | hashId | extract | sign =>
          simp only [hessForkStep, hessForkSignPost, hessH1H2Step, map_eq_bind_pure_comp,
            bind_assoc, Function.comp_def, pure_bind]
          rw [evalH2Tape_query_inl_bind]
          simp only [runWith_norm, PairingGroupFamily.blsLoggedWordHandler, pmf_norm, caller]
          peel_binds qh
          rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d _)]
          simpa only [ProbOracleComp.runWith_bind, PMF.map_bind, caller] using
            ih _ _ _ qh.2 (by dsimp only; omega) (by simp [hlog])
      | hashMsg =>
          simp only [hessForkStep, hessForkHashMsgStep, hessH1H2Step, ProbOracleComp.runWith_pure,
            PMF.pure_bind]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              simpa only [ProbOracleComp.runWith_bind, pure_bind] using
                ih e.chal { st with used := st.used + 1 } pairs h1 (by dsimp only; omega) hlog
          | none =>
              have hlt : st.h2Count < B + 1 := by omega
              simp only [caller, List.getElem?_ofFn, hlt, ↓reduceDIte, hval,
                map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
              rw [evalH2Tape_query_inr_bind, List.drop_eq_getElem_cons (by simp [hlt]),
                List.getElem_ofFn]
              simp only [List.headD_cons, List.tail_cons]
              simpa only [ProbOracleComp.runWith_bind, caller] using
                ih (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩))
                  ⟨⟨w, P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
                    st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩
                  pairs h1 (by dsimp only; omega) hlog

private theorem runWith_blsLogged_hessForkPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (pairs : List (List Bool × List Bool)) (h1 : List (List Bool × P.G₀.Carrier d))
    (hb : (hessSavedProg P.toPairingGroupFamily d machine c e n s coins).IsQueryBounded B) :
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn fun i => (simA i).val, List.ofFn fun i => (simV i).val,
        List.ofFn fun i => (h2 i).val⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
      (hessForkPass P machine c e caller) (pairs, h1)).map
      (fun p => (p.1, p.2.2, p.2.1.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Prog P d s simA simV h2
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins)) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ pairs.map Prod.fst)) := by
  intro caller
  simp only [hessForkPass, hessForkPrepare, hessPassH1Prog, caller, runCoins_probQuery_eq_liftRight]
  simpa only [List.drop_zero, hessSavedProg] using
    runWith_blsLogged_hessForkLoop_bind P d s n coins simA simV h2
      (hessSavedProg P.toPairingGroupFamily d machine c e n s coins) hb
      ⟨[], [], [], 0, 0⟩ pairs h1 (pairs.map Prod.fst) (by simp) rfl

private theorem hessForkPass_mod_eq (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (caller : HessForkCaller P.toPairingGroupFamily) :
    let q := P.G₀.order caller.groupParameters
    hessForkPass P machine c e caller =
      hessForkPass P machine c e { caller with
        simA := caller.simA.map (· % q)
        simV := caller.simV.map (· % q)
        h2Bank := caller.h2Bank.map (· % q) } := by
  intro q
  set caller' : HessForkCaller P.toPairingGroupFamily :=
    { caller with
      simA := caller.simA.map (· % q)
      simV := caller.simV.map (· % q)
      h2Bank := caller.h2Bank.map (· % q) }
  have hgetD (l : List ℕ) (i : ℕ) : (l.map (· % q)).getD i 0 % q = l.getD i 0 % q := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? <;> simp
  have hstep : hessForkStep P.toPairingGroupFamily caller =
      hessForkStep P.toPairingGroupFamily caller' := by
    funext ⟨op, w⟩ st
    cases op with
    | hashId | extract => rfl
    | hashMsg =>
        refine congrArg pure ?_
        dsimp only [hessForkHashMsgStep]
        cases st.h2Table.find? (fun e => e.point == w) with
        | some _ => rfl
        | none => cases h : caller.h2Bank[st.h2Count]? <;> simp [caller', List.getElem?_map, h, q]
    | sign =>
        simp only [hessForkStep]
        refine congrArg _ (funext fun qidW => ?_)
        dsimp only [hessForkSignPost, hessForkSignCore, caller']
        rw [P.G₀.smul_encode, P.G₀.smul_encode,
          ← ZMod.natCast_mod ((caller.simA.map (· % q)).getD st.used 0),
          ← ZMod.natCast_mod (caller.simA.getD st.used 0), hgetD, hgetD]
  have hfin : hessForkFinish P caller = hessForkFinish P caller' := by
    funext outWord st
    simp only [hessForkFinish]
    congr 1
    funext qidW
    dsimp only [hessForkFinishPost, caller']
    cases st.h2Table.find? _ with
    | some _ => rfl
    | none => cases h : caller.h2Bank[st.h2Count]? <;> simp [List.getElem?_map, h, q]
  simp only [hessForkPass, hessForkPrepare, hstep, hfin, caller']

/-- Ideal-key, ideal-bank BLS game matching `hessTwoPassH1Prog`. -/
private noncomputable def hessIdealBlsGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (PMF.uniformOfFintype (BitString B)).bind fun coins =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
              (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
                (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
                  (hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)))
                []).map Prod.fst

/-- Inner two-pass BLS forging game body under fixed key `s`, coin tape `coins`, and banks. -/
private noncomputable def hessBlsForgerBody (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (simA simV h2₁ h2₂ : List ℕ) : Game :=
  let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
  (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
    (hessTwoPassForger P machine c e n d mpkWord coins simA simV h2₁ h2₂) ([], [])).bind
    fun out =>
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        ((P.blsNativeROMScheme n d).verify mpkWord out.1.1 out.1.2) out.2.2).map fun v =>
          v.1 && !(out.2.1.map Prod.fst).contains out.1.1

private theorem hessRunCoins_isQueryBounded (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (hkeyLen : (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD) :
    (hessSavedProg P d machine c e n s coins).IsQueryBounded (savedCoinBudget c e keyC keyD n) :=
  (machine.isCostBounded_runCoins
    (cost := fun _ : HessOracleOp × List Bool => 1)
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    1 (fun op w => OracleComp.IsCostBounded.query (op, w)) _ _).mono <| by
      rw [mul_one]
      exact (List.length_take_le _ _).trans (clock_le_savedCoinBudget c e keyC keyD n hkeyLen)

private theorem hessBlsForgerBody_eq_twoPass (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (s : ZMod (P.G₀.order d)) (coins : BitString B)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hb : (hessSavedProg P.toPairingGroupFamily d machine c e n s
      (List.ofFn coins)).IsQueryBounded B) :
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
        (hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins))) []).map
      Prod.fst =
    hessBlsForgerBody P n d machine c e s (List.ofFn coins)
      (List.ofFn fun i => (simA i).val) (List.ofFn fun i => (simV i).val)
      (List.ofFn fun i => (h2₁ i).val) (List.ofFn fun i => (h2₂ i).val) := by
  set prog := hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)
  have hp1 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
    simA simV h2₁ [] [] hb
  simp only [List.map_nil, List.append_nil] at hp1
  simp only [hessBlsForgerBody, hessTwoPassForger, hessTwoPassH1Prog, runWith_norm, pmf_norm]
  let cont (q : HessPassResult × List (List Bool × P.G₀.Carrier d) × List (List Bool)) : Game :=
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (if h : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 then
        hessPassH1Prog P d s simA simV (Probability.Forking.splice ⟨q.1.tag - 1, h.2⟩ h2₁ h2₂)
          prog >>= fun p => hessBlsVerifyFresh P d s q.1.idStar
            (hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord p.1.uWord p.1.vWord)
            (p.2 ++ q.2.2)
      else hessBlsVerifyFresh P d s [] [] q.2.2) q.2.1).map Prod.fst
  change PMF.bind _ (cont ∘ fun p : (HessPassResult × List (List Bool)) × _ =>
    (p.1.1, p.2, p.1.2)) = _
  rw [← PMF.bind_map, ← hp1, PMF.bind_map]
  peel_binds q
  have htagLe : q.1.tag ≤ B + 1 := by
    have hpm : (q.1, q.2.2, q.2.1.map Prod.fst) ∈ _ :=
      hp1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, q_mem, rfl⟩
    supp_cases hpm with ⟨p, hp, hEq⟩
    have h1 : p.1 ∈ ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    have heq : (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map Prod.fst = _ :=
      @RandomOracle.map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ instBEqOfDecidableEq
        inferInstance _ _ (OracleComp.queryFinset _) _ (OracleComp.queriesSatisfy_queryFinset _) 0
    obtain ⟨fDom, _, hf⟩ := (PMF.mem_support_map_iff _ _ _).mp (heq ▸ h1)
    have hbounds := hessH2ForkProg_tag_bounds P d s simA simV
      (fun x => if hx : x ∈ _ then fDom ⟨x, hx⟩ else 0) prog hb h2₁
      (res := p.1.1) (extracted := p.1.2)
      (Prod.ext ((evalPure_evalH2Tape _ _ _).symm.trans hf) rfl)
    rw [← hEq.1]
    exact hbounds.1.trans hbounds.2.1
  dsimp only [cont]
  by_cases h0 : q.1.tag = 0
  · simp only [h0, ↓reduceIte, lt_self_iff_false, false_and, ↓reduceDIte, hessBlsVerifyFresh,
      runWith_norm, pmf_norm, Function.comp_def]
    rfl
  · have hpos : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
    set j : Fin (B + 1) := ⟨q.1.tag - 1, hpos.2⟩
    have hspl : (List.ofFn fun i => (h2₁ i).val).take (q.1.tag - 1) ++
        (List.ofFn fun i => (h2₂ i).val).drop (q.1.tag - 1) =
        List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val := by
      rw [← Probability.Forking.ofFn_splice j (fun i => (h2₁ i).val) (fun i => (h2₂ i).val)]
      exact congrArg List.ofFn
        (funext fun i => by simp [Probability.Forking.splice, apply_ite ZMod.val])
    simp only [h0, ↓reduceIte, hpos.1, hpos.2, and_self, ↓reduceDIte, hspl, hessBlsVerifyFresh,
      runWith_norm, pmf_norm, Function.comp_def]
    have hstep := congrArg (fun μ => μ.bind fun x =>
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessBlsVerifyFresh P d s q.1.idStar
          (hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord x.1.uWord x.1.vWord)
          x.2.2) x.2.1).map Prod.fst)
      (runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
        simA simV (Probability.Forking.splice j h2₁ h2₂) q.2.1 q.2.2 hb)
    simp only [PMF.bind_map, Function.comp_def, hessBlsVerifyFresh, runWith_norm, pmf_norm] at hstep
    exact hstep.symm

private theorem wordEufCmaGame_hessToBlsForger_eq_ideal_banks (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order (description n)),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    CloseTo
      (hessIdealBlsGame P d machine c e keyC keyD n)
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD n))
      ((((4 * B + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro d B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let bank (m : ℕ) := ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))
  let midGame : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      (BitString.uniformList B).bind fun coins =>
        (bank B).bind fun simA => (bank B).bind fun simV =>
          (bank (B + 1)).bind fun h2₁ => (bank (B + 1)).bind fun h2₂ =>
            hessBlsForgerBody P n d machine c e s coins simA simV h2₁ h2₂
  have hrep (m : ℕ) : CloseTo
      ((PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).map
        fun f => List.ofFn fun i => (f i).val)
      ((bank m).map (List.map (· % P.G₀.order d)))
      ((m : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    have hiid := ((P.G₀.closeTo_uniform_sampleExp n d).iid m).map
      fun f => List.ofFn fun i => (f i).val
    rw [Probability.PMF.iid_uniformOfFintype, Probability.PMF.iid_map, PMF.map_comp] at hiid
    dsimp only [bank]
    rw [ProbComp.eval_replicate_iid, PMF.map_comp]
    simpa only [Function.comp_def, List.map_ofFn, ZMod.val_natCast] using hiid
  have hstep1 : CloseTo midGame
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD n))
      (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine (show midGame = _ from ?_) ▸
      (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind_left _
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.bind_map]
    peel_binds s
    dsimp only [Function.comp_def]
    rw [ROMSignature.eval_world_worldRealize, P.runWith_runLogged_routeWord_blsNativeROMScheme]
    simp only [pmf_norm, OracleComp.runWith_eq_run_interpret, hessToBlsForger,
      runWith_norm, BitString.eval_sampleList, Function.comp_def, hessBlsForgerBody, bank]
    rfl
  have hstep2 : CloseTo (hessIdealBlsGame P d machine c e keyC keyD n) midGame
      ((4 * B + 2 : ℕ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    simp only [hessIdealBlsGame, midGame, BitString.uniformList, PMF.bind_map]
    peel_binds s coins
    have hqb := hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
      (List.ofFn coins) (hkeyLen s)
    simp_rw [hessBlsForgerBody_eq_twoPass P n d machine s coins _ _ _ _ hqb]
    have hcl := (hrep B).bind fun a _ => (hrep B).bind fun v _ =>
      (hrep (B + 1)).bind fun h₁ _ => (hrep (B + 1)).bind_left
        (hessBlsForgerBody P n d machine c e s (List.ofFn coins) a v h₁)
    simp only [PMF.bind_map, Function.comp_def] at hcl
    have hbodyMod (a v h₁ h₂ : List ℕ) :
        hessBlsForgerBody P n d machine c e s (List.ofFn coins) a v h₁ h₂ =
        hessBlsForgerBody P n d machine c e s (List.ofFn coins) (a.map (· % P.G₀.order d))
          (v.map (· % P.G₀.order d)) (h₁.map (· % P.G₀.order d)) (h₂.map (· % P.G₀.order d)) := by
      dsimp only [hessBlsForgerBody, hessTwoPassForger]
      simp_rw [hessForkPass_mod_eq P machine c e ⟨n, d, _, _, a, v, _⟩,
        List.map_append, List.map_take, List.map_drop]
    simp_rw [← hbodyMod] at hcl
    exact hcl.mono (le_of_eq (by push_cast; ring))
  refine (hstep2.trans hstep1).mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact congrArg _ (by push_cast; ring)

/-- Saved-coin intermediate Hess game parameterized by the stateful oracle handler `oracle`. -/
private noncomputable def hessSavedGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ)
    (oracle : ZMod (P.G₀.order d) →
      HessOracleOp × List Bool → StateT (HessGameState P.toPairingGroupFamily d) PMF (List Bool)) :
    Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      (OracleComp.runWith (oracle s)
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins) ⟨[], [], [], []⟩).bind
        fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

/-- **Forking bound from Game 2 (`hessSimOracle`) to `hessIdealBlsGame`**: presamples `(simA, simV)`
via `OracleComp.IsQueryBounded.run_interpret_presample` and `H₂` via
`runWith_evalH2Tape_eq_presample`, converts lazy `H₁` to an eager uniform function on a finite
cover via `bind_runWith_h1_eq_uniform`, and applies `Probability.Forking.le_add_sqrt_fork` with
`evalPure_hessTwoPassH1Prog_of_fork`. -/
private theorem succProbability_hessSimGame_le_idealBlsGame (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability
      (hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d)) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
        Real.sqrt (((B + 1 : ℕ) : ℝ) *
          (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) := by
  intro B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let H2 : Type := Fin (B + 1) → ZMod (P.G₀.order d)
  let mkProg (s : ZMod (P.G₀.order d)) (coins : BitString B) :=
    hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)
  have hqb (s coins) : (mkProg s coins).IsQueryBounded B :=
    hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s _ (hkeyLen s)
  let First : Type := ZMod (P.G₀.order d) × BitString B ×
    (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
  let dom : Finset (List Bool) :=
    (Finset.univ : Finset (First × H2 × H2)).biUnion fun p =>
      OracleComp.queryFinset (hessPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1
        (mkProg p.1.1 p.1.2.1)) ∪ OracleComp.queryFinset
        (hessTwoPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 (mkProg p.1.1 p.1.2.1))
  let liftF (fDom : dom → P.G₀.Carrier d) (q : List Bool) : P.G₀.Carrier d :=
    if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
  let firstPMF := PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))
  let A := OracleComp.forkingAlgorithm 0 (B + 1) fun st : First × (dom → P.G₀.Carrier d) =>
    hessH2ForkProg P d st.1.1 st.1.2.2.1 st.1.2.2.2 (liftF st.2) (mkProg st.1.1 st.1.2.1)
  have hacc : hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d) =
      Probability.Forking.accept firstPMF A := by
    simp only [hessSavedGame, Probability.Forking.accept, First, firstPMF,
      ← Probability.PMF.uniformOfFintype_prod, BitString.uniformList, pmf_norm, Function.comp_def]
    peel_binds s coins
    unfold hessSimOracle
    rw [OracleComp.runWith_eq_run_interpret,
      ← (hqb s coins).run_interpret_presample (PMF.uniformOfFintype _) (0, 0)
        (hessSimPairOracle P.toPairingGroupFamily d s) ⟨[], [], [], []⟩,
      Probability.PMF.iid_uniformOfFintype, PMF.bind_bind]
    relabel_uniform (Equiv.arrowProdEquivProdArrow (Fin B) _ _).symm with p
    rcases p with ⟨simA, simV⟩
    symm
    dsimp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    have hsimH2 := run_hessH1H2From_eq_simPresampled P d s simA simV
      (mkProg s coins) (hqb s coins) [] ⟨[], [], [], 0, 0⟩ [] (by simp)
      ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [List.drop_zero] at hsimH2
    rw [← hsimH2]
    change PMF.map ((fun r : HessPassResult × List (List Bool) =>
      decide (r.1.tag ≠ 0)) ∘ Prod.fst) _ = _
    rw [← PMF.map_comp, runWith_evalH2Tape_eq_presample _
        (hessH1H2From_h2Cost P d s simA simV (hqb s coins) ⟨[], [], [], 0, 0⟩) [],
      bind_runWith_h1_eq_uniform (PMF.uniformOfFintype H2) dom
        (fun h2 => evalH2Tape (hessH1H2From P d s simA simV (mkProg s coins) ⟨[], [], [], 0, 0⟩)
          (List.ofFn h2)) fun h2 _ => (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq =>
            Finset.mem_biUnion.mpr ⟨((s, coins, simA, simV), h2, h2), Finset.mem_univ _,
              Finset.mem_union_left _ hq⟩]
    simp only [pmf_norm, Function.comp_def]
    peel_binds fDom h2
    refine congrArg PMF.pure ?_
    simp only [A, OracleComp.forkingAlgorithm, hessH2ForkProg, OracleComp.forkNamedPosition, liftF,
      evalPure_evalH2Tape, OracleComp.runWithAnswers_map]
    exact (hessH2ForkProg_tag_bounds P d s simA simV (liftF fDom) (mkProg s coins)
      (hqb s coins) h2 rfl).2.2.symm
  have hfrkLe : ((Probability.Forking.fork firstPMF A).map Option.isSome true).toReal ≤
      (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ) := by
    rw [Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [Probability.Forking.fork]
    simp only [hessIdealBlsGame, First, firstPMF, ← Probability.PMF.uniformOfFintype_prod,
      pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun s _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun coins _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun simA _ =>
          Probability.PMF.bind_apply_mono_on_support _ _ fun simV _ => ?_
    conv_rhs =>
      arg 1
      arg 2
      ext h2₁
      rw [bind_runWith_h1_eq_uniform (PMF.uniformOfFintype H2) dom _ fun h2₂ _ =>
        (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq => Finset.mem_biUnion.mpr
          ⟨((s, coins, simA, simV), h2₁, h2₂), Finset.mem_univ _, Finset.mem_union_right _ hq⟩]
    conv_rhs =>
      arg 1
      simp only [← PMF.bind_pure_comp]
      rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun fDom _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h2₁ _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun h2₂ _ => ?_
    cases hf : (Probability.Forking.onTapes A ((s, coins, simA, simV), fDom) h2₁ h2₂).isSome with
    | false => simp [PMF.pure_apply]
    | true =>
        dsimp only [Function.comp_def]
        rw [show (fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0) = liftF fDom from rfl,
          evalPure_hessTwoPassH1Prog_of_fork P d s simA simV (liftF fDom) (mkProg s coins) h2₁ h2₂
            hf]
  rw [Game.coe_succProbability, hacc]
  exact (ZMod.card (P.G₀.order d) ▸ Probability.Forking.le_add_sqrt_fork firstPMF A).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrkLe (Nat.cast_nonneg _))))

private theorem closeTo_hessIBSEufIdCmaGame_idealGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encWordTriple <$> A n d pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let B := savedCoinBudget c e keyC keyD n
    CloseTo (hessIBSEufIdCmaGame P n d A)
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      ((((B + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro B
  let midGame : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
        (A n d mpkWord) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d mpkWord out
  have hstep0 : CloseTo (hessIBSEufIdCmaGame P n d A) midGame (1 / 2 ^ n : ℝ≥0∞) := by
    have hbind := (closeTo_hessSetupWord P.toPairingGroupFamily n d).bind_left fun keys =>
      (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d keys.2)
        (A n d keys.1) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d keys.1 out
    rw [PMF.bind_map] at hbind
    simpa only [hessIBSEufIdCmaGame, midGame, pmf_norm, Function.comp_def,
      ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using hbind
  have hstep1 : CloseTo midGame
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      (B * (1 / 2 ^ n : ℝ≥0∞)) := by
    dsimp only [midGame, hessSavedGame]
    peel_binds s
    set mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    have hdecA :
        ((ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d mpkWord out) =
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (encWordTriple <$> A n d mpkWord) ⟨[], [], [], []⟩).bind fun out =>
            hessGameFinish P d mpkWord (hessTripleDecoder.decode out.1, out.2) := by
      simp only [runWith_norm, pmf_norm, Function.comp_def, hessTripleDecoder.decode_enc,
        Prod.mk.eta]
    rw [hdecA, hreplayEq mpkWord (hkeyLen s), PMF.bind_bind]
    peel_binds coins
    rw [runCoins_probQuery_eq_liftRight, ProbOracleComp.runWith_liftRight]
    have hqb : ProbOracleComp.IsQueryBounded (OracleComp.liftRight
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins)) B := by
      rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret]
      exact (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
        coins (hkeyLen s)).probOracleComp
    simpa only [hessSavedProg, ProbOracleComp.runWith_liftRight] using
      (ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (closeTo_hessGameOracle_ideal_step P.toPairingGroupFamily d n s)
        hqb ⟨[], [], [], []⟩).bind_left
        (fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2))
  refine (hstep0.trans hstep1).mono (le_of_eq ?_)
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  ring

end Reduction

/-- **Concrete forking reduction bound from word-level Hess IBS EUF-ID-CMA to native BLS EUF-CMA**:
for any saved-coin compilation `machine` of a Hess IBS forger `A` with budget
`B = savedCoinBudget c e keyC keyD n`, the real adaptive EUF-ID-CMA winning probability of `A` is
bounded in terms of the native BLS EUF-CMA winning probability of `hessToBlsForger` as
`Pr[HessWin] ≤ (B + 1) / 2^n + B^2 / q + (B + 1) / q + √((B + 1) · (Pr[BLSWin] + (4B + 3) / 2^n))`.
-/
theorem succProbability_hessIBSEufIdCmaGame_le_bls (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order (description n)),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encWordTriple <$> A n (description n) pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let blsProb := Game.succProbability (wordEufCmaGame
      ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (P.blsNativeROMScheme n d)
      (hessToBlsForger P description machine c e keyC keyD n))
    (Game.succProbability (hessIBSEufIdCmaGame P n d A) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / 2 ^ n + ((B * B : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
      Real.sqrt (((B + 1 : ℕ) : ℝ) *
        ((blsProb : ℝ) + ((4 * B + 3 : ℕ) : ℝ) / 2 ^ n)) := by
  intro d B blsProb
  have h01 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (closeTo_hessIBSEufIdCmaGame_idealGame P n d A machine c e keyC keyD hkeyLen hreplayEq)))
  have h12 : CloseTo
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      (hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d))
      ((((B * B : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero), ENNReal.coe_natCast]
    dsimp only [hessSavedGame]
    peel_binds s coins
    exact (closeTo_runWith_hessIdeal_sim P.toPairingGroupFamily d s
      (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s coins
        (hkeyLen s))).bind_left _
  have ha12 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h12))
  have hfork := succProbability_hessSimGame_le_idealBlsGame P d machine c e keyC keyD n hkeyLen
  have hblsStep := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      (wordEufCmaGame_hessToBlsForger_eq_ideal_banks P description machine
        c e keyC keyD n hkeyLen)))
  have hsqrt :
      Real.sqrt (((B + 1 : ℕ) : ℝ) *
        (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) ≤
      Real.sqrt (((B + 1 : ℕ) : ℝ) * ((blsProb : ℝ) + ((4 * B + 3 : ℕ) : ℝ) / 2 ^ n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by simpa only [blsProb, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_ofNat] using hblsStep)
      (Nat.cast_nonneg _))
  cast_linarith [h01, ha12, hfork, hsqrt]

end Cslib.Crypto.Protocols.HessIBS

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HessIBS
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- **Asymptotic adaptive EUF-ID-CMA security of identity-bound asymmetric word-level Hess IBS
under co-CDH**: an unregistered identity-bound asymmetric variant / intermediate step structured
after Florian Hess (SAC 2002 / LNCS 2595, 2003) and Bellare–Namprempre–Neven (2009), **not** a
registered deviations-free theorem for Hess (SAC 2002) Scheme 1 (tracked under `#5293` and `#640`,
alongside `Pairing.BLSSecurity`).

If `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` ([BonehShoup2023], Attack Game 15.1 &
Definition 15.3, p. 628) holds for a polynomial-time computable sequence of pairing-group
descriptions `description`, then word-level Hess IBS satisfies `HessIBSEufIdCma` against every
uniform strict oracle-PPT forger via `hessToBlsForger` (`isOraclePPT_hessToBlsForger`,
`succProbability_hessIBSEufIdCmaGame_le_bls`) and `CoCDH.eufCma_blsNativeROMScheme`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627–629), with the following deviations from
Hess (SAC 2002) Scheme 1:

1. **Identity-bound hash `H₂(id, msg, r)`:** `encodeHashPoint` binds `(id, msg, r)` instead of
   Hess's `h(m, r)`, eliminating target-identity guessing and enabling direct forking extraction to
   native BLS EUF-CMA.
2. **Asymmetric Type-3 pairing with fixed `p₁ = g₀` under `CoCDH`:** uses a
   `DecodablePairingGroupFamily` with `p₁ = P.G₀.generator d` and `g₂ = P.G₁.generator d` instead
   of a symmetric `G₁ = G₂` pairing with arbitrary `P₁ ∈ G₁*` under CDH.
3. **Deterministic description family:** fixes a deterministic polynomial-time sequence
   `description` (`PMF.pure (description n)`), inherited from `CoCDH.eufCma_blsNativeROMScheme`.
4. **Approximate-uniform `sampleExp` sampling:** uses `hessSetupWord` (`schnorrSigKeyGen`) and
   `P.G₀.sampleExp` instead of exact uniform draws on `ZMod q`. -/
theorem CoCDH.hessIBSEufIdCma (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    HessIBSEufIdCma P description := by
  intro A hA
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c₂, k₂, hlen₂⟩ := hdesc.polyBounded_length.exists_le
  have h2 (n : ℕ) : (P.G₀.encDesc (description n)).length ≤ c₂ * (n + 1) ^ k₂ := by
    simpa only [encUnary_apply, List.length_replicate] using hlen₂ n
  have hdescPoly : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr ⟨c₂, k₂, h2⟩
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ by fun_prop)
  have hkeyLen : ∀ n (s : ZMod (P.G₀.order (description n))),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD := fun n s =>
    (hlen₁ _ _).trans ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (h2 n)) k₁)).trans (hkeyBound n))
  have hA' : IsOraclePPT encWordTriple (fun n mpk => A n (description n) mpk) := by
    refine hA.preprocess (prepare := fun p : ℕ × List Bool => (p.1, description p.1, p.2)) ?_
    have hd : ComputableInPolyTime (fun p : ℕ × List Bool => description p.1)
        (encProd encUnary encBits) P.G₀.encDesc := hdesc.comp (by fun_prop)
    dsimp only [encHessInput]
    fun_prop
  obtain ⟨k, Control, _, machine, c, e, hreplay, _, hrun⟩ :=
    hA'.exists_savedCoins_of_length_le keyC keyD
  let B : ℕ → ℕ := savedCoinBudget c e keyC keyD
  let blsProb (n : ℕ) : ℝ≥0 := Game.succProbability (wordEufCmaGame
    ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
    (P.blsNativeROMScheme n (description n))
    (hessToBlsForger P description machine c e keyC keyD n))
  have hblsNeg : Negligible blsProb :=
    (CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPoly).negligible
      (hessToBlsForger P description machine c e keyC keyD)
      (isOraclePPT_hessToBlsForger P hdesc machine c e keyC keyD hreplay)
  have hBpoly : PolynomiallyBounded B := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hinvQ : Negligible fun n => ((P.G₀.order (description n) : ℝ≥0))⁻¹ :=
    hCoCDH.cdh.negligible_inv_order
  have hneg : Negligible fun n =>
      ((B n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((B n * B n : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      ((B n + 1 : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      NNReal.sqrt (((B n + 1 : ℕ) : ℝ≥0) *
        (blsProb n + ((4 * B n + 3 : ℕ) : ℝ≥0) / 2 ^ n)) := by
    negligible
  refine negligible_of_le hneg fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hbound := succProbability_hessIBSEufIdCmaGame_le_bls P description A machine c e keyC keyD n
    (hkeyLen n) (hrun n)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt, div_eq_mul_inv] using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
