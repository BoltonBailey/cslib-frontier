/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WatersSig.Security.Algebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Waters (2005) Signatures: Game Hops and Abort-Free Simulation Reduction

Internal game-hop proofs for `CslibFrontier/Crypto/Computational/WatersSig/Security.lean`:

* **Hop 1 (`eufCmaGame_waters_le_realIdeal`):** replaces approximate `sampleExp` key-generation and
  signing exponents by exact uniform `ZMod p` draws using
  `ProbOracleComp.closeTo_runWith_of_isQueryBounded`, `advantage_bind_sampleExp_triple_le`, and
  `advantage_bind_iid_sampleExp_le`, at statistical loss `(3 + n + Q) / 2 ^ n`.
* **Hop 2 (`realIdeal_le_simIdeal`):** applies `inv_le_prob_watersGood`, shifts `(γ, γs)` into
  `WatersEmbed`, couples the real and simulated signing oracles via `OracleComp.IdenticalUntilBad`,
  presamples the signing randomness bank onto `watersSimWordStep` via
  `ProbOracleComp.IsQueryBounded.run_interpret_presample`, and extracts the CDH target via
  `WatersEmbed.watersCDHWordFinish_eq_cdh`.
* **Hop 3 (`simIdealInner_le_cdhWord`):** replaces the exact uniform `(y', ys, bank)` draws inside
  `watersSimNoLogGame` by `sampleExp` draws at statistical loss `(1 + n + Q) / 2 ^ n` using
  `PrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp` and `CloseTo.bind`.

## Main definitions

* `Cslib.Crypto.Waters.watersRealIdealGame`: intermediate EUF-CMA game with exact uniform `ZMod p`
  key-generation and signing exponents.
* `Cslib.Crypto.Waters.watersSimNoLogGame`: exact-sampling CDH simulator game without query
  logging.

## Main results

* `Cslib.Crypto.Waters.eufCmaGame_waters_le_realIdeal`: Hop 1 statistical closeness bound.
* `Cslib.Crypto.Waters.realIdeal_le_simIdeal`: Hop 2 abort-free counting and simulation bound.
* `Cslib.Crypto.Waters.simIdealInner_le_cdhWord`: Hop 3 inner `sampleExp` closeness bound.
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Query invariants and core games -/

private theorem isCostBounded_runCoins_word {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit) (n : ℕ) (pkWord coins : List Bool) {Q : ℕ}
    (hlen : coins.length ≤ Q) :
    (watersRunCoins machine n pkWord coins).IsQueryBounded Q :=
  (Turing.MultiTapePTM.isCostBounded_runCoins machine
    (fun op word => (ProbOracleComp.query (op, word) : FunctionOracleComp Unit (List Bool)))
    1 (fun op word => ProbOracleComp.isCostBounded_query (fun _ => 1) (op, word))
    coins (encProd encUnary encBits (n, pkWord))).mono (by simpa using hlen)

private theorem pmf_bind_le_mul_bind_four {A B C Ω : Type}
    (c : ℝ≥0∞) (μA : PMF A) (μB : PMF B) (μC : PMF C) (μ : PMF Ω)
    (g : Ω → Game) (f : A → B → C → Ω → Game)
    (h : ∀ w ∈ μ.support, g w true ≤ c * (μA.bind fun a => μB.bind fun b =>
      μC.bind fun cc => f a b cc w) true) :
    (μ.bind g) true ≤ c * (μA.bind fun a => μB.bind fun b => μC.bind fun cc =>
      μ.bind (f a b cc)) true := by
  rw [show (μA.bind fun a => μB.bind fun b => μC.bind fun cc => μ.bind (f a b cc)) =
      μ.bind fun w => μA.bind fun a => μB.bind fun b => μC.bind fun cc => f a b cc w from by
    pmf_swap]
  exact Probability.PMF.bind_apply_le_mul_bind_apply_on_support μ h

private theorem runWith_realOnline_props {α : Type} (n : ℕ)
    (ansLaw : List Bool → PMF (List Bool)) (prog : FunctionOracleComp Unit α)
    {N : ℕ} (hbound : prog.IsQueryBounded N) {res : α} {queried : List (List Bool)}
    (hmem : (res, queried) ∈ (ProbOracleComp.runWith (fun req q =>
      if req.2.length == n then (ansLaw req.2).map (fun ans => (ans, req.2 :: q))
      else PMF.pure ([], q)) prog []).support) :
    (∀ M ∈ queried, M.length = n) ∧ queried.length ≤ N := by
  have hlen : ∀ M ∈ queried, M.length = n := by
    refine ProbOracleComp.runWith_invariant _ (fun q => ∀ M ∈ q, M.length = n) ?_ prog []
      (fun _ h => False.elim (List.not_mem_nil h)) res queried hmem
    intro req q hq ans q' h1
    split_ifs at h1 with hlenReq
    · supp_cases h1
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM'
      · exact beq_iff_eq.mp hlenReq
      · exact hq M hM'
    · supp_cases h1
      exact hq
  have hcount : queried.length ≤ N := by
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    refine (OracleComp.IsCostBounded.measure_le hbound _ List.length
      (fun x q ans q' hx => ?_) hmem).trans_eq (by simp)
    rcases x with j | req
    · supp_cases hx [OracleComp.sumHandler, StateT.lift]
      simp
    · simp only [OracleComp.sumHandler] at hx
      split_ifs at hx <;> supp_cases hx <;> simp
  exact ⟨hlen, hcount⟩

private def watersWinPred (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (pkWord : List Bool) (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  let ((msg, sig), queried) := out
  (msg.length == n) && !queried.contains msg && watersVerify P description pkWord msg sig

private def watersGoodWin (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (n m k x' : ℕ) (xs : List ℕ) (pkWord : List Bool)
    (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  let ((msg, _), queried) := out
  watersWinPred P description n pkWord out &&
    decide (watersF m k x' xs msg = 0 ∧ ∀ M ∈ queried, watersF m k x' xs M ≠ 0)

private noncomputable def watersRealOracle (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (n : ℕ) (α β : ZMod (P.G₀.order d)) (u' : P.G₀.Carrier d) (us : List (P.G₀.Carrier d)) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun req q =>
    if req.2.length == n then
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r =>
        (watersRealSigWord P d α β u' us req.2 r, req.2 :: q)
    else PMF.pure ([], q)

private noncomputable def watersRealIdealRun (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    PMF ((List Bool × List Bool) × List (List Bool)) :=
  let d := description n
  let g := P.G₀.generator d
  let u' := γ • g
  let us := List.ofFn fun i => γs i • g
  let pkWord := watersPKOf P d n α β u' us
  (BitString.uniformList (watersCoinsLen cCoins degCoins n pkWord)).bind fun coins =>
    ProbOracleComp.runWith (watersRealOracle P d n α β u' us)
      ((Decoder.bits.pair Decoder.bits).decode <$> watersRunCoins machine n pkWord coins) []

/-- Intermediate EUF-CMA game drawing Waters key-generation and signing exponents from exact
uniform distributions over `ZMod (P.G₀.order (description n))`. -/
noncomputable def watersRealIdealGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          let pkWord := watersPKOf P d n α β (γ • g) (List.ofFn fun i => γs i • g)
          (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind fun out =>
            PMF.pure (watersWinPred P description n pkWord out)

/-- Exact-sampling CDH simulator game with query budget `Q` and no signing-query log. -/
@[expose] noncomputable def watersSimNoLogGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
              (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
                (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
                  watersCDHWordTailGame P machine cCoins degCoins n d α β
                    ⟨k.val, m, x'.val, List.ofFn fun i => (xs i).val,
                      y'.val, List.ofFn fun i => (ys i).val⟩
                    (List.ofFn fun i => (bank i).val)

/-! ### Hop 1: Replacing `sampleExp` key-generation and signing draws by exact uniform draws -/

private theorem eufCmaRun_bank_le (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n a b α' : ℕ) (αs : List ℕ)
    (hrunCoins : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (watersCoinsLen cCoins degCoins x.1 x.2)).bind fun coins =>
          ProbOracleComp.runWith oracle (watersRunCoins machine x.1 x.2 coins) s)
    (hcoins : watersCoinsLen cCoins degCoins n
      (watersKeyPairOfExps P n (description n) a b α' αs).1 ≤ Q) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let pkSk := watersKeyPairOfExps P n d a b α' αs
    let u' := (α' : ZMod p) • g
    let us := αs.map fun αi : ℕ => (αi : ZMod p) • g
    Game.advantage
      ((ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        ((SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2)))
        (adversary n pkSk.1)).run [])).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out))
      (((BitString.uniformList (watersCoinsLen cCoins degCoins n pkSk.1)).bind fun coins =>
        ProbOracleComp.runWith (watersRealOracle P d n a b u' us)
          ((Decoder.bits.pair Decoder.bits).decode <$>
            watersRunCoins machine n pkSk.1 coins) []).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out)) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  intro d p g pkSk u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let oExp : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)).map fun r =>
        (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  have hO : (fun q state => ProbComp.eval (SignatureScheme.signingOracleOn (·.length == n)
      (watersSign P description) pkSk.2 q state)) = oExp := by
    funext req q
    dsimp only [SignatureScheme.signingOracleOn, oExp]
    split_ifs
    · rw [ProbComp.eval_bind, eval_watersSign_eq_realSig]
      simp only [pmf_norm]
      rfl
    · simp only [pmf_norm]
  have hdec : (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (fun q : List Bool × List (List Bool) => PMF.pure (watersWinPred P description n pkSk.1
        ((Decoder.bits.pair Decoder.bits).decode q.1, q.2))) ∘
      Prod.map (encProd encBits encBits) id := by
    funext r
    simp only [Function.comp_def, Prod.map, id_eq, (Decoder.bits.pair Decoder.bits).decode_enc]
  have hleft : (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2))
        (adversary n pkSk.1)).run [])).bind
        (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (BitString.uniformList (watersCoinsLen cCoins degCoins n pkSk.1)).bind fun coins =>
        (ProbOracleComp.runWith oExp ((Decoder.bits.pair Decoder.bits).decode <$>
          watersRunCoins machine n pkSk.1 coins) []).bind
          (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) := by
    rw [ProbOracleComp.eval_run_interpret, hO, ← ProbOracleComp.runWith_eq_run_interpret, hdec,
      ← PMF.bind_map, ← ProbOracleComp.runWith_map oExp (encProd encBits encBits),
      hrunCoins (n, pkSk.1), PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun coins => ?_)
    simp only [runWith_norm, pmf_norm, (Decoder.bits.pair Decoder.bits).decode_enc]
  rw [hleft, PMF.bind_bind]
  peel_binds coins
  have hcost : ((Decoder.bits.pair Decoder.bits).decode <$>
      watersRunCoins machine n pkSk.1 coins).IsQueryBounded Q :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_runCoins_word machine n pkSk.1 coins
        ((BitString.mem_support_uniformList_iff.mp coins_mem).le.trans hcoins))
  have hstep : ∀ req q, CloseTo (oExp req q) (watersRealOracle P d n a b u' us req q)
      (1 / 2 ^ n : ℝ≥0) := fun req q => by
    dsimp only [oExp, watersRealOracle]
    split_ifs
    · exact (P.G₀.closeTo_uniform_sampleExp n d).symm.map _
    · exact (CloseTo.refl _).mono zero_le
  have hbound : (Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (((Q : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast Q, ← ENNReal.coe_mul, mul_one_div]
  exact Game.advantage_bind_le_of_closeTo
    (hbound ▸ ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep hcost []) _

/-- **Hop 1:** `watersSignatureScheme.eufCmaGame` is within `(3 + n + Q) / 2 ^ n` of
`watersRealIdealGame`. -/
theorem eufCmaGame_waters_le_realIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n : ℕ)
    (hcoins : ∀ g₁ g₂ u' (us : List (P.G₀.Carrier (description n))), us.length = n →
      watersCoinsLen cCoins degCoins n (encWatersPK ⟨n, P.G₀.encode (description n) g₁,
        P.G₀.encode (description n) g₂, P.G₀.encode (description n) u',
        us.map (P.G₀.encode (description n))⟩) ≤ Q)
    (hrunCoins : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (watersCoinsLen cCoins degCoins x.1 x.2)).bind fun coins =>
          ProbOracleComp.runWith oracle (watersRunCoins machine x.1 x.2 coins) s) :
    Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      (watersRealIdealGame P description machine cCoins degCoins n) ≤
      (3 + n + Q : ℝ≥0) / 2 ^ n := by
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let realBody (a b α' : ZMod p) (αs : Fin n → ZMod p) : Game :=
    let pkWord := watersPKOf P d n a b (α' • g) (List.ofFn fun i => αs i • g)
    (watersRealIdealRun P description machine cCoins degCoins n a b α' αs).bind fun out =>
      PMF.pure (watersWinPred P description n pkWord out)
  let mid : Game :=
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
            realBody a b α' fun i => αs i
  let mid2 : Game :=
    (PMF.uniformOfFintype (ZMod p)).bind fun a =>
      (PMF.uniformOfFintype (ZMod p)).bind fun b =>
        (PMF.uniformOfFintype (ZMod p)).bind fun α' =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
            realBody a b α' fun i => αs i
  have h1 : Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      mid ≤ (Q : ℝ≥0) / 2 ^ n := by
    dsimp only [SignatureScheme.eufCmaGame, watersSignatureScheme, watersKeyGen, mid]
    unfold SignatureScheme.signingOracle
    simp only [ProbComp.eval_replicate_iid, pmf_norm]
    peel_binds a b α' αs
    have hpk := watersKeyPairOfExps_pk_eq P n d a b α' (List.ofFn αs)
    have husCast : ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) =
        List.ofFn fun i => (αs i : ZMod p) • g := by
      rw [List.map_ofFn]
      rfl
    have he := eufCmaRun_bank_le P description adversary machine cCoins degCoins Q n a b α'
      (List.ofFn αs) hrunCoins (by
        rw [hpk]
        exact hcoins _ _ _ _ (by simp))
    dsimp only [realBody, watersRealIdealRun]
    dsimp only [d, p, g] at hpk husCast
    rw [← husCast, ← hpk]
    exact he
  have h2 : Game.advantage mid mid2 ≤ 3 / 2 ^ n :=
    P.G₀.advantage_bind_sampleExp_triple_le n d fun a b α' =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
        realBody a b α' fun i => αs i
  have h3 : Game.advantage mid2
      (watersRealIdealGame P description machine cCoins degCoins n) ≤ (n : ℝ≥0) / 2 ^ n := by
    dsimp only [mid2, watersRealIdealGame]
    peel_binds a b α'
    rw [← PMF.iid_uniformOfFintype]
    exact P.G₀.advantage_bind_iid_sampleExp_le n d n (realBody a b α')
  game_trans using [h1, h2, h3]

/-! ### Hop 2: Abort-free counting, `IdenticalUntilBad` signing simulation, and CDH extraction -/

private noncomputable def WatersEmbed.simOracle {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {n K m : ℕ} (E : WatersEmbed P d n K m) (coins : List Bool) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun req q =>
    if req.2.length == n then
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun ρ =>
        (watersSimReplyWord P (E.caller coins []) req.2 ρ.val, req.2 :: q)
    else PMF.pure ([], q)

private noncomputable def WatersEmbed.simStep {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {n K m : ℕ} (E : WatersEmbed P d n K m) (coins : List Bool) (r : ℕ) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun req _ => PMF.pure (if req.2.length == n then
    watersSimReplyWord P (E.caller coins []) req.2 (r % P.G₀.order d) else [], ())

private noncomputable def WatersEmbed.simOracleNoLog {P : DecodablePairingGroupFamily}
    {d : P.G₀.Desc} {n K m : ℕ} (E : WatersEmbed P d n K m) (coins : List Bool) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun req u => ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val).bind
    fun r => E.simStep coins r req u

private theorem WatersEmbed.identicalUntilBad_sim_real {P : DecodablePairingGroupFamily}
    {d : P.G₀.Desc} {n K m : ℕ} (E : WatersEmbed P d n K m)
    (hOrd : K * m ≤ P.G₀.order d) (hnK : n < K) (coins : List Bool) :
    OracleComp.IdenticalUntilBad (E.simOracle coins)
      (watersRealOracle P d n E.α E.β E.uPrime E.us)
      (fun q => ∃ M ∈ q, watersF m E.k.val E.x'.val E.xsL M = 0) := by
  let p := P.G₀.order d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let shift (msg : List Bool) : ZMod p :=
    E.α * (watersF m E.k.val E.x'.val E.xsL msg : ZMod p)⁻¹
  refine
    { agree := fun req q _ ans q' hq' => ?_
      absorb_first := fun req q ⟨M, hM, hF⟩ _ hx => by
        dsimp only [WatersEmbed.simOracle] at hx
        split_ifs at hx <;> supp_cases hx
        · exact ⟨M, List.mem_cons_of_mem _ hM, hF⟩
        · exact ⟨M, hM, hF⟩
      absorb_second := fun req q ⟨M, hM, hF⟩ _ hx => by
        dsimp only [watersRealOracle] at hx
        split_ifs at hx <;> supp_cases hx
        · exact ⟨M, List.mem_cons_of_mem _ hM, hF⟩
        · exact ⟨M, hM, hF⟩ }
  by_cases hlen : req.2.length == n
  · by_cases hf : watersF m E.k.val E.x'.val E.xsL req.2 = 0
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => hq' ⟨req.2, by
            dsimp only [WatersEmbed.simOracle] at hm
            simp only [hlen, ↓reduceIte] at hm
            supp_cases hm
            exact List.mem_cons_self, hf⟩,
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hq' ⟨req.2, by
            dsimp only [watersRealOracle] at hm
            simp only [hlen, ↓reduceIte] at hm
            supp_cases hm
            exact List.mem_cons_self, hf⟩]
    · dsimp only [WatersEmbed.simOracle, watersRealOracle]
      simp only [hlen, ↓reduceIte, ← PMF.bind_pure_comp]
      exact congrArg (fun ν : PMF _ => ν (ans, q'))
        ((PMF.uniformOfFintype_bind_equiv (Equiv.addRight (shift req.2)) fun ρ =>
          PMF.pure (watersSimReplyWord P (E.caller coins []) req.2 ρ.val, req.2 :: q)).symm.trans
          (congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure <| Prod.ext
            (E.watersSimReplyWord_eq_realSig hOrd hnK coins [] req.2 hf r) rfl)))
  · simp only [WatersEmbed.simOracle, watersRealOracle, hlen, Bool.false_eq_true, ↓reduceIte]

private theorem WatersEmbed.goodRealRun_le_simNoLog {P : DecodablePairingGroupFamily}
    (description : ℕ → P.G₀.Desc) {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit) {n K m : ℕ}
    (E : WatersEmbed P (description n) n K m)
    (hOrd : K * m ≤ P.G₀.order (description n)) (hnK : n < K) (coins : List Bool) :
    let prog := (Decoder.bits.pair Decoder.bits).decode <$> watersRunCoins machine n E.pkWord coins
    (ProbOracleComp.runWith (watersRealOracle P (description n) n E.α E.β E.uPrime E.us) prog
      []).bind
      (fun pair => PMF.pure (watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord pair))
      true ≤
      ((ProbOracleComp.runWith (E.simOracleNoLog coins) prog ()).map Prod.fst).bind (fun res =>
        PMF.pure (watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord
          ⟨res, []⟩)) true := by
  intro prog
  have hlog : (ProbOracleComp.runWith (E.simOracle coins) prog []).map Prod.fst =
      (ProbOracleComp.runWith (E.simOracleNoLog coins) prog ()).map Prod.fst := by
    have : NeZero (P.G₀.order (description n)) := ⟨(P.G₀.prime_order _).pos.ne'⟩
    have hst := ProbOracleComp.runWith_map_state (E.simOracle coins) (E.simOracleNoLog coins)
      (fun _ => ()) (fun req q => by
        dsimp only [WatersEmbed.simOracle, WatersEmbed.simOracleNoLog, WatersEmbed.simStep]
        split_ifs
        · simp only [pmf_norm, ← PMF.bind_pure_comp]
          refine congrArg (PMF.bind _) (funext fun ρ => ?_)
          simp only [Nat.mod_eq_of_lt (ZMod.val_lt ρ)]
        · simp only [pmf_norm, PMF.bind_const]) prog []
    rw [← hst, PMF.map_comp]
    rfl
  rw [← hlog]
  simp only [pmf_norm, PMF.bind_apply]
  refine tsum_le_tsum fun pair => ?_
  rcases pair with ⟨⟨msg, sig⟩, queried⟩
  by_cases hcond : watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord
      ⟨(msg, sig), queried⟩ = true
  · obtain ⟨⟨⟨hlen, _⟩, hver⟩, hf0, hfnz⟩ :
        ((msg.length = n ∧ ¬queried.contains msg = true) ∧
          watersVerify P description E.pkWord msg sig = true) ∧
        watersF m E.k.val E.x'.val E.xsL msg = 0 ∧
        ∀ M ∈ queried, watersF m E.k.val E.x'.val E.xsL M ≠ 0 := by
      simpa [watersGoodWin, watersWinPred, Bool.and_eq_true] using hcond
    have hcond2 : watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord
        ⟨(msg, sig), []⟩ = true := by
      simp [watersGoodWin, watersWinPred, hlen, hver, hf0]
    have hEq := ProbOracleComp.IdenticalUntilBad.run_apply
      ((E.identicalUntilBad_sim_real hOrd hnK coins).sumHandler_lift_left ProbComp.unifOracle)
      prog [] (msg, sig) queried fun ⟨M, hM, hF⟩ => hfnz M hM hF
    rw [hcond, hcond2, hEq]
  · rw [Bool.eq_false_iff.mpr hcond, PMF.pure_apply]
    simp

private theorem WatersEmbed.simNoLog_le_cdhFinish {P : DecodablePairingGroupFamily}
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    {n Q K m : ℕ} (E : WatersEmbed P (description n) n K m)
    (coins : List Bool) (hcoins : coins.length ≤ Q) :
    let d := description n
    let prog := (Decoder.bits.pair Decoder.bits).decode <$> watersRunCoins machine n E.pkWord coins
    ((ProbOracleComp.runWith (E.simOracleNoLog coins) prog ()).map Prod.fst).bind (fun res =>
      PMF.pure (watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord ⟨res, []⟩)) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
        (ProbComp.eval (watersSimReplay P machine
          (E.caller coins (List.ofFn fun i => (bank i).val)))).map fun res =>
          decide (watersCDHWordFinish P d E.params res.1 =
            P.G₀.encode d ((E.α * E.β) • P.G₀.generator d))) true := by
  intro d prog
  let p := P.G₀.order d
  let runM := watersRunCoins machine n E.pkWord coins
  let src : PMF ℕ := (PMF.uniformOfFintype (ZMod p)).map ZMod.val
  have hpre := congrArg (PMF.map Prod.fst)
    ((isCostBounded_runCoins_word machine n E.pkWord coins hcoins).run_interpret_presample
      src 0 (E.simStep coins) ())
  simp_rw [← ProbOracleComp.runWith_eq_run_interpret] at hpre
  have hdrop (tape : List ℕ) :
      (ProbOracleComp.runWith (OracleComp.withSampleList 0 (E.simStep coins)) runM
        ((), tape)).map Prod.fst =
        (ProbComp.eval (watersSimReplay P machine (E.caller coins tape))).map Prod.fst := by
    dsimp only [watersSimReplay]
    rw [ProbOracleComp.eval_runState]
    have hst := ProbOracleComp.runWith_map_state
      (fun req s => ProbComp.eval (pure (watersSimWordStep P (E.caller coins tape) req s)))
      (OracleComp.withSampleList 0 (E.simStep coins)) (fun l => ((), l))
      (fun req s => by
        dsimp only [OracleComp.withSampleList, WatersEmbed.simStep, watersSimWordStep]
        rw [show (E.caller coins tape).secParam = n from rfl,
          show (E.caller coins tape).groupParameters = d from rfl]
        simp only [ProbComp.eval_pure, pmf_norm]
        split_ifs
        · exact congrArg (fun w => PMF.pure (w, (), s.tail))
            (watersSimReplyWord_bank_irrel P (E.caller coins []) tape req.2 _)
        · rfl) runM tape
    rw [← hst, PMF.map_comp]
    rfl
  have hlhs : ((ProbOracleComp.runWith (E.simOracleNoLog coins) prog ()).map Prod.fst) =
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        ((ProbComp.eval (watersSimReplay P machine
          (E.caller coins (List.ofFn fun i => (bank i).val)))).map Prod.fst).map
          (Decoder.bits.pair Decoder.bits).decode := by
    have hprog : (ProbOracleComp.runWith (E.simOracleNoLog coins) prog ()).map Prod.fst =
        ((ProbOracleComp.runWith (E.simOracleNoLog coins) runM ()).map Prod.fst).map
          (Decoder.bits.pair Decoder.bits).decode := by
      simp only [prog, runWith_norm, pmf_norm]
      rfl
    rw [hprog,
      show E.simOracleNoLog coins = fun req u => src.bind fun r => E.simStep coins r req u from rfl,
      ← hpre]
    simp only [src, PMF.iid_map, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun bank => ?_)
    rw [← hdrop]
    simp only [pmf_norm]
    rfl
  rw [hlhs, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun bank _ => ?_
  simp only [← PMF.bind_pure_comp, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  rcases hdec : (Decoder.bits.pair Decoder.bits).decode res.1 with ⟨msg, sig⟩
  by_cases hw : watersGoodWin P description n m E.k.val E.x'.val E.xsL E.pkWord
      ⟨(msg, sig), []⟩ = true
  · obtain ⟨⟨_, hver⟩, hf0⟩ :
        (msg.length = n ∧ watersVerify P description E.pkWord msg sig = true) ∧
        watersF m E.k.val E.x'.val E.xsL msg = 0 := by
      simpa [watersGoodWin, watersWinPred, Bool.and_eq_true] using hw
    have hex := E.watersCDHWordFinish_eq_cdh hSym description msg sig res.1 hdec hf0 hver
    rw [hw, decide_eq_true hex]
  · rw [Bool.eq_false_iff.mpr hw, PMF.pure_apply]
    simp

private theorem WatersEmbed.realIdealShift_le_cdhTail {P : DecodablePairingGroupFamily}
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    {cCoins degCoins Q n : ℕ}
    (E : WatersEmbed P (description n) n (Probability.dyadicSize n)
      (Probability.dyadicSize (2 * Q)))
    (hcoinsLen : watersCoinsLen cCoins degCoins n E.pkWord ≤ Q)
    (hOrd : Probability.dyadicSize n * Probability.dyadicSize (2 * Q) ≤
      P.G₀.order (description n)) :
    let d := description n
    let p := P.G₀.order d
    (watersRealIdealRun P description machine cCoins degCoins n E.α E.β E.uPrimeExp E.usExp |>.bind
      fun out => PMF.pure (watersGoodWin P description n (Probability.dyadicSize (2 * Q))
        E.k.val E.x'.val E.xsL E.pkWord out)) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        watersCDHWordTailGame P machine cCoins degCoins n d E.α E.β E.params
          (List.ofFn fun i => (bank i).val)) true := by
  intro d p
  have hfin : (BitString.uniformList (watersCoinsLen cCoins degCoins n E.pkWord)).bind
        (fun coins => (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
          (ProbComp.eval (watersSimReplay P machine
            (E.caller coins (List.ofFn fun i => (bank i).val)))).map fun res =>
            decide (watersCDHWordFinish P d E.params res.1 =
              P.G₀.encode d ((E.α * E.β) • P.G₀.generator d))) =
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        watersCDHWordTailGame P machine cCoins degCoins n d E.α E.β E.params
          (List.ofFn fun i => (bank i).val) := by
    pmf_swap with bank
    dsimp only [watersCDHWordTailGame, watersCDHWordTail]
    rw [E.watersSimPKWord_eq]
    simp only [BitString.eval_sampleList, pmf_norm]
    rfl
  rw [← hfin]
  dsimp only [watersRealIdealRun]
  rw [PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun coins hcs =>
    (E.goodRealRun_le_simNoLog description machine hOrd (Probability.lt_dyadicSize _) coins).trans
    (E.simNoLog_le_cdhFinish hSym description machine coins
      ((BitString.mem_support_uniformList_iff.mp hcs).le.trans hcoinsLen))

private theorem realIdealInner_le_goodSum (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n : ℕ)
    (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n)))
    (hcoinsLen : watersCoinsLen cCoins degCoins n
      (watersPKOf P (description n) n α β (γ • P.G₀.generator (description n))
        (List.ofFn fun i => γs i • P.G₀.generator (description n))) ≤ Q) :
    let d := description n
    let g := P.G₀.generator d
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    let pkWord := watersPKOf P d n α β (γ • g) (List.ofFn fun i => γs i • g)
    ((watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
      fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin K)).bind fun k =>
          (PMF.uniformOfFintype (Fin m)).bind fun x' =>
            (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
              (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
                fun out => PMF.pure (watersGoodWin P description n m k.val x'.val
                  (List.ofFn fun i => (xs i).val) pkWord out)) true := by
  intro d g K m pkWord
  let p := P.G₀.order d
  let prog (coins : List Bool) := (Decoder.bits.pair Decoder.bits).decode <$>
    watersRunCoins machine n pkWord coins
  refine pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞)
    (PMF.uniformOfFintype (Fin K)) (PMF.uniformOfFintype (Fin m))
    (PMF.uniformOfFintype (Fin n → Fin m))
    (watersRealIdealRun P description machine cCoins degCoins n α β γ γs) _ _ fun out hsup => ?_
  rcases out with ⟨⟨msg, sig⟩, queried⟩
  by_cases hwin : watersWinPred P description n pkWord ⟨(msg, sig), queried⟩ = true
  · dsimp only [watersRealIdealRun] at hsup
    rw [PMF.mem_support_bind_iff] at hsup
    rcases hsup with ⟨coins, hcs, hsup⟩
    have hcost : (prog coins).IsQueryBounded Q :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_runCoins_word machine n pkWord coins
          ((BitString.mem_support_uniformList_iff.mp hcs).le.trans hcoinsLen))
    let ansLaw (M : List Bool) : PMF (List Bool) :=
      (PMF.uniformOfFintype (ZMod p)).map
        (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) M)
    have hoRealEq : watersRealOracle P (description n) n α β (γ • P.G₀.generator (description n))
        (List.ofFn fun i => γs i • P.G₀.generator (description n)) =
        fun req q => if req.2.length == n then
          (ansLaw req.2).map fun ans => (ans, req.2 :: q) else PMF.pure ([], q) := by
      funext req q
      dsimp only [watersRealOracle, ansLaw, d, g]
      split_ifs <;> simp only [pmf_norm]
      rfl
    rw [hoRealEq] at hsup
    have hprops := runWith_realOnline_props n ansLaw (prog coins) hcost hsup
    obtain ⟨⟨hlen, hnot⟩, _⟩ : (msg.length = n ∧ ¬queried.contains msg = true) ∧
        watersVerify P description pkWord msg sig = true := by
      simpa [watersWinPred, Bool.and_eq_true] using hwin
    have hinv := inv_le_prob_watersGood (n := n) (K := K) (m := m)
      (Probability.lt_dyadicSize _) hlen hprops.1
      (by simpa [List.contains_iff_mem] using hnot)
      ((Nat.mul_le_mul_left 2 hprops.2).trans (Probability.lt_dyadicSize _).le)
    have hpos2Km : (0 : ℝ) < 2 * K * m := by
      have := Probability.dyadicSize_pos (2 * Q)
      have := lt_of_le_of_lt (Nat.zero_le n) (Probability.lt_dyadicSize n)
      positivity
    simp only [watersGoodWin, hwin, Bool.true_and, PMF.pure_apply, ↓reduceIte]
    ennreal_to_real
    simpa [mul_assoc] using (div_le_iff₀' hpos2Km).mp hinv
  · simp [hwin]

/-- **Hop 2:** `watersRealIdealGame` success probability is bounded by `2 * K * m` times that of
`watersSimNoLogGame` whenever `K * m ≤ P.G₀.order (description n)`. -/
theorem realIdeal_le_simIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n : ℕ)
    (hcoins : ∀ g₁ g₂ u' (us : List (P.G₀.Carrier (description n))), us.length = n →
      watersCoinsLen cCoins degCoins n (encWatersPK ⟨n, P.G₀.encode (description n) g₁,
        P.G₀.encode (description n) g₂, P.G₀.encode (description n) u',
        us.map (P.G₀.encode (description n))⟩) ≤ Q)
    (hOrd : Probability.dyadicSize n * Probability.dyadicSize (2 * Q) ≤
      P.G₀.order (description n)) :
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) ≤
      2 * (K : ℝ) * m *
        (Game.succProbability
          (watersSimNoLogGame P description machine cCoins degCoins Q n) : ℝ) := by
  intro K m
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have henn : watersRealIdealGame P description machine cCoins degCoins n true ≤
      (2 * K * m : ℝ≥0∞) * watersSimNoLogGame P description machine cCoins degCoins Q n true := by
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun α _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun β _ => ?_
    refine (pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞) _ _ _ (PMF.uniformOfFintype (ZMod p)) _ _
      fun γ _ => pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞) _ _ _
        (PMF.uniformOfFintype (Fin n → ZMod p)) _ _ fun γs _ =>
          realIdealInner_le_goodSum P description machine cCoins degCoins Q n α β γ γs
            (hcoins _ _ _ _ (by simp))).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine PMF.bind_apply_mono_on_support _ _ fun k _ =>
      PMF.bind_apply_mono_on_support _ _ fun x' _ =>
        PMF.bind_apply_mono_on_support _ _ fun xs _ => ?_
    rw [← PMF.uniformOfFintype_bind_equiv
      (Equiv.addRight (β * ((x' : ZMod p) - (k : ZMod p) * m)))]
    refine PMF.bind_apply_mono_on_support _ _ fun y' _ => ?_
    rw [← PMF.uniformOfFintype_bind_equiv
      (Equiv.piCongrRight fun i => Equiv.addRight (β * ((xs i).val : ZMod p))),
      ← PMF.iid_uniformOfFintype n]
    refine PMF.bind_apply_mono_on_support _ _ fun ys _ => ?_
    let E : WatersEmbed P d n K m := ⟨α, β, k, x', xs, y', ys⟩
    exact E.realIdealShift_le_cdhTail hSym description machine
      (hcoins _ _ _ _ E.length_us) hOrd
  rw [Game.coe_succProbability, Game.coe_succProbability]
  ennreal_to_real at henn
  simpa only [mul_assoc] using henn

/-! ### Hop 3: Replacing exact uniform simulator draws by `sampleExp` draws -/

/-- **Hop 3:** replacing the exact uniform `(y', ys, bank)` draws inside `watersSimNoLogGame` by
`sampleExp` draws incurs `Game.advantage` at most `(1 + n + Q) / 2 ^ n`. -/
theorem simIdealInner_le_cdhWord (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n : ℕ) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize (2 * Q)))
    (xs : Fin n → Fin (Probability.dyadicSize (2 * Q))) :
    let d := description n
    let p := P.G₀.order d
    let m := Probability.dyadicSize (2 * Q)
    let xsL := List.ofFn fun i => (xs i).val
    Game.advantage
      ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
            watersCDHWordTailGame P machine cCoins degCoins n d α β
              ⟨k.val, m, x'.val, xsL, y'.val, List.ofFn fun i => (ys i).val⟩
              (List.ofFn fun i => (bank i).val))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            watersCDHWordTailGame P machine cCoins degCoins n d α β
              ⟨k.val, m, x'.val, xsL, y', List.ofFn ys⟩ (List.ofFn bank)) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro d p m xsL
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let tail : ZMod p × (Fin n → ZMod p) × (Fin Q → ZMod p) → Game := fun (y', ys, bank) =>
    watersCDHWordTailGame P machine cCoins degCoins n d α β
      ⟨k.val, m, x'.val, xsL, y'.val, List.ofFn fun i => (ys i).val⟩
      (List.ofFn fun i => (bank i).val)
  have hcast :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            watersCDHWordTailGame P machine cCoins degCoins n d α β
              ⟨k.val, m, x'.val, xsL, y', List.ofFn ys⟩ (List.ofFn bank)) =
      (((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)).bind fun y' =>
        (PMF.iid ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)) n).bind
          fun ys =>
            (PMF.iid ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)) Q).map
              fun bank => (y', ys, bank)).bind tail := by
    simp only [PMF.iid_map, pmf_norm]
    peel_binds y' ys bank
    have hv {a} (ha : a ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support) : (a : ZMod p).val = a :=
      ZMod.val_natCast_of_lt (P.G₀.lt_order_of_mem_support_sampleExp ha)
    have hys : (fun i => (ys i : ZMod p).val) = ys :=
      funext fun i => hv ((PMF.mem_support_iid_iff _ _).mp ys_mem i)
    have hbank : (fun i => (bank i : ZMod p).val) = bank :=
      funext fun i => hv ((PMF.mem_support_iid_iff _ _).mp bank_mem i)
    simp only [tail, hv y'_mem, hys, hbank]
  have hclose := (P.G₀.closeTo_uniform_sampleExp n d).bind fun y' _ =>
    ((P.G₀.closeTo_uniform_sampleExp n d).iid n).bind fun ys _ =>
      ((P.G₀.closeTo_uniform_sampleExp n d).iid Q).map fun bank => (y', ys, bank)
  have herr : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((n : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      (Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) = (((1 + n + Q : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast n, ← ENNReal.coe_natCast Q, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj]
    simp only [mul_one_div, add_div, add_assoc]
  have hlhs : ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).map fun bank => (y', ys, bank)).bind tail =
      (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank => tail (y', ys, bank) := by
    simp only [pmf_norm]
  rw [← hlhs, hcast]
  exact Game.advantage_bind_le_of_closeTo (herr ▸ hclose) tail

end Cslib.Crypto.Waters
