/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.ForkPass
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive EUF-ID-CMA security of RSA Shamir IBS

This module formalizes the adaptive EUF-ID-CMA random-oracle security game for word-level RSA
Shamir identity-based signatures (`ShamirIBS.EUFIDCMA`) and reduces it to `RSAUnitOneWay`
(`RSAUnitOneWay.shamirIBSEufIdCma`) and `RSAOneWay` (`RSAOneWay.shamirIBSEufIdCma`).

* **Game & notion (`realShamirOracle`, `shamirIBSEufIdCmaGame`, `EUFIDCMA`):** the forger gets
  `(1ⁿ, (N, e))` and adaptive oracle access to `hashId` (`H₁`), `hashMsg` (`H₂`), `extract`, and
  `sign`, winning when it outputs a fresh valid forgery `(id, msg, sig)` with `id` unextracted and
  `(id, msg)` unsigned.
* **Reduction (`shamirToRSAInverter`, `isPPT_shamirToRSAInverter`):** explicit strict-PPT RSA
  unit inverter built from `shamirForkPass`, `ProbComp.sampleDyadicIndex`, `sampleNonceWord`, and
  `forkExtractKeyWord`.
* **Security proof (`succProbability_shamirIBSEufIdCma_le`, `RSAUnitOneWay.shamirIBSEufIdCma`,
  `RSAOneWay.shamirIBSEufIdCma`):** replaces `sampleNonceWord` by uniform `(ZMod N)ˣ` nonces,
  commutes lazy `H₁` touches on `hashMsg`, programs `sign` queries via
  `Programming.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two`, applies
  witness-indistinguishable signing (`pmf_simSignCoreWord_eq_signCoreWord`), presamples unit slots
  and signing banks, guesses the target identity slot, embeds the RSA challenge `y`, invokes the
  general forking lemma [PointchevalStern2000], and extracts the RSA root.
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM RandomOracle
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Adaptive EUF-ID-CMA game and assumption -/

/-- Mutable oracle state for the real adaptive Shamir IBS EUF-ID-CMA game. -/
structure ShamirOracleState (N : ℕ) where
  /-- `H₁` cache mapping identity bitstrings to `(ZMod N)ˣ` elements. -/
  h1Table : List (List Bool × (ZMod N)ˣ)
  /-- `H₂` cache mapping encoded `(id, t, msg)` triples to challenge bitstrings. -/
  h2Table : List (List Bool × List Bool)
  /-- Identities queried to the `extract` oracle. -/
  extractLog : List (List Bool)
  /-- `(id, msg)` pairs queried to the `sign` oracle. -/
  signLog : List (List Bool × List Bool)

/-- Query the `H₁` lazy random oracle mapping `id` to a uniform unit modulo `N`. -/
@[expose] noncomputable def realH1Query (N : ℕ) [NeZero N] (id : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) : PMF ((ZMod N)ˣ × List (List Bool × (ZMod N)ˣ)) :=
  memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) id h1

/-- Query the `H₂` lazy random oracle mapping `pt` to a uniform `w`-bit word. -/
@[expose] noncomputable def realH2Query (w : ℕ) (pt : List Bool)
    (h2 : List (List Bool × List Bool)) : PMF (List Bool × List (List Bool × List Bool)) :=
  memoize (fun _ => BitString.uniformList w) pt h2

/-- Real 4-channel oracle for the adaptive EUF-ID-CMA game of RSA Shamir IBS. -/
@[expose] noncomputable def realShamirOracle (n w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat u), { st with h1Table := h1' })
    | .hashMsg => do
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h2Table := h2' })
    | .extract => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      return (encNat sk, { st with h1Table := h1', extractLog := req.2 :: st.extractLog })
    | .sign => do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      let r ← ProbComp.eval (sampleNonceWord n desc.modulus)
      let t := commitWord desc.modulus desc.e r
      let pt := hashPoint im.1 t im.2
      let (chBits, h2') ← realH2Query w pt st.h2Table
      let sig := signCoreWord desc.modulus desc.e sk r (challengeVal chBits)
      return (sig, { st with h1Table := h1', h2Table := h2', signLog := im :: st.signLog })

/-- Final verification check in `shamirIBSEufIdCmaGame`. -/
@[expose] noncomputable def shamirFinishCheck (w : ℕ) (desc : RSADesc) :
    List Bool × List Bool × List Bool → ShamirOracleState desc.modulus → Game
  | (id, msg, sig), st => do
    let (u, _) ← realH1Query desc.modulus id st.h1Table
    let t := (decodeSig sig).1
    let pt := hashPoint id t msg
    let (chBits, _) ← realH2Query w pt st.h2Table
    return verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal chBits) sig &&
      !(st.extractLog.contains id) && !(st.signLog.contains (id, msg))

/-- Adaptive EUF-ID-CMA security game for word-level RSA Shamir IBS (`ShamirIBS`). -/
@[expose] noncomputable def shamirIBSEufIdCmaGame (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (n : ℕ) : Game := do
  let desc ← gen n
  let (out, st) ← ProbOracleComp.runWith (realShamirOracle n (challengeWidth n) desc)
    (program n (encRSAPublicKey desc.publicKey)) ⟨[], [], [], []⟩
  shamirFinishCheck (challengeWidth n) desc out st

/-- Adaptive chosen-identity chosen-message security (`EUF-ID-CMA`) in the random oracle model
for word-level RSA Shamir identity-based signatures (`ShamirIBS`). An oracle PPT forger
receives `(1ⁿ, (N, e))` with adaptive access to `hashId` (`H₁`), `hashMsg` (`H₂`),
`extract` (identity secret-key derivation), and `sign`, and must output `(id, msg, sig)`
verifying against `H₁(id)` and `H₂(id, t, msg)` without querying `extract(id)` or
`sign(id, msg)`.

Formalization note (novel to this library): this concrete word-level adaptive EUF-ID-CMA game for
RSA Shamir IBS follows Shamir (CRYPTO 1984) and the Bellare–Namprempre–Neven (J. Cryptology 2009)
identity-based framework combined with the forking lemma [PointchevalStern2000], and is reduced
to `RSAUnitOneWay` in `RSAUnitOneWay.shamirIBSEufIdCma`. See
`CslibFrontierTests.Crypto.ShamirIBSSecurity` for non-vacuity. -/
@[expose] def EUFIDCMA (gen : RSAGen) (challengeWidth : ℕ → ℕ) : Prop :=
  ∀ program : ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool),
    IsOraclePPT encShamirForgery program →
    Negligible fun n => Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n)

/-! ### RSA unit-inversion reduction and strict-PPT certificate -/

/-- Extract and unblind the candidate `e`-th root from two passes of `shamirForkPass`. -/
private def shamirForkExtractOut (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (first second : ShamirForkResult) : ℕ :=
  if (0 < first.forkTag) && (first.forkTag == second.forkTag) &&
      (challengeVal first.challenge != challengeVal second.challenge) &&
      (first.slot == banks.targetIdx) && (second.slot == banks.targetIdx) then
    let t := (decodeSig first.sig).1
    let s₁ := (decodeSig first.sig).2
    let s₂ := (decodeSig second.sig).2
    let sk := forkExtractKeyWord pk.N pk.e
      (challengeVal first.challenge) (challengeVal second.challenge) t s₁ s₂
    let u := banks.uSlots.getD banks.targetIdx 1
    (sk * BinaryGcd.modInv u pk.N) % pk.N
  else 0

@[fun_prop]
private theorem computableInPolyTime_shamirForkExtractOut :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) × (ShamirForkResult × ShamirForkResult) =>
        shamirForkExtractOut x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd encShamirForkResult encShamirForkResult))
      encNat := by
  have _ := @ComputableInPolyTime.binary_modInv'
  realize_ppt [shamirForkExtractOut, bne]

/-- Sample the replay coin tape, target slot, unit slots, signing banks, and both `H₂` answer
banks for one execution of the RSA unit-inversion reduction. -/
private noncomputable def shamirSampleBanks (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ)
    (x : RSAInput) : ProbComp (ShamirForkPassInput × List (List Bool)) := do
  let budget := savedCoinBudget c d keyC keyD x.secParam
  let w := challengeWidth x.secParam
  let tape ← BitString.sampleList budget
  let targetIdx ← ProbComp.sampleDyadicIndex (budget + 1)
  let uSlots ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signNonces ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signChals ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let banks : ShamirForkBanks :=
    ⟨x.challenge.val, targetIdx, uSlots, signNonces, signChals, answers⟩
  return (⟨x.secParam, x.publicKey, tape, banks⟩, answers')

/-- Run the two passes of `shamirForkPass` on spliced `H₂` answer banks and extract modulo `N`. -/
private noncomputable def shamirRunFork {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (p : ShamirForkPassInput × List (List Bool)) : ProbComp ℕ := do
  let first ← shamirForkPass machine c d keyC keyD p.1
  let b1 := p.1.banks
  let b2 : ShamirForkBanks := ⟨b1.y, b1.targetIdx, b1.uSlots, b1.signNonces, b1.signChals,
    b1.answers.take (first.forkTag - 1) ++ p.2.drop (first.forkTag - 1)⟩
  let second ← shamirForkPass machine c d keyC keyD ⟨p.1.secParam, p.1.publicKey, p.1.tape, b2⟩
  return shamirForkExtractOut p.1.publicKey b1 first second % p.1.publicKey.N

/-- Strict-PPT RSA unit-inversion reduction from a Shamir IBS word forger. -/
noncomputable def shamirToRSAInverter {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ) : RSAInverter :=
  fun n pk y => do
    let pair ← shamirSampleBanks c d keyC keyD challengeWidth ⟨n, pk, y⟩
    let out ← shamirRunFork machine c d keyC keyD pair
    return ⟨out % pk.N, Nat.mod_lt _ y.pos⟩

/-- Strict-PPT certificate for `shamirSampleBanks`. -/
private theorem isPPTOn_shamirSampleBanks (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    IsPPTOn encRSAInput (encProd encShamirForkPassInput (encList encBits))
      (shamirSampleBanks c d keyC keyD challengeWidth) := by
  have _ := @ComputableInPolyTime.sampleList
  have _ := @isPPTOn_sampleDyadicIndex
  realize_ppt [shamirSampleBanks]

/-- Strict-PPT certificate for `shamirRunFork`. -/
private theorem isPPTOn_shamirRunFork {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encShamirForkPassInput (encList encBits)) encNat
      (shamirRunFork machine c d keyC keyD) := by
  have _ := isPPTOn_shamirForkPass machine c d keyC keyD
  realize_ppt [shamirRunFork]

/-- **Strict-PPT witness for `shamirToRSAInverter`.** -/
theorem isPPT_shamirToRSAInverter {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    (shamirToRSAInverter machine c d keyC keyD challengeWidth).IsPPT := by
  have hcomb : IsPPTOn encRSAInput encNat (fun x => do
      let pair ← shamirSampleBanks c d keyC keyD challengeWidth x
      shamirRunFork machine c d keyC keyD pair) :=
    (isPPTOn_shamirSampleBanks c d keyC keyD hwidth).bind
      (isPPTOn_shamirRunFork machine c d keyC keyD)
  have hsupp : ∀ (x : RSAInput) (p : ShamirForkPassInput × List (List Bool)),
      (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p ≠ 0 →
        p.1.publicKey = x.publicKey := by
    intro x p hp
    have hmem : p ∈ (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)).support :=
      hp
    dsimp only [shamirSampleBanks] at hmem
    supp_cases hmem
    rfl
  refine hcomb.congr fun x => PMF.ext fun z => ?_
  simp only [shamirToRSAInverter, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind,
    shamirRunFork, bind_pure_comp, PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p = 0
  · simp [hp]
  · have hpk : p.1.publicKey = x.publicKey := hsupp x p hp
    simp only [PMF.map_comp, Function.comp_def, ← hpk, Nat.mod_mod]

/-! ### Helper lemmas: `H₁` lookup equivalence and pre-touch commutation -/

private def h1LookupEqv {N : ℕ} (a b : List (List Bool × (ZMod N)ˣ)) : Prop :=
  ∀ x, a.lookup x = b.lookup x

private theorem h1LookupEqv_cons {N : ℕ} {a b : List (List Bool × (ZMod N)ˣ)}
    (hab : h1LookupEqv a b) (k : List Bool) (v : (ZMod N)ˣ) :
    h1LookupEqv ((k, v) :: a) ((k, v) :: b) := fun x => by
  simp only [List.lookup_cons]
  cases x == k <;> simp [hab x]

private theorem h1LookupEqv_swap {N : ℕ} (c : List (List Bool × (ZMod N)ˣ))
    {k k' : List Bool} (hne : k ≠ k') (w v : (ZMod N)ˣ) :
    h1LookupEqv ((k', v) :: (k, w) :: c) ((k, w) :: (k', v) :: c) := fun x => by
  simp only [List.lookup_cons]
  by_cases hx1 : x == k'
  · have hx2 : (x == k) = false := beq_false_of_ne fun h => hne (beq_iff_eq.mp hx1 ▸ h).symm
    simp [hx1, hx2]
  · simp [hx1]

private noncomputable def touchH1 (N : ℕ) [NeZero N] (k : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) : PMF (List (List Bool × (ZMod N)ˣ)) :=
  (realH1Query N k h1).map Prod.snd

private theorem memoize_congr_h1 {N : ℕ} [NeZero N] {k : List Bool}
    {a b : List (List Bool × (ZMod N)ˣ)} (hab : h1LookupEqv a b)
    {β : Type} (f : (ZMod N)ˣ → List (List Bool × (ZMod N)ˣ) → PMF β)
    (hf : ∀ u c₁ c₂, h1LookupEqv c₁ c₂ → f u c₁ = f u c₂) :
    (realH1Query N k a).bind (fun p => f p.1 p.2) =
      (realH1Query N k b).bind (fun p => f p.1 p.2) := by
  simp only [realH1Query, memoize]
  rw [hab k]
  cases hlk : b.lookup k with
  | some u =>
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]
    exact hf u a b hab
  | none =>
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    exact congrArg (Bind.bind _) (funext fun u => hf u ((k, u) :: a) ((k, u) :: b)
      (h1LookupEqv_cons hab k u))

private theorem shamirExec_congr_h1 {desc : RSADesc}
    (oracle : (req : ShamirOracleOp × List Bool) →
      StateT (ShamirOracleState desc.modulus) PMF (List Bool))
    (horacle : ∀ req st₁ st₂, h1LookupEqv st₁.h1Table st₂.h1Table →
      st₁.h2Table = st₂.h2Table → st₁.extractLog = st₂.extractLog →
      st₁.signLog = st₂.signLog → ∀ (g : List Bool → ShamirOracleState desc.modulus → PMF Bool),
      (∀ r s₁ s₂, h1LookupEqv s₁.h1Table s₂.h1Table → s₁.h2Table = s₂.h2Table →
        s₁.extractLog = s₂.extractLog → s₁.signLog = s₂.signLog → g r s₁ = g r s₂) →
      (oracle req st₁).bind (fun p => g p.1 p.2) = (oracle req st₂).bind (fun p => g p.1 p.2))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (fin : List Bool × List Bool × List Bool → ShamirOracleState desc.modulus → PMF Bool)
    (hfin : ∀ out st₁ st₂, h1LookupEqv st₁.h1Table st₂.h1Table → st₁.h2Table = st₂.h2Table →
      st₁.extractLog = st₂.extractLog → st₁.signLog = st₂.signLog → fin out st₁ = fin out st₂)
    {st₁ st₂ : ShamirOracleState desc.modulus} (h1 : h1LookupEqv st₁.h1Table st₂.h1Table)
    (h2 : st₁.h2Table = st₂.h2Table) (hx : st₁.extractLog = st₂.extractLog)
    (hs : st₁.signLog = st₂.signLog) :
    ((interpret oracle prog).run st₁).bind (fun p => fin p.1 p.2) =
      ((interpret oracle prog).run st₂).bind (fun p => fin p.1 p.2) := by
  induction prog using OracleComp.induction generalizing st₁ st₂ with
  | pure a => simp [hfin a st₁ st₂ h1 h2 hx hs]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    exact horacle req st₁ st₂ h1 h2 hx hs
      (fun r s => ((interpret oracle (cont r)).run s).bind fun p => fin p.1 p.2)
      (fun r s₁ s₂ hs1 hs2 hsx hss => ih r hs1 hs2 hsx hss)

private theorem touchH1_absorb {N : ℕ} [NeZero N] (k : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) :
    (touchH1 N k h1).bind (realH1Query N k) = realH1Query N k h1 := by
  have h := congrArg (PMF.map fun r => (r.1.2, r.2))
    (memoize_repeat (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k h1)
  simpa [touchH1, realH1Query, pmf_norm, Function.comp_def] using h

private theorem memoize_bind_some {N : ℕ} [NeZero N] {k : List Bool}
    {h1 : List (List Bool × (ZMod N)ˣ)} {w : (ZMod N)ˣ} {β : Type}
    (hk : h1.lookup k = some w) (F : (ZMod N)ˣ × List (List Bool × (ZMod N)ˣ) → PMF β) :
    (memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k h1).bind F = F (w, h1) := by
  rw [memoize_of_some _ _ _ _ hk]
  simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]

private theorem memoize_bind_none {N : ℕ} [NeZero N] {k : List Bool}
    {h1 : List (List Bool × (ZMod N)ˣ)} {β : Type}
    (hk : h1.lookup k = none) (F : (ZMod N)ˣ × List (List Bool × (ZMod N)ˣ) → PMF β) :
    (memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k h1).bind F =
      (PMF.uniformOfFintype (ZMod N)ˣ).bind fun w => F (w, (k, w) :: h1) := by
  rw [memoize_of_none _ _ _ hk]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

private theorem touchH1_comm_ne_none_none {N : ℕ} [NeZero N] {k k' : List Bool} (hne : k ≠ k')
    (h1 : List (List Bool × (ZMod N)ˣ)) {β : Type}
    (f : (ZMod N)ˣ → List (List Bool × (ZMod N)ˣ) → PMF β)
    (hf : ∀ u c₁ c₂, h1LookupEqv c₁ c₂ → f u c₁ = f u c₂)
    (hk : h1.lookup k = none) (hk' : h1.lookup k' = none) :
    ((memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k h1).bind fun q =>
        (memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k' q.2).bind fun p => f p.1 p.2) =
      ((memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k' h1).bind fun p =>
        (memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k p.2).bind fun q => f p.1 q.2) := by
  have hne1 : (k == k') = false := beq_false_of_ne hne
  have hne2 : (k' == k) = false := beq_false_of_ne hne.symm
  have hk'_after : ∀ w, ((k, w) :: h1).lookup k' = none := fun _ => by
    simp [List.lookup_cons, hne2, hk']
  have hk_after : ∀ v, ((k', v) :: h1).lookup k = none := fun _ => by
    simp [List.lookup_cons, hne1, hk]
  rw [memoize_bind_none hk, memoize_bind_none hk']
  simp_rw [memoize_bind_none (hk'_after _), memoize_bind_none (hk_after _)]
  have hlhs : ((PMF.uniformOfFintype (ZMod N)ˣ).bind fun w =>
      (PMF.uniformOfFintype (ZMod N)ˣ).bind fun v => f v ((k', v) :: (k, w) :: h1)) =
      (PMF.uniformOfFintype (ZMod N)ˣ).bind fun w =>
        (PMF.uniformOfFintype (ZMod N)ˣ).bind fun v => f v ((k, w) :: (k', v) :: h1) :=
    congrArg (PMF.bind _) (funext fun w => congrArg (PMF.bind _) (funext fun v =>
      hf v _ _ (h1LookupEqv_swap h1 hne w v)))
  rw [hlhs]
  pmf_swap

private theorem touchH1_comm_ne {N : ℕ} [NeZero N] {k k' : List Bool} (hne : k ≠ k')
    (h1 : List (List Bool × (ZMod N)ˣ)) {β : Type}
    (f : (ZMod N)ˣ → List (List Bool × (ZMod N)ˣ) → PMF β)
    (hf : ∀ u c₁ c₂, h1LookupEqv c₁ c₂ → f u c₁ = f u c₂) :
    (touchH1 N k h1).bind (fun h1' => (realH1Query N k' h1').bind fun p => f p.1 p.2) =
      (realH1Query N k' h1).bind fun p => (touchH1 N k p.2).bind fun h1' => f p.1 h1' := by
  simp only [touchH1, realH1Query, PMF.bind_map, Function.comp_def]
  have hne1 : (k == k') = false := beq_false_of_ne hne
  have hne2 : (k' == k) = false := beq_false_of_ne hne.symm
  cases hk : h1.lookup k with
  | some w =>
    cases hk' : h1.lookup k' with
    | some v =>
      rw [memoize_bind_some hk]
      dsimp only
      rw [memoize_bind_some hk', memoize_bind_some hk']
      dsimp only
      rw [memoize_bind_some hk]
    | none =>
      rw [memoize_bind_some hk, memoize_bind_none hk', memoize_bind_none hk']
      refine congrArg (PMF.bind _) (funext fun v => ?_)
      dsimp only
      rw [memoize_bind_some (w := w) (by simp [List.lookup_cons, hne1, hk])]
  | none =>
    cases hk' : h1.lookup k' with
    | some v =>
      rw [memoize_bind_none hk, memoize_bind_some hk']
      dsimp only
      refine (congrArg (PMF.bind _) (funext fun w => ?_)).trans (memoize_bind_none hk _).symm
      dsimp only
      rw [memoize_bind_some (w := v) (by simp [List.lookup_cons, hne2, hk'])]
    | none => exact touchH1_comm_ne_none_none hne h1 f hf hk hk'

/-! ### Game hops 1–3: uniform nonces, `H₁` pre-touches, and `H₂` programming -/

private noncomputable def uniformSignOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat u), { st with h1Table := h1' })
    | .hashMsg => do
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h2Table := h2' })
    | .extract => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      return (encNat sk, { st with h1Table := h1', extractLog := req.2 :: st.extractLog })
    | .sign => do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      let r ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
      let t := commitWord desc.modulus desc.e (zmodUnitToNat r)
      let pt := hashPoint im.1 t im.2
      let (chBits, h2') ← realH2Query w pt st.h2Table
      let sig := signCoreWord desc.modulus desc.e sk (zmodUnitToNat r) (challengeVal chBits)
      return (sig, { st with h1Table := h1', h2Table := h2', signLog := im :: st.signLog })

private noncomputable def touchSignOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    if req.1 = .hashMsg then do
      let h1' ← touchH1 desc.modulus (idOfHashPoint req.2) st.h1Table
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h1Table := h1', h2Table := h2' })
    else uniformSignOracle w desc req st

private theorem shamirFinishCheck_congr_h1 {w : ℕ} {desc : RSADesc}
    (out : List Bool × List Bool × List Bool) {st₁ st₂ : ShamirOracleState desc.modulus}
    (h1 : h1LookupEqv st₁.h1Table st₂.h1Table) (h2 : st₁.h2Table = st₂.h2Table)
    (hx : st₁.extractLog = st₂.extractLog) (hs : st₁.signLog = st₂.signLog) :
    shamirFinishCheck w desc out st₁ = shamirFinishCheck w desc out st₂ := by
  rcases out with ⟨id, msg, sig⟩
  simp only [shamirFinishCheck, h2, hx, hs]
  exact memoize_congr_h1 h1 (fun u _ => do
    let t := (decodeSig sig).1
    let pt := hashPoint id t msg
    let (chBits, _) ← realH2Query w pt st₂.h2Table
    return verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal chBits) sig &&
      !(st₂.extractLog.contains id) && !(st₂.signLog.contains (id, msg)))
    (fun _ _ _ _ => rfl)

private theorem uniformSignOracle_congr_h1 {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) {st₁ st₂ : ShamirOracleState desc.modulus}
    (h1 : h1LookupEqv st₁.h1Table st₂.h1Table) (h2 : st₁.h2Table = st₂.h2Table)
    (hx : st₁.extractLog = st₂.extractLog) (hs : st₁.signLog = st₂.signLog)
    (g : List Bool → ShamirOracleState desc.modulus → PMF Bool)
    (hg : ∀ r s₁ s₂, h1LookupEqv s₁.h1Table s₂.h1Table → s₁.h2Table = s₂.h2Table →
      s₁.extractLog = s₂.extractLog → s₁.signLog = s₂.signLog → g r s₁ = g r s₂) :
    (uniformSignOracle w desc req st₁).bind (fun p => g p.1 p.2) =
      (uniformSignOracle w desc req st₂).bind (fun p => g p.1 p.2) := by
  rcases st₁ with ⟨h1a, h2a, exa, sga⟩
  rcases st₂ with ⟨h1b, h2b, exb, sgb⟩
  dsimp only at h1 h2 hx hs
  subst h2 hx hs
  rcases req with ⟨op, word⟩
  cases op <;> simp only [uniformSignOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  · exact memoize_congr_h1 h1
      (fun u c => g (encNat (zmodUnitToNat u)) ⟨c, h2a, exa, sga⟩)
      fun u _ _ hcc => hg _ _ _ hcc rfl rfl rfl
  · exact congrArg (PMF.bind _) (funext fun p => hg p.1 ⟨h1a, p.2, exa, sga⟩
      ⟨h1b, p.2, exa, sga⟩ h1 rfl rfl rfl)
  · exact memoize_congr_h1 h1
      (fun u c => g (encNat (extractKeyWord desc (zmodUnitToNat u))) ⟨c, h2a, word :: exa, sga⟩)
      fun u _ _ hcc => hg _ _ _ hcc rfl rfl rfl
  · set im := (Decoder.bits.pair Decoder.bits).decode word
    refine memoize_congr_h1 h1 (fun u c => (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind
      fun r => (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r))
        im.2) h2a).bind fun p =>
        g (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u))
          (zmodUnitToNat r) (challengeVal p.1)) ⟨c, p.2, exa, im :: sga⟩)
      fun u _ _ hcc => ?_
    exact congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun p =>
      hg _ _ _ hcc rfl rfl rfl))

private theorem touchH1_finishCheck {w : ℕ} {desc : RSADesc} (k : List Bool)
    (out : List Bool × List Bool × List Bool) (st : ShamirOracleState desc.modulus) :
    (touchH1 desc.modulus k st.h1Table).bind
        (fun h1' => shamirFinishCheck w desc out { st with h1Table := h1' }) =
      shamirFinishCheck w desc out st := by
  rcases out with ⟨id, msg, sig⟩
  simp only [shamirFinishCheck, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  by_cases hk : k = id
  · rw [hk, ← PMF.bind_bind]
    exact congrArg (PMF.bind · _) (touchH1_absorb id st.h1Table)
  · have hcomm := touchH1_comm_ne hk st.h1Table
      (fun u _ => (realH2Query w (hashPoint id (decodeSig sig).1 msg) st.h2Table).bind
        fun p => PMF.pure (verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal p.1)
          sig && !(st.extractLog.contains id) && !(st.signLog.contains (id, msg))))
      (fun _ _ _ _ => rfl)
    refine hcomm.trans ?_
    pmf_swap

private theorem uniformSignOracle_run {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) (st : ShamirOracleState desc.modulus) :
    (uniformSignOracle w desc req).run st = uniformSignOracle w desc req st := rfl

private theorem touchSignOracle_run {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) (st : ShamirOracleState desc.modulus) :
    (touchSignOracle w desc req).run st = touchSignOracle w desc req st := rfl

private theorem touchH1_uniformOracle_sign {w : ℕ} {desc : RSADesc} (k word : List Bool)
    (cont : List Bool → OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus)
    (hcongr : ∀ r s₁ s₂, h1LookupEqv s₁.h1Table s₂.h1Table → s₁.h2Table = s₂.h2Table →
      s₁.extractLog = s₂.extractLog → s₁.signLog = s₂.signLog →
      ((interpret (uniformSignOracle w desc) (cont r)).run s₁).bind
        (fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (uniformSignOracle w desc) (cont r)).run s₂).bind
        (fun p => shamirFinishCheck w desc p.1 p.2))
    (ih : ∀ (a : List Bool) (s : ShamirOracleState desc.modulus),
      (touchH1 desc.modulus k s.h1Table).bind (fun h1' =>
        ((interpret (uniformSignOracle w desc) (cont a)).run { s with h1Table := h1' }).bind
          fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (uniformSignOracle w desc) (cont a)).run s).bind
        fun p => shamirFinishCheck w desc p.1 p.2) :
    (touchH1 desc.modulus k st.h1Table).bind (fun h1' =>
      ((uniformSignOracle w desc (.sign, word)).run { st with h1Table := h1' }).bind fun p =>
        ((interpret (uniformSignOracle w desc) (cont p.1)).run p.2).bind
          fun q => shamirFinishCheck w desc q.1 q.2) =
    ((uniformSignOracle w desc (.sign, word)).run st).bind fun p =>
      ((interpret (uniformSignOracle w desc) (cont p.1)).run p.2).bind
        fun q => shamirFinishCheck w desc q.1 q.2 := by
  simp only [uniformSignOracle_run, uniformSignOracle, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  set im := (Decoder.bits.pair Decoder.bits).decode word
  by_cases hk : k = im.1
  · rw [hk, ← PMF.bind_bind]
    exact congrArg (PMF.bind · _) (touchH1_absorb im.1 _)
  · have hcomm := touchH1_comm_ne hk st.h1Table
      (fun u c => (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
        (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r))
          im.2) st.h2Table).bind fun p =>
          ((interpret (uniformSignOracle w desc) (cont (signCoreWord desc.modulus desc.e
            (extractKeyWord desc (zmodUnitToNat u)) (zmodUnitToNat r)
            (challengeVal p.1)))).run ⟨c, p.2, st.extractLog, im :: st.signLog⟩).bind
            fun q => shamirFinishCheck w desc q.1 q.2)
      fun u c₁ c₂ hcc => congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _)
        (funext fun (p : List Bool × List (List Bool × List Bool)) =>
          hcongr _ ⟨c₁, p.2, st.extractLog, im :: st.signLog⟩
            ⟨c₂, p.2, st.extractLog, im :: st.signLog⟩ hcc rfl rfl rfl))
    rw [hcomm]
    pmf_swap with q r p
    exact ih _ ⟨q.2, p.2, st.extractLog, im :: st.signLog⟩

private theorem touchH1_uniformOracle_exec {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)) (k : List Bool)
    (st : ShamirOracleState desc.modulus) :
    (touchH1 desc.modulus k st.h1Table).bind (fun h1' =>
        ((interpret (uniformSignOracle w desc) prog).run { st with h1Table := h1' }).bind
          fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (uniformSignOracle w desc) prog).run st).bind
        fun p => shamirFinishCheck w desc p.1 p.2 := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind]
    exact touchH1_finishCheck k a st
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    have hcongr : ∀ r s₁ s₂, h1LookupEqv s₁.h1Table s₂.h1Table → s₁.h2Table = s₂.h2Table →
        s₁.extractLog = s₂.extractLog → s₁.signLog = s₂.signLog →
        ((interpret (uniformSignOracle w desc) (cont r)).run s₁).bind
          (fun p => shamirFinishCheck w desc p.1 p.2) =
        ((interpret (uniformSignOracle w desc) (cont r)).run s₂).bind
          (fun p => shamirFinishCheck w desc p.1 p.2) :=
      fun r s₁ s₂ h1 h2 hx hs => shamirExec_congr_h1 (uniformSignOracle w desc)
        (fun req' st₁ st₂ => uniformSignOracle_congr_h1 req') (cont r) (shamirFinishCheck w desc)
        (fun out _ _ => shamirFinishCheck_congr_h1 out) h1 h2 hx hs
    rcases req with ⟨op, word⟩
    cases op
    · simp only [uniformSignOracle_run, uniformSignOracle, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      by_cases hk : k = word
      · rw [hk, ← PMF.bind_bind]
        exact congrArg (PMF.bind · _) (touchH1_absorb word _)
      · have hcomm := touchH1_comm_ne hk st.h1Table
          (fun u c => ((interpret (uniformSignOracle w desc)
            (cont (encNat (zmodUnitToNat u)))).run { st with h1Table := c }).bind
              fun p => shamirFinishCheck w desc p.1 p.2)
          fun u c₁ c₂ hcc => hcongr _ ⟨c₁, _, _, _⟩ ⟨c₂, _, _, _⟩ hcc rfl rfl rfl
        rw [hcomm]
        exact congrArg (PMF.bind _) (funext fun p => ih _ { st with h1Table := p.2 })
    · simp only [uniformSignOracle_run, uniformSignOracle, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      pmf_swap with p
      exact ih p.1 { st with h2Table := p.2 }
    · simp only [uniformSignOracle_run, uniformSignOracle, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      by_cases hk : k = word
      · rw [hk, ← PMF.bind_bind]
        exact congrArg (PMF.bind · _) (touchH1_absorb word _)
      · have hcomm := touchH1_comm_ne hk st.h1Table
          (fun u c => ((interpret (uniformSignOracle w desc)
            (cont (encNat (extractKeyWord desc (zmodUnitToNat u))))).run
              { st with h1Table := c, extractLog := word :: st.extractLog }).bind
              fun p => shamirFinishCheck w desc p.1 p.2)
          fun u c₁ c₂ hcc => hcongr _ ⟨c₁, _, word :: _, _⟩ ⟨c₂, _, word :: _, _⟩ hcc rfl rfl rfl
        rw [hcomm]
        exact congrArg (PMF.bind _) (funext fun p => ih _
          { st with h1Table := p.2, extractLog := word :: st.extractLog })
    · exact touchH1_uniformOracle_sign k word cont st hcongr ih

private theorem hop2_eq_touchSignOracle {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (uniformSignOracle w desc) prog).run st).bind
        (fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (touchSignOracle w desc) prog).run st).bind
        (fun p => shamirFinishCheck w desc p.1 p.2) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a => simp
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    rcases req with ⟨op, word⟩
    cases op
    · simp only [uniformSignOracle_run, touchSignOracle_run, touchSignOracle, uniformSignOracle,
        ↓reduceIte, show (ShamirOracleOp.hashId = .hashMsg) = False by decide,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun p => ih _ { st with h1Table := p.2 })
    · simp only [uniformSignOracle_run, touchSignOracle_run, touchSignOracle, uniformSignOracle,
        ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      pmf_swap with p
      rw [← touchH1_uniformOracle_exec (cont p.1) (idOfHashPoint word) { st with h2Table := p.2 }]
      exact congrArg (PMF.bind _) (funext fun h1' =>
        ih p.1 { st with h1Table := h1', h2Table := p.2 })
    · simp only [uniformSignOracle_run, touchSignOracle_run, touchSignOracle, uniformSignOracle,
        ↓reduceIte, show (ShamirOracleOp.extract = .hashMsg) = False by decide,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun p => ih _ _)
    · simp only [uniformSignOracle_run, touchSignOracle_run, touchSignOracle, uniformSignOracle,
        ↓reduceIte, show (ShamirOracleOp.sign = .hashMsg) = False by decide,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun q => congrArg (PMF.bind _) (funext fun r =>
        congrArg (PMF.bind _) (funext fun p => ih _ _)))

private theorem hop1_closeTo_uniformSign {n w : ℕ} (desc : RSADesc)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    {B : ℕ} (hB : IsQueryBounded prog B) (st : ShamirOracleState desc.modulus) :
    CloseTo ((interpret (realShamirOracle n w desc) prog).run st)
      ((interpret (uniformSignOracle w desc) prog).run st)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞)) := by
  have hstep : ∀ req (s : ShamirOracleState desc.modulus),
      CloseTo ((realShamirOracle n w desc req s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (uniformSignOracle w desc req))
        (((fun _ : ShamirOracleOp × List Bool => 1) req : ℕ) * (5 / 2 ^ n : ℝ≥0∞)) := by
    intro req s
    have hid : ∀ {α : Type} (μ : PMF (α × ShamirOracleState desc.modulus)),
        (μ.bind fun x => (PMF.pure x.2).map (x.1, ·)) = μ := fun μ => by
      simp only [PMF.map, Function.comp_def, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure]
    rw [hid]
    simp only [Nat.cast_one, one_mul, PMF.pure_bind]
    rcases req with ⟨op, word⟩
    cases op
    · simpa [realShamirOracle, uniformSignOracle] using (CloseTo.refl _).mono bot_le
    · simpa [realShamirOracle, uniformSignOracle] using (CloseTo.refl _).mono bot_le
    · simpa [realShamirOracle, uniformSignOracle] using (CloseTo.refl _).mono bot_le
    · simp only [realShamirOracle, uniformSignOracle, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      refine CloseTo.bind_right _ fun u _ => ?_
      have hnc := closeTo_sampleNonceWord_uniform desc n hpn hqn
      let im := (Decoder.bits.pair Decoder.bits).decode word
      have hrhs : (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind (fun r =>
          (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r)) im.2)
            s.h2Table).bind fun __x =>
            PMF.pure (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u.1))
              (zmodUnitToNat r) (challengeVal __x.1),
              ShamirOracleState.mk u.2 __x.2 s.extractLog (im :: s.signLog))) =
          ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map zmodUnitToNat).bind (fun r =>
            (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e r) im.2)
              s.h2Table).bind fun __x =>
              PMF.pure (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u.1))
                r (challengeVal __x.1),
                ShamirOracleState.mk u.2 __x.2 s.extractLog (im :: s.signLog))) := by
        rw [PMF.bind_map]; rfl
      rw [hrhs]
      refine (CloseTo.bind (ε := (5 / 2 ^ n : ℝ≥0∞)) (δ := 0) ?_
        (fun _ _ => CloseTo.refl _)).mono (by rw [add_zero])
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_ofNat,
        ENNReal.coe_pow] using hnc
  have hrun := closeTo_run_interpret_simulation (fun _ => 1)
    (realShamirOracle n w desc) (uniformSignOracle w desc) PMF.pure (5 / 2 ^ n : ℝ≥0∞) hstep
    prog hB st
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure] using hrun

private inductive ShamirProgReq (N : ℕ) : Type
  | hashId (word : List Bool)
  | extract (word : List Bool)
  | touchId (id : List Bool)
  | ensureId (id : List Bool)
  | signBody (id : List Bool) (u : (ZMod N)ˣ) (msg : List Bool)

@[reducible]
private def ShamirProgReply (N : ℕ) : ShamirProgReq N → Type
  | .touchId _ => PUnit
  | .ensureId _ => (ZMod N)ˣ
  | _ => List Bool

private abbrev ShamirProgLog (N : ℕ) : Type :=
  List (List Bool × (ZMod N)ˣ) × List (List Bool) × List (List Bool × List Bool)

private noncomputable def expandShamirHandler (N : ℕ) (req : ShamirOracleOp × List Bool) :
    ProbOracleComp (ShamirProgReply N ⊕ₒ fun _ : List Bool => List Bool)
      (RawShamirSpec req) :=
  match req.1 with
  | .hashId => ProbOracleComp.query (Sum.inl (ShamirProgReq.hashId req.2))
  | .hashMsg => do
    let _ ← ProbOracleComp.query (Sum.inl (ShamirProgReq.touchId (idOfHashPoint req.2)))
    ProbOracleComp.query (Sum.inr req.2)
  | .extract => ProbOracleComp.query (Sum.inl (ShamirProgReq.extract req.2))
  | .sign => do
    let im := (Decoder.bits.pair Decoder.bits).decode req.2
    let u ← ProbOracleComp.query (Sum.inl (ShamirProgReq.ensureId im.1))
    ProbOracleComp.query (Sum.inl (ShamirProgReq.signBody im.1 u im.2))

private noncomputable def expandShamirProg {N : ℕ} {α : Type} :
    OracleComp RawShamirSpec α →
      ProbOracleComp (ShamirProgReply N ⊕ₒ fun _ : List Bool => List Bool) α :=
  interpret (expandShamirHandler N)

private def shamirActiveReq {N : ℕ} : ShamirProgReq N → Bool
  | .signBody _ _ _ => true
  | _ => false

private theorem isCostBounded_expandShamirProg {N : ℕ} {α : Type}
    (prog : OracleComp RawShamirSpec α) {B : ℕ} (hB : IsQueryBounded prog B) :
    IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (fun req : ShamirProgReq N => if shamirActiveReq req then 1 else 0)
          (fun _ : List Bool => 0))) (expandShamirProg prog) B ∧
      IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (fun _ : ShamirProgReq N => 0) (fun _ : List Bool => 1)))
        (expandShamirProg prog) B := by
  unfold expandShamirProg expandShamirHandler
  constructor <;> refine hB.interpret fun req => ?_ <;> rcases req with ⟨op, word⟩ <;> cases op
  all_goals
    simp only [ProbOracleComp.query]
    first
    | (refine (IsCostBounded.query _).mono ?_; simp [shamirActiveReq])
    | (refine ((IsCostBounded.query _).bind (m := 1) fun _ =>
        (IsCostBounded.query _).mono ?_).mono ?_ <;> simp [shamirActiveReq])
    | (refine IsCostBounded.mono (IsCostBounded.bind (m := 1) (IsCostBounded.query _) ?_) ?_
       · intro u
         exact (IsCostBounded.query _).mono (by simp [shamirActiveReq])
       · simp [shamirActiveReq])

private theorem rsadesc_coprime_pq (desc : RSADesc) : Nat.Coprime desc.p desc.q :=
  (Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq

private theorem rsadesc_card_units (desc : RSADesc) :
    Fintype.card (ZMod desc.modulus)ˣ = desc.totient := by
  rw [ZMod.card_units_eq_totient, Nat.totient_mul (rsadesc_coprime_pq desc),
    Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]

private theorem zmodUnitToNat_pow_e (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    zmodUnitToNat (u ^ desc.e) = powMod desc.modulus (zmodUnitToNat u) desc.e := by
  unfold zmodUnitToNat powMod
  rw [ite_eq_right (fun h => absurd h desc.modulus_pos.ne'), Units.val_pow_eq_pow_val]
  calc ZMod.val ((u : ZMod desc.modulus) ^ desc.e)
      = ZMod.val (((ZMod.val (u : ZMod desc.modulus) : ℕ) : ZMod desc.modulus) ^ desc.e) := by
        rw [ZMod.natCast_zmod_val]
    _ = ZMod.val (((ZMod.val (u : ZMod desc.modulus) ^ desc.e : ℕ) : ZMod desc.modulus)) := by
        rw [Nat.cast_pow]
    _ = ZMod.val (u : ZMod desc.modulus) ^ desc.e % desc.modulus :=
        ZMod.val_natCast desc.modulus _

private noncomputable def shamirInactive (desc : RSADesc) :
    (req : ShamirProgReq desc.modulus) → shamirActiveReq req = false → ShamirProgLog desc.modulus →
      PMF (ShamirProgReply desc.modulus req × ShamirProgLog desc.modulus)
  | .hashId word, _, log => do
    let (u, h1') ← realH1Query desc.modulus word log.1
    return (encNat (zmodUnitToNat u), (h1', log.2.1, log.2.2))
  | .extract word, _, log => do
    let (u, h1') ← realH1Query desc.modulus word log.1
    return (encNat (extractKeyWord desc (zmodUnitToNat u)), (h1', word :: log.2.1, log.2.2))
  | .touchId id, _, log => do
    let h1' ← touchH1 desc.modulus id log.1
    return (PUnit.unit, (h1', log.2.1, log.2.2))
  | .ensureId id, _, log => do
    let (u, h1') ← realH1Query desc.modulus id log.1
    return (u, (h1', log.2.1, log.2.2))
  | .signBody _ _ _, h, _ => False.elim (Bool.false_ne_true h.symm)

private def shamirPoint (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (r : (ZMod desc.modulus)ˣ) : List Bool :=
  match req with
  | .signBody id _ msg => hashPoint id (commitWord desc.modulus desc.e (zmodUnitToNat r)) msg
  | _ => []

private def shamirProgFinish (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (r : (ZMod desc.modulus)ˣ) (chBits : List Bool) (log : ShamirProgLog desc.modulus) :
    ShamirProgReply desc.modulus req × ShamirProgLog desc.modulus :=
  match req with
  | .signBody id u msg =>
    let sk := extractKeyWord desc (zmodUnitToNat u)
    (signCoreWord desc.modulus desc.e sk (zmodUnitToNat r) (challengeVal chBits),
      (log.1, log.2.1, (id, msg) :: log.2.2))
  | .hashId _ => ([], log)
  | .extract _ => ([], log)
  | .touchId _ => (PUnit.unit, log)
  | .ensureId _ => ((1 : (ZMod desc.modulus)ˣ), log)

private theorem shamirPoint_minEnt (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (hreq : shamirActiveReq req = true) (q : List Bool) :
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map (shamirPoint desc req)) q ≤
      (desc.totient : ℝ≥0∞)⁻¹ := by
  cases req with
  | signBody id u msg =>
    have hinj : Function.Injective (shamirPoint desc (.signBody id u msg)) := by
      intro r₁ r₂ h
      have ht := congrArg (fun x => x.2.1) (@hashPoint_injective (id, _, msg) (id, _, msg) h)
      change commitWord desc.modulus desc.e (zmodUnitToNat r₁) =
        commitWord desc.modulus desc.e (zmodUnitToNat r₂) at ht
      simp only [commitWord, ← zmodUnitToNat_pow_e] at ht
      exact (rsaEval_bijective_units desc).injective (zmodUnitToNat_injective ht)
    rw [PMF.map_apply]
    by_cases hx : ∃ r, shamirPoint desc (.signBody id u msg) r = q
    · rcases hx with ⟨r, rfl⟩
      rw [tsum_eq_single r fun r' hr' => by simp [hinj.eq_iff, hr'.symm]]
      simp only [↓reduceIte, PMF.uniformOfFintype_apply, rsadesc_card_units, le_refl]
    · refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun r => ?_) bot_le
      exact ite_eq_right fun h => hx ⟨r, h.symm⟩
  | _ => simp [shamirActiveReq] at hreq

private theorem isQueryBounded_double {ι : Type} {spec : OracleSpec ι} {α : Type}
    {prog : OracleComp spec α} {B : ℕ} (hB : IsQueryBounded prog B) :
    IsCostBounded (fun _ : ι => 2) prog (2 * B) := by
  induction hB with
  | pure a n => exact IsCostBounded.pure a (2 * n)
  | liftBind q cont n _ ih =>
    simpa [Nat.mul_add] using IsCostBounded.liftBind q cont (2 * n) ih

private theorem isCostBounded_expandShamirProg_allReq {N : ℕ} {α : Type}
    (prog : OracleComp RawShamirSpec α) {B : ℕ} (hB : IsQueryBounded prog B) :
    IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (fun _ : ShamirProgReq N => 1) (fun _ : List Bool => 0)))
        (expandShamirProg prog) (2 * B) := by
  unfold expandShamirProg expandShamirHandler
  refine IsCostBounded.interpret (cost := fun _ => 2) (fun req => ?_) (isQueryBounded_double hB)
  rcases req with ⟨op, word⟩
  cases op <;> simp only [ProbOracleComp.query]
  · exact (IsCostBounded.query _).mono (by simp)
  · exact ((IsCostBounded.query _).bind (m := 1) fun _ =>
      (IsCostBounded.query _).mono (by simp)).mono (by simp)
  · exact (IsCostBounded.query _).mono (by simp)
  · refine IsCostBounded.mono (IsCostBounded.bind (m := 1) (IsCostBounded.query _) ?_) (by simp)
    intro u
    exact (IsCostBounded.query _).mono (by simp)

private def toProgState {N : ℕ} (st : ShamirOracleState N) :
    List (List Bool × List Bool) × ShamirProgLog N :=
  (st.h2Table, (st.h1Table, st.extractLog, st.signLog))

private def ofProgState {N : ℕ} (s : List (List Bool × List Bool) × ShamirProgLog N) :
    ShamirOracleState N :=
  ⟨s.2.1, s.1, s.2.2.1, s.2.2.2⟩

private theorem lazyProgram_expand_step {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) (st : ShamirOracleState desc.modulus) :
    ((touchSignOracle w desc req).run st).map (fun p => (p.1, toProgState p.2)) =
      ProbOracleComp.runWith (lazyProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (expandShamirHandler desc.modulus req) (toProgState st) := by
  rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
  rcases req with ⟨op, word⟩
  cases op <;> simp only [expandShamirHandler, interp_norm, pmf_norm]
  · simp [touchSignOracle, uniformSignOracle, lazyProgramHandler, shamirActiveReq,
      shamirInactive, toProgState, StateT.run, PMF.map_bind, PMF.pure_map]
  · simp [touchSignOracle, lazyProgramHandler, shamirActiveReq, shamirInactive,
      realH2Query, touchH1, toProgState, StateT.run, PMF.map, Function.comp_def]
  · simp [touchSignOracle, uniformSignOracle, lazyProgramHandler, shamirActiveReq,
      shamirInactive, toProgState, StateT.run, PMF.map_bind, PMF.pure_map]
  · simp [touchSignOracle, uniformSignOracle, lazyProgramHandler, shamirActiveReq,
      shamirInactive, shamirPoint, shamirProgFinish, realH2Query, toProgState, StateT.run,
      PMF.map_bind, PMF.pure_map]

private theorem shamirTouchOracle_eq_lazyProgram {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (touchSignOracle w desc) prog).run st).map (fun p => (p.1, toProgState p.2)) =
      ProbOracleComp.runWith (lazyProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (expandShamirProg prog) (toProgState st) := by
  rw [expandShamirProg, ProbOracleComp.runWith_interpret, runWith_eq_run_interpret]
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    dsimp only [StateT.run]
    rw [← lazyProgram_expand_step (w := w) req st, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private theorem hop3_closeTo_overwrite {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    {B : ℕ} (hB : IsQueryBounded prog B) :
    CloseTo
      (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      ((ProbOracleComp.runWith (overwriteProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (expandShamirProg prog) ([], ([], [], []))).bind
        fun p => shamirFinishCheck w desc p.1 (ofProgState p.2))
      (((2 * B) * B + (2 * B).choose 2 : ℕ) * (desc.totient : ℝ≥0∞)⁻¹) := by
  have hlhs : (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
      fun p => shamirFinishCheck w desc p.1 p.2) =
      (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).map
        (fun p => (p.1, toProgState p.2))).bind
        fun p => shamirFinishCheck w desc p.1 (ofProgState p.2) := by
    rw [PMF.bind_map]
    rfl
  rw [hlhs, shamirTouchOracle_eq_lazyProgram prog ⟨[], [], [], []⟩]
  ro_reprogram using [shamirPoint_minEnt desc,
    isCostBounded_expandShamirProg_allReq (N := desc.modulus) prog hB,
    (isCostBounded_expandShamirProg (N := desc.modulus) prog hB).2]

/-! ### Game hop 4: reindexing `H₁` via `u ↦ u ^ e` and witness-indistinguishable signing -/

private noncomputable def powEEquiv (desc : RSADesc) :
    (ZMod desc.modulus)ˣ ≃ (ZMod desc.modulus)ˣ :=
  Equiv.ofBijective (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e) (rsaEval_bijective_units desc)

private theorem pow_e_inv (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    (u ^ desc.e) ^ desc.d = u := by
  have htot : u ^ desc.totient = 1 := by
    simpa only [← rsadesc_card_units desc, Fintype.card_eq_nat_card] using pow_card_eq_one (x := u)
  rw [← pow_mul, pow_eq_pow_of_modEq desc.hed htot, pow_one]

private theorem realH1Query_map_pow_e (desc : RSADesc) (k : List Bool)
    (h1 : List (List Bool × (ZMod desc.modulus)ˣ)) :
    (realH1Query desc.modulus k h1).map
        (fun p => (p.1 ^ desc.e, p.2.map (Prod.map id (· ^ desc.e)))) =
      realH1Query desc.modulus k (h1.map (Prod.map id (· ^ desc.e))) := by
  have hcompute : ∀ _ : List Bool, PMF.uniformOfFintype (ZMod desc.modulus)ˣ =
      (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e) <$> PMF.uniformOfFintype _ := fun _ => by
    rw [PMF.monad_map_eq_map]
    exact (PMF.uniformOfFintype_map_equiv (powEEquiv desc)).symm
  have hprod : (Prod.map id (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e)) =
      fun entry : List Bool × (ZMod desc.modulus)ˣ => (entry.1, entry.2 ^ desc.e) := rfl
  simpa only [realH1Query, hprod, PMF.monad_map_eq_map,
    Function.Embedding.refl_apply] using
    (memoize_map (Function.Embedding.refl (List Bool))
      (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e)
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) hcompute k h1)

private theorem touchH1_map_pow_e (desc : RSADesc) (k : List Bool)
    (h1 : List (List Bool × (ZMod desc.modulus)ˣ)) :
    (touchH1 desc.modulus k h1).map (List.map (Prod.map id (· ^ desc.e))) =
      touchH1 desc.modulus k (h1.map (Prod.map id (· ^ desc.e))) := by
  simp only [touchH1, PMF.map_comp, Function.comp_def]
  rw [← realH1Query_map_pow_e]
  simp only [PMF.map_comp, Function.comp_def]

private noncomputable def simOverwriteOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat (u ^ desc.e)), { st with h1Table := h1' })
    | .hashMsg => do
      let h1' ← touchH1 desc.modulus (idOfHashPoint req.2) st.h1Table
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h1Table := h1', h2Table := h2' })
    | .extract => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat u),
        ShamirOracleState.mk h1' st.h2Table (req.2 :: st.extractLog) st.signLog)
    | .sign => do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let r ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
      let chBits ← BitString.uniformList w
      let sig := simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
        (zmodUnitToNat r) (challengeVal chBits)
      let pt := hashPoint im.1 (decodeSig sig).1 im.2
      return (sig,
        ShamirOracleState.mk h1' ((pt, chBits) :: st.h2Table) st.extractLog (im :: st.signLog))

private noncomputable def shamirSimFinishCheck (w : ℕ) (desc : RSADesc)
    (out : List Bool × List Bool × List Bool) (st : ShamirOracleState desc.modulus) : Game := do
  let (u, _) ← realH1Query desc.modulus out.1 st.h1Table
  let t := (decodeSig out.2.2).1
  let pt := hashPoint out.1 t out.2.1
  let (chBits, _) ← realH2Query w pt st.h2Table
  return verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) (challengeVal chBits) out.2.2 &&
    !(st.extractLog.contains out.1) && !(st.signLog.contains (out.1, out.2.1))

private def mapStatePowE (desc : RSADesc) (st : ShamirOracleState desc.modulus) :
    List (List Bool × List Bool) × ShamirProgLog desc.modulus :=
  (st.h2Table, (st.h1Table.map (Prod.map id (· ^ desc.e)), st.extractLog, st.signLog))

private theorem simOverwrite_sign_step {w : ℕ} (desc : RSADesc) (he2 : 2 ≤ desc.e)
    (hw : 2 ^ w < desc.e.minFac) (word : List Bool) (st : ShamirOracleState desc.modulus) :
    ((simOverwriteOracle w desc (.sign, word) st).map
        (fun p => (p.1, mapStatePowE desc p.2))) =
      ProbOracleComp.runWith (overwriteProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (do
          let im := (Decoder.bits.pair Decoder.bits).decode word
          let u ← ProbOracleComp.query (Sum.inl (ShamirProgReq.ensureId im.1))
          ProbOracleComp.query (Sum.inl (ShamirProgReq.signBody im.1 u im.2)))
        (mapStatePowE desc st) := by
  set im := (Decoder.bits.pair Decoder.bits).decode word
  rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
  simp only [interp_norm, pmf_norm]
  simp only [simOverwriteOracle, overwriteProgramHandler, shamirActiveReq, shamirInactive,
    Bool.false_eq_true, ↓reduceDIte, mapStatePowE, StateT.run, PMF.map_bind, PMF.pure_map,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [← realH1Query_map_pow_e desc im.1 st.h1Table, PMF.bind_map]
  simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  pmf_hoist (BitString.uniformList w)
  refine PMF.ext fun res => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun chBits => ?_
  by_cases hch : BitString.uniformList w chBits = 0
  · simp [hch]
  · obtain ⟨v, hv⟩ : ∃ x : Fin w → Bool, chBits = List.ofFn x := by
      simpa [BitString.uniformList, PMF.mem_support_iff] using hch
    have hlen : chBits.length = w := by simp [hv]
    have hcop : (challengeVal chBits).Coprime desc.e :=
      coprime_challengeVal hlen.le hw
    have heq := pmf_simSignCoreWord_eq_signCoreWord desc he2 hcop p.1
    have hsk : extractKeyWord desc (zmodUnitToNat (p.1 ^ desc.e)) = zmodUnitToNat p.1 := by
      rw [extractKeyWord_eq_zpow, pow_e_inv]
    have hwrap := congrArg (PMF.map fun sig =>
      (sig, (hashPoint im.1 (decodeSig sig).1 im.2, chBits) :: st.h2Table,
        (p.2.map (Prod.map id (· ^ desc.e)), st.extractLog, im :: st.signLog))) heq
    have hsig : ∀ r : (ZMod desc.modulus)ˣ, (decodeSig (signCoreWord desc.modulus desc.e
        (zmodUnitToNat p.1) (zmodUnitToNat r) (challengeVal chBits))).1 =
        commitWord desc.modulus desc.e (zmodUnitToNat r) := fun r => by
      simp [signCoreWord, decodeSig_encodeSig]
    simp only [PMF.map_comp, Function.comp_def, hsig] at hwrap
    have hpt : (PMF.map (fun r => (simSignCoreWord desc.modulus desc.e
        (zmodUnitToNat (p.1 ^ desc.e)) (zmodUnitToNat r) (challengeVal chBits),
        (hashPoint im.1 (decodeSig (simSignCoreWord desc.modulus desc.e
          (zmodUnitToNat (p.1 ^ desc.e)) (zmodUnitToNat r) (challengeVal chBits))).1 im.2,
          chBits) :: st.h2Table,
        (p.2.map (Prod.map id (· ^ desc.e)), st.extractLog, im :: st.signLog)))
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)) res =
      (PMF.map (fun r => (signCoreWord desc.modulus desc.e (zmodUnitToNat p.1) (zmodUnitToNat r)
          (challengeVal chBits),
        (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r)) im.2, chBits) ::
          st.h2Table,
        (p.2.map (Prod.map id (· ^ desc.e)), st.extractLog, im :: st.signLog)))
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)) res :=
      congrFun (congrArg DFunLike.coe hwrap) res
    simp only [PMF.map_apply] at hpt
    simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero, shamirPoint, shamirProgFinish, hsk]
    exact congrArg (BitString.uniformList w chBits * ·) hpt

private theorem simOverwrite_step {w : ℕ} (desc : RSADesc) (he2 : 2 ≤ desc.e)
    (hw : 2 ^ w < desc.e.minFac) (req : ShamirOracleOp × List Bool)
    (st : ShamirOracleState desc.modulus) :
    ((simOverwriteOracle w desc req st).map (fun p => (p.1, mapStatePowE desc p.2))) =
      ProbOracleComp.runWith (overwriteProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (expandShamirHandler desc.modulus req) (mapStatePowE desc st) := by
  rcases req with ⟨op, word⟩
  cases op
  · rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
    simp only [expandShamirHandler, interp_norm, pmf_norm]
    simp only [simOverwriteOracle, overwriteProgramHandler, shamirActiveReq, shamirInactive,
      Bool.false_eq_true, ↓reduceDIte, mapStatePowE, StateT.run, PMF.map_bind, PMF.pure_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← realH1Query_map_pow_e desc word st.h1Table, PMF.bind_map]
    rfl
  · rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
    simp only [expandShamirHandler, interp_norm, pmf_norm]
    simp only [simOverwriteOracle, overwriteProgramHandler, shamirActiveReq, shamirInactive,
      Bool.false_eq_true, ↓reduceDIte, realH2Query, mapStatePowE, StateT.run, PMF.map_bind,
      PMF.pure_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← touchH1_map_pow_e desc (idOfHashPoint word) st.h1Table, PMF.bind_map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp [PMF.map, Function.comp_def]
  · rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
    simp only [expandShamirHandler, interp_norm, pmf_norm]
    simp only [simOverwriteOracle, overwriteProgramHandler, shamirActiveReq, shamirInactive,
      Bool.false_eq_true, ↓reduceDIte, mapStatePowE, StateT.run, PMF.map_bind, PMF.pure_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← realH1Query_map_pow_e desc word st.h1Table, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    simp [extractKeyWord_eq_zpow, pow_e_inv]
  · exact simOverwrite_sign_step desc he2 hw word st

private theorem hop4_eq_simSign {w : ℕ} (desc : RSADesc) (he2 : 2 ≤ desc.e)
    (hw : 2 ^ w < desc.e.minFac)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (simOverwriteOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      ((ProbOracleComp.runWith (overwriteProgramHandler (BitString.uniformList w) shamirActiveReq
        (shamirInactive desc) (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (shamirPoint desc) (shamirProgFinish desc))
        (expandShamirProg prog) (mapStatePowE desc st)).bind
        fun p => shamirFinishCheck w desc p.1 (ofProgState p.2)) := by
  rw [expandShamirProg, ProbOracleComp.runWith_interpret, runWith_eq_run_interpret]
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    rcases a with ⟨id, msg, sig⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
      PMF.pure_bind, shamirSimFinishCheck, shamirFinishCheck, mapStatePowE, ofProgState]
    rw [← realH1Query_map_pow_e desc id st.h1Table, PMF.bind_map]
    rfl
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    dsimp only [StateT.run]
    rw [← simOverwrite_step desc he2 hw (w := w) req st, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

/-! ### Game hop 5: presampling `H₁`, signing randomness, and `H₂` under `countingUniform` -/

private theorem runWith_shamir_eq_savedShamirReplay {k : ℕ} {Control : Type}
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {n : ℕ} {pk : List Bool}
    (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    {Store : Type} (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool))
    (s : Store)
    (hcoins : ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
      (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
            (encProd encUnary encBits (n, pk))) s) :
    ProbOracleComp.runWith oracle (program n pk) s =
      (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
        (interpret oracle (savedShamirReplay machine
          (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
          c d keyC keyD (n, pk, coins))).run s := by
  have hmap := congrArg (PMF.map (Prod.map shamirForgeryDecoder.decode id)) hcoins
  have hid : (Prod.map shamirForgeryDecoder.decode (id : Store → Store)) ∘
      Prod.map (⇑encShamirForgery) id = id := by
    funext p
    simp only [Function.comp_def, Prod.map, id_eq]
    exact Prod.ext (decode_encShamirForgery p.1) rfl
  rw [ProbOracleComp.runWith_map, PMF.map_comp, hid, PMF.map_id, PMF.map_bind] at hmap
  refine hmap.trans (congrArg (PMF.bind _) (funext fun coins => ?_))
  rw [← ProbOracleComp.runWith_map]
  have hrep : (shamirForgeryDecoder.decode <$> machine.runCoins
      (fun op word => ProbOracleComp.query (spec := RawShamirSpec) (op, word))
      (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
      (encProd encUnary encBits (n, pk))) =
      savedShamirReplay machine
        (fun op word => ProbOracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, pk, coins) := by
    simp [savedShamirReplay, hpk]
  rw [hrep, ProbOracleComp.runWith, runWith_eq_run_interpret,
    interpret_sumHandler_savedShamirReplay]

private def withFinishH1
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)) :
    OracleComp RawShamirSpec (List Bool × List Bool × List Bool) := do
  let out ← prog
  let _ ← OracleComp.query (spec := RawShamirSpec) (.hashId, out.1)
  pure out

private theorem isQueryBounded_withFinishH1
    {prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)} {B : ℕ}
    (hB : IsQueryBounded prog B) :
    IsQueryBounded (withFinishH1 prog) (B + 1) := by
  unfold withFinishH1
  exact IsCostBounded.bind hB fun _ =>
    ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by simp)

private theorem realH1Query_repeat_fst {N : ℕ} [NeZero N] {β : Type} (k : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) (f : (ZMod N)ˣ → PMF β) :
    ((realH1Query N k h1).bind fun p => (realH1Query N k p.2).bind fun q => f q.1) =
      (realH1Query N k h1).bind fun p => f p.1 := by
  have h := congrArg (fun m => m.bind fun r => f r.1.2)
    (memoize_repeat (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k h1)
  simpa [realH1Query, pmf_norm] using h

private theorem simOverwrite_withFinishH1 {w : ℕ} (desc : RSADesc)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (simOverwriteOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      ((interpret (simOverwriteOracle w desc) (withFinishH1 prog)).run st).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2 := by
  unfold withFinishH1
  simp only [interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  simp only [interpret_query, interpret_pure, StateT.run_pure]
  simp only [StateT.run, Pure.pure, simOverwriteOracle, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.pure_bind, shamirSimFinishCheck]
  exact (@realH1Query_repeat_fst desc.modulus ⟨desc.modulus_pos.ne'⟩ _ p.1.1 p.2.h1Table
    fun u => (realH2Query w (hashPoint p.1.1 (decodeSig p.1.2.2).1 p.1.2.1) p.2.h2Table).bind
      fun ch => PMF.pure (verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e))
        (challengeVal ch.1) p.1.2.2 && !p.2.extractLog.contains p.1.1 &&
        !p.2.signLog.contains (p.1.1, p.1.2.1))).symm

private structure ShamirSlotState (N : ℕ) where
  h1Table : List (List Bool × ℕ × (ZMod N)ˣ)
  h2Table : List ShamirForkEntry
  extractLog : List (List Bool)
  signLog : List (List Bool × List Bool)
  count : ℕ
  used : ℕ

private def slotToSimState {N : ℕ} (s : ShamirSlotState N) : ShamirOracleState N :=
  ⟨s.h1Table.map (fun e => (e.1, e.2.2)), s.h2Table.map (fun e => (e.point, e.challenge)),
    s.extractLog, s.signLog⟩

private def slotToForkState (desc : RSADesc) (s : ShamirSlotState desc.modulus) :
    ShamirForkState :=
  { h1Table := s.h1Table.map (fun e =>
      { id := e.1, slot := e.2.1, idVal := zmodUnitToNat (e.2.2 ^ desc.e) })
    h2Table := s.h2Table
    extractLog := s.extractLog
    signLog := s.signLog
    aborted := false
    count := s.count
    used := s.used }

private def slotH1Step {N : ℕ} (id : List Bool) (u : (ZMod N)ˣ) (s : ShamirSlotState N) :
    (ZMod N)ˣ × ShamirSlotState N :=
  match List.find? (fun e => e.1 == id) s.h1Table with
  | some e => (e.2.2, s)
  | none => (u, { s with h1Table := (id, s.used, u) :: s.h1Table })

private theorem lookup_h2_slotToSimState (pt : List Bool) (h2 : List ShamirForkEntry) :
    List.lookup pt (h2.map fun e => (e.point, e.challenge)) =
      (List.find? (fun e => e.point == pt) h2).map ShamirForkEntry.challenge := by
  induction h2 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup, List.find?]
    have hcomm : (pt == hd.point) = (hd.point == pt) := by
      by_cases heq : hd.point = pt
      · subst heq; simp
      · simp [heq, Ne.symm heq]
    rw [hcomm]
    cases hd.point == pt <;> simp [ih]

private theorem unif_bind_slotH1Step {N : ℕ} [NeZero N] (id : List Bool)
    (st : ShamirSlotState N) :
    ((PMF.uniformOfFintype (ZMod N)ˣ).bind fun u =>
        let p := slotH1Step id u st
        PMF.pure (p.1, p.2.h1Table.map fun e => (e.1, e.2.2))) =
      realH1Query N id (st.h1Table.map fun e => (e.1, e.2.2)) := by
  unfold slotH1Step realH1Query
  have hlook : List.lookup id st.h1Table =
      (List.find? (fun e => e.1 == id) st.h1Table).map Prod.snd := by
    rw [List.lookup_eq_map_find?]
    congr 2
    funext e
    simp [eq_comm]
  have hlook' := List.lookup_map_snd st.h1Table Prod.snd id
  cases hf : List.find? (fun e => e.1 == id) st.h1Table with
  | none =>
    rw [hf] at hlook
    simp only [Option.map_none] at hlook
    rw [hlook] at hlook'
    rw [memoize_of_none _ _ _ hlook']
    simp
  | some e =>
    rw [hf] at hlook
    simp only [Option.map_some] at hlook
    rw [hlook] at hlook'
    rw [memoize_of_some _ _ _ _ hlook']
    simp [PMF.bind_const]

private theorem slotH1Step_logs {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) :
    (slotH1Step k u st).2.h2Table = st.h2Table ∧
      (slotH1Step k u st).2.extractLog = st.extractLog ∧
      (slotH1Step k u st).2.signLog = st.signLog := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> exact ⟨rfl, rfl, rfl⟩

private noncomputable def shamirSlotSampleSource (w : ℕ) (desc : RSADesc) :
    PMF ((ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w) :=
  (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
    (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
      (PMF.uniformOfFintype (BitString w)).bind fun c => PMF.pure (u, r, c)

private noncomputable def simPresampledSlotOracle (w : ℕ) (desc : RSADesc)
    (val : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirSlotState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId =>
      let (u, st₁) := slotH1Step req.2 val.1 st
      PMF.pure (encNat (zmodUnitToNat (u ^ desc.e)), { st₁ with used := st₁.used + 1 })
    | .hashMsg =>
      let (_, st₁) := slotH1Step (idOfHashPoint req.2) val.1 st
      match List.find? (fun e => e.point == req.2) st₁.h2Table with
      | some e => PMF.pure (e.challenge, { st₁ with used := st₁.used + 1 })
      | none =>
        PMF.map (fun ch =>
          (List.ofFn ch,
            { st₁ with
              h2Table := ShamirForkEntry.mk req.2 (List.ofFn ch) (st₁.count + 1) :: st₁.h2Table
              count := st₁.count + 1
              used := st₁.used + 1 }))
          (PMF.uniformOfFintype (BitString w))
    | .extract =>
      let (u, st₁) := slotH1Step req.2 val.1 st
      PMF.pure (encNat (zmodUnitToNat u),
        { st₁ with extractLog := req.2 :: st₁.extractLog, used := st₁.used + 1 })
    | .sign =>
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, st₁) := slotH1Step im.1 val.1 st
      let sig := simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
        (zmodUnitToNat val.2.1) (challengeVal (List.ofFn val.2.2))
      let pt := hashPoint im.1 (decodeSig sig).1 im.2
      PMF.pure (sig,
        { st₁ with
          h2Table := ShamirForkEntry.mk pt (List.ofFn val.2.2) 0 :: st₁.h2Table
          signLog := im :: st₁.signLog
          used := st₁.used + 1 })

private noncomputable def simSlotOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirSlotState desc.modulus) PMF (List Bool) :=
  fun st => (shamirSlotSampleSource w desc).bind fun val =>
    simPresampledSlotOracle w desc val req st

private theorem simSlotOracle_hashMsg_step (w : ℕ) (desc : RSADesc) (word : List Bool)
    (st : ShamirSlotState desc.modulus) :
    ((simSlotOracle w desc (.hashMsg, word) st).bind fun p =>
        PMF.pure (p.1, slotToSimState p.2)) =
      simOverwriteOracle w desc (.hashMsg, word) (slotToSimState st) := by
  simp only [simSlotOracle, shamirSlotSampleSource, simPresampledSlotOracle, simOverwriteOracle]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, touchH1, slotToSimState, slotH1Step_logs]
  simp only [PMF.bind_const]
  rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ (idOfHashPoint word) st]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  have hh2 := lookup_h2_slotToSimState word st.h2Table
  rw [realH2Query]
  cases hf : List.find? (fun e => e.point == word) st.h2Table with
  | none =>
    rw [hf] at hh2
    simp only [Option.map_none] at hh2
    rw [memoize_of_none _ _ _ hh2]
    simp [BitString.uniformList, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  | some e =>
    rw [hf] at hh2
    simp only [Option.map_some] at hh2
    rw [memoize_of_some _ _ _ _ hh2]
    simp

private theorem simSlotOracle_h1Step_aux (desc : RSADesc) (word : List Bool)
    (st : ShamirSlotState desc.modulus) (f : (ZMod desc.modulus)ˣ → List Bool)
    (ext : List (List Bool)) (sgn : List (List Bool × List Bool)) :
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
        let p := slotH1Step word u st
        PMF.pure (f p.1, ShamirOracleState.mk (p.2.h1Table.map fun e => (e.1, e.2.2))
          (st.h2Table.map fun e => (e.point, e.challenge)) ext sgn)) =
      (realH1Query desc.modulus word (st.h1Table.map fun e => (e.1, e.2.2))).bind fun p =>
        PMF.pure (f p.1, ShamirOracleState.mk p.2 (st.h2Table.map fun e =>
          (e.point, e.challenge)) ext sgn) := by
  rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ word st]
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem simSlotOracle_step (w : ℕ) (desc : RSADesc) (req : ShamirOracleOp × List Bool)
    (st : ShamirSlotState desc.modulus) :
    ((simSlotOracle w desc req st).bind fun p => PMF.pure (p.1, slotToSimState p.2)) =
      simOverwriteOracle w desc req (slotToSimState st) := by
  rcases req with ⟨op, word⟩
  cases op
  · simp only [simSlotOracle, shamirSlotSampleSource, simPresampledSlotOracle, simOverwriteOracle,
      PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      slotToSimState, slotH1Step_logs]
    simp only [PMF.bind_const]
    exact simSlotOracle_h1Step_aux desc word st (fun u => encNat (zmodUnitToNat (u ^ desc.e)))
      st.extractLog st.signLog
  · exact simSlotOracle_hashMsg_step w desc word st
  · simp only [simSlotOracle, shamirSlotSampleSource, simPresampledSlotOracle, simOverwriteOracle,
      PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      slotToSimState, slotH1Step_logs]
    simp only [PMF.bind_const]
    exact simSlotOracle_h1Step_aux desc word st (fun u => encNat (zmodUnitToNat u))
      (word :: st.extractLog) st.signLog
  · simp only [simSlotOracle, shamirSlotSampleSource, simPresampledSlotOracle, simOverwriteOracle,
      PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      slotToSimState, slotH1Step_logs]
    rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ _ st]
    simp only [PMF.bind_bind, PMF.pure_bind, BitString.uniformList, PMF.map, Function.comp_def]
    rfl

private theorem simOverwrite_eq_simSlotOracle {w : ℕ} (desc : RSADesc)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirSlotState desc.modulus) :
    ((interpret (simSlotOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2)) =
      ((interpret (simOverwriteOracle w desc) prog).run (slotToSimState st)).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2 := by
  have hsim := OracleComp.run_interpret_simulation_of_invariant (simSlotOracle w desc)
    (simOverwriteOracle w desc) (fun s => PMF.pure (slotToSimState s)) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun req s _ => by
      simp only [PMF.pure_map, PMF.pure_bind]
      exact simSlotOracle_step w desc req s) prog st trivial
  simp only [PMF.pure_map, PMF.pure_bind] at hsim
  have hbind := congrArg (fun m => m.bind fun p => shamirSimFinishCheck w desc p.1 p.2) hsim
  simpa [PMF.bind_bind, PMF.pure_bind] using hbind

private theorem iid_pair_het {α β : Type} (μ : PMF α) (ν : PMF β) : ∀ n : ℕ,
    ((Probability.PMF.iid μ n).bind fun u =>
        PMF.map (fun v => (u, v)) (Probability.PMF.iid ν n)) =
      PMF.map (fun w => (fun i => (w i).1, fun i => (w i).2))
        (Probability.PMF.iid (μ.bind fun a => PMF.map (fun b => (a, b)) ν) n)
  | 0 => by
    simp only [Probability.PMF.iid, PMF.map, PMF.pure_bind, Function.comp_def]
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | n + 1 => by
    simp only [Probability.PMF.iid, pmf_norm, Function.comp_def]
    pmf_swap with a b
    have ih := congrArg (PMF.map fun uv : (Fin n → α) × (Fin n → β) =>
        (Fin.cons (α := fun _ => α) a uv.1, Fin.cons (α := fun _ => β) b uv.2))
        (iid_pair_het μ ν n)
    simp only [pmf_norm, Function.comp_def] at ih
    refine ih.trans (congrArg (fun f => PMF.map f _) ?_)
    funext w
    exact Prod.ext (funext (Fin.cases rfl (fun _ => rfl)))
      (funext (Fin.cases rfl (fun _ => rfl)))

private theorem iid_shamirSlotSampleSource_eq (w : ℕ) (desc : RSADesc) (n : ℕ) :
    Probability.PMF.iid (shamirSlotSampleSource w desc) n =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind fun rVec =>
          (PMF.uniformOfFintype (Fin n → BitString w)).map fun cVec i =>
            (uVec i, rVec i, cVec i) := by
  have h1 := iid_pair_het (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
    (PMF.uniformOfFintype (BitString w)) n
  have h2 := iid_pair_het (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
      PMF.map (fun c => (r, c)) (PMF.uniformOfFintype (BitString w))) n
  have hsrc : (shamirSlotSampleSource w desc) =
      PMF.map (fun urc : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w =>
          (urc.1, urc.2.1, urc.2.2))
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          PMF.map (fun rc => (u, rc))
            ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
              PMF.map (fun c => (r, c)) (PMF.uniformOfFintype (BitString w)))) := by
    simp [shamirSlotSampleSource, PMF.map, Function.comp_def, PMF.pure_bind]
  symm
  calc (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind (fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind fun rVec =>
          (PMF.uniformOfFintype (Fin n → BitString w)).map fun cVec i =>
            (uVec i, rVec i, cVec i))
      = (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind (fun uVec =>
          PMF.map (fun rcVec : Fin n → (ZMod desc.modulus)ˣ × BitString w =>
              fun i => (uVec i, (rcVec i).1, (rcVec i).2))
            (Probability.PMF.iid ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
              PMF.map (fun c => (r, c)) (PMF.uniformOfFintype (BitString w))) n)) := by
        refine congrArg (PMF.bind _) (funext fun uVec => ?_)
        rw [← Probability.PMF.iid_uniformOfFintype (α := BitString w) n]
        have h1' := congrArg (PMF.map fun uv : (Fin n → (ZMod desc.modulus)ˣ) ×
            (Fin n → BitString w) => fun i => (uVec i, uv.1 i, uv.2 i)) h1
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h1'
        exact h1'
    _ = PMF.map (fun w_1 : Fin n → (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w =>
          fun i => ((w_1 i).1, (w_1 i).2.1, (w_1 i).2.2))
          (Probability.PMF.iid ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
            PMF.map (fun rc => (u, rc))
              ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
                PMF.map (fun c => (r, c)) (PMF.uniformOfFintype (BitString w)))) n) := by
        have h2' := congrArg (PMF.map fun uw => fun i =>
            (uw.1 i, (uw.2 i).1, (uw.2 i).2)) h2
        rw [PMF.map_bind] at h2'
        simp only [PMF.map_comp, Function.comp_def] at h2'
        exact h2'
    _ = Probability.PMF.iid (shamirSlotSampleSource w desc) n := by
        rw [hsrc, Probability.PMF.iid_map]

private def banksOfVals {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool)) : ShamirForkBanks :=
  { y := y
    targetIdx := targetIdx
    uSlots := List.ofFn fun i => zmodUnitToNat (uVec i)
    signNonces := List.ofFn fun i => zmodUnitToNat (rVec i)
    signChals := List.ofFn fun i => List.ofFn (cVec i)
    answers := answers }

private def validH1Slots {B : ℕ} (desc : RSADesc)
    (uVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (st : ShamirSlotState desc.modulus) : Prop :=
  ∀ e ∈ st.h1Table, ∃ h : e.2.1 < B + 1, e.2.2 = uVec ⟨e.2.1, h⟩

private theorem find?_h1_slotToForkState (desc : RSADesc) (st : ShamirSlotState desc.modulus)
    (id : List Bool) :
    List.find? (fun e => e.id == id) (slotToForkState desc st).h1Table =
      (List.find? (fun e => e.1 == id) st.h1Table).map (fun e =>
        { id := e.1, slot := e.2.1, idVal := zmodUnitToNat (e.2.2 ^ desc.e) }) := by
  simp only [slotToForkState, List.find?_map]
  rfl

private theorem drop_ofFn_eq_cons {α : Type} {n i : ℕ} (f : Fin n → α) (hi : i < n) :
    List.drop i (List.ofFn f) = f ⟨i, hi⟩ :: List.drop (i + 1) (List.ofFn f) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_ofFn]

private theorem shamirEnsureId_slotToForkState {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (st : ShamirSlotState desc.modulus) (hused : st.used < B + 1)
    (hv : validH1Slots desc uVec st) (id : List Bool) :
    let res := slotH1Step id (uVec ⟨st.used, hused⟩) st
    ∃ (slot : ℕ) (hslot : slot < B + 1),
      shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
          (slotToForkState desc st) id =
        (slot, zmodUnitToNat (res.1 ^ desc.e), slotToForkState desc res.2) ∧
      res.1 = uVec ⟨slot, hslot⟩ ∧
      validH1Slots desc uVec res.2 := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  have hlt : ∀ u : (ZMod desc.modulus)ˣ, zmodUnitToNat (u ^ desc.e) < desc.modulus :=
    fun u => @zmodUnitToNat_lt desc.modulus ⟨hne0⟩ (u ^ desc.e)
  unfold shamirEnsureId slotH1Step
  rw [find?_h1_slotToForkState]
  cases hf : List.find? (fun e => e.1 == id) st.h1Table with
  | some e =>
    obtain ⟨hsl, heq⟩ := hv e (List.mem_of_find?_eq_some hf)
    refine ⟨e.2.1, hsl, ?_, heq, hv⟩
    simp [hne0, Nat.mod_eq_of_lt (hlt e.2.2)]
  | none =>
    refine ⟨st.used, hused, ?_, rfl, ?_⟩
    · have hlen : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).uSlots.length = B + 1 := by
        simp [banksOfVals]
      have hget : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).uSlots.getD st.used 1 =
          zmodUnitToNat (uVec ⟨st.used, hused⟩) :=
        List.getD_ofFn_of_lt _ hused 1
      have hmod : powMod desc.modulus (zmodUnitToNat (uVec ⟨st.used, hused⟩)) desc.e %
          desc.modulus = zmodUnitToNat ((uVec ⟨st.used, hused⟩) ^ desc.e) := by
        rw [← zmodUnitToNat_pow_e desc (uVec ⟨st.used, hused⟩)]
        exact Nat.mod_eq_of_lt (hlt _)
      have hne : (st.used == B + 1) = false := beq_false_of_ne hused.ne
      have htarget : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).targetIdx = B + 1 := rfl
      simp only [hlen, hused, ↓reduceIte, hne0, hget, htarget, hne, Bool.false_eq_true, hmod,
        slotToForkState]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hused, rfl⟩
      · exact hv e he'

private theorem slotH1Step_counters {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) :
    (slotH1Step k u st).2.count = st.count ∧ (slotH1Step k u st).2.used = st.used := by
  unfold slotH1Step; cases List.find? (fun e => e.1 == k) st.h1Table <;> exact ⟨rfl, rfl⟩

private theorem shamirTypedStep_h1_eq_slot {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (st : ShamirSlotState desc.modulus) (hused : st.used < B + 1)
    (hv : validH1Slots desc uVec st) (req : ShamirOracleOp × List Bool) :
    let val := (uVec ⟨st.used, hused⟩, rVec ⟨st.used, hused⟩, cVec ⟨st.used, hused⟩)
    ((simPresampledSlotOracle w desc val req st).map fun p =>
        (p.1, slotToForkState desc p.2, p.2.count)) =
      PMF.map (fun q => (q.1.1, q.1.2, q.2))
        ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req
          (slotToForkState desc st))).run st.count) := by
  rcases req with ⟨op, word⟩
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  cases op
  · obtain ⟨slot, _, hens, _, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv word
    simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepHashId]
    rw [hens]
    simp only [simPresampledSlotOracle, slotToForkState, slotH1Step_logs, slotH1Step_counters,
      interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def,
      PMF.pure_bind]
  · obtain ⟨slot, _, hens, _, _⟩ := shamirEnsureId_slotToForkState desc uVec rVec cVec
      answers st hused hv (idOfHashPoint word)
    simp only [shamirTypedStep, ↓reduceIte]
    rw [hens]
    simp only [simPresampledSlotOracle, slotToForkState, slotH1Step_logs, slotH1Step_counters]
    cases hf : List.find? (fun e => e.point == word) st.h2Table with
    | some e =>
      simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.map, Function.comp_def, PMF.pure_bind]
    | none =>
      simp only [Option.elim_none, interp_norm, StateT.run_map]
      simp only [OracleComp.countingUniform, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def]
  · obtain ⟨slot, hslot, hens, hres, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv word
    have hne : (slot == B + 1) = false := beq_false_of_ne hslot.ne
    have hget : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).uSlots.getD slot 1 %
        desc.modulus = zmodUnitToNat (slotH1Step word (uVec ⟨st.used, hused⟩) st).1 := by
      have hlt : zmodUnitToNat (slotH1Step word (uVec ⟨st.used, hused⟩) st).1 < desc.modulus :=
        @zmodUnitToNat_lt desc.modulus ⟨hne0⟩ _
      simp only [banksOfVals, List.getD_ofFn_of_lt _ hslot, ← hres, Nat.mod_eq_of_lt hlt]
    have htarget : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).targetIdx = B + 1 := rfl
    simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepExtract]
    rw [hens]
    simp only [simPresampledSlotOracle, htarget, hne, Bool.false_eq_true, ↓reduceIte, hget, hne0,
      slotToForkState, slotH1Step_logs, slotH1Step_counters, interp_norm, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.map, Function.comp_def, PMF.pure_bind]
  · set im := (Decoder.bits.pair Decoder.bits).decode word
    obtain ⟨slot, _, hens, _, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv im.1
    have hr : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).signNonces.getD st.used 1 %
        desc.modulus = zmodUnitToNat (rVec ⟨st.used, hused⟩) := by
      have hlt := @zmodUnitToNat_lt desc.modulus ⟨hne0⟩ (rVec ⟨st.used, hused⟩)
      simp only [banksOfVals, List.getD_ofFn_of_lt _ hused, Nat.mod_eq_of_lt hlt]
    have hc : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).signChals.getD st.used [] =
        List.ofFn (cVec ⟨st.used, hused⟩) :=
      List.getD_ofFn_of_lt _ hused []
    simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepSign]
    rw [hens]
    dsimp only [im]
    simp only [simPresampledSlotOracle, hr, hc, hne0, ↓reduceIte, slotToForkState, slotH1Step_logs,
      slotH1Step_counters, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.map,
      Function.comp_def, PMF.pure_bind]

private theorem simPresampledSlotOracle_preserves {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (st : ShamirSlotState desc.modulus)
    (hused : st.used < B + 1) (hv : validH1Slots desc uVec st)
    (req : ShamirOracleOp × List Bool) {res : List Bool} {st' : ShamirSlotState desc.modulus}
    (hmem : (res, st') ∈ (simPresampledSlotOracle w desc
      (uVec ⟨st.used, hused⟩, rVec ⟨st.used, hused⟩, cVec ⟨st.used, hused⟩) req st).support) :
    st'.used = st.used + 1 ∧ validH1Slots desc uVec st' := by
  have hstep : ∀ id, validH1Slots desc uVec (slotH1Step id (uVec ⟨st.used, hused⟩) st).2 ∧
      (slotH1Step id (uVec ⟨st.used, hused⟩) st).2.used = st.used := fun id => by
    unfold slotH1Step
    cases List.find? (fun e => e.1 == id) st.h1Table with
    | some _ => exact ⟨hv, rfl⟩
    | none =>
      refine ⟨fun e he => ?_, rfl⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hused, rfl⟩
      · exact hv e he'
  rcases req with ⟨op, word⟩
  cases op <;> simp only [simPresampledSlotOracle, slotH1Step_logs] at hmem
  · rw [PMF.mem_support_pure_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hv', hu⟩ := hstep word
    exact ⟨by simp [hu], hv'⟩
  · obtain ⟨hv', hu⟩ := hstep (idOfHashPoint word)
    cases hf : List.find? (fun e => e.point == word) st.h2Table <;> rw [hf] at hmem
    · rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨ch, _, hch⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj hch
      exact ⟨by simp [hu], hv'⟩
    · rw [PMF.mem_support_pure_iff] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact ⟨by simp [hu], hv'⟩
  · rw [PMF.mem_support_pure_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hv', hu⟩ := hstep word
    exact ⟨by simp [hu], hv'⟩
  · rw [PMF.mem_support_pure_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hv', hu⟩ := hstep ((Decoder.bits.pair Decoder.bits).decode word).1
    exact ⟨by simp [hu], hv'⟩

private theorem withSampleList_simPresampled_support {w B m : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w)
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    {α : Type} (prog : OracleComp RawShamirSpec α) (hprog : IsQueryBounded prog m)
    (st : ShamirSlotState desc.modulus) (hused : st.used + m ≤ B)
    (hv : validH1Slots desc uVec st) {a : α} {st' : ShamirSlotState desc.modulus}
    {rem' : List ((ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)}
    (hmem : (a, st', rem') ∈ ((interpret (OracleComp.withSampleList fallback
        (simPresampledSlotOracle w desc)) prog).run
      (st, List.drop st.used (List.ofFn fun i => (uVec i, rVec i, cVec i)))).support) :
    st'.used ≤ st.used + m ∧
      rem' = List.drop st'.used (List.ofFn fun i => (uVec i, rVec i, cVec i)) ∧
      validH1Slots desc uVec st' := by
  induction hprog generalizing st a with
  | pure a₀ n =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact ⟨Nat.le_add_right _ _, rfl, hv⟩
  | liftBind q cont n hc ih =>
    have hlt : st.used < B + 1 := by omega
    have hdrop := drop_ofFn_eq_cons (fun i => (uVec i, rVec i, cVec i)) hlt
    simp only [interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨b, st₁, rem₁⟩, hb, hcont⟩
    dsimp only [StateT.run, OracleComp.withSampleList] at hb
    rw [hdrop, List.headD_cons, List.tail_cons] at hb
    simp only [PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨⟨res, st₁'⟩, hstep, hpair⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hu₁, hv₁⟩ := simPresampledSlotOracle_preserves desc uVec rVec cVec st hlt hv q hstep
    rw [← hu₁] at hcont
    obtain ⟨hle, hrem', hv'⟩ := ih res st₁' (by omega) hv₁ hcont
    exact ⟨by omega, hrem', hv'⟩

private theorem run_withSampleList_simPresampled_eq_typed {w B m : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    {α : Type} (prog : OracleComp RawShamirSpec α) (hprog : IsQueryBounded prog m)
    (st : ShamirSlotState desc.modulus) (hused : st.used + m ≤ B)
    (hv : validH1Slots desc uVec st) :
    PMF.map (fun x => (x.1, slotToForkState desc x.2.1, x.2.1.count))
        ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc))
          prog).run
          (st, List.drop st.used (List.ofFn fun i => (uVec i, rVec i, cVec i)))) =
      (interpret (m := StateT (ShamirForkState × ℕ) PMF) (fun req p =>
          PMF.map (fun q => (q.1.1, q.1.2, q.2))
            ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req p.1)).run p.2))
          prog).run (slotToForkState desc st, st.count) := by
  induction hprog generalizing st with
  | pure a₀ n =>
    simp [interpret_pure, StateT.run_pure, PMF.map, Function.comp_def, PMF.pure_bind]
  | liftBind q cont n hc ih =>
    have hlt : st.used < B + 1 := by omega
    have hdrop := drop_ofFn_eq_cons (fun i => (uVec i, rVec i, cVec i)) hlt
    simp only [interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    have hstep := shamirTypedStep_h1_eq_slot desc uVec rVec cVec answers st hlt hv q
    dsimp only [StateT.run] at hstep ⊢
    rw [← hstep]
    simp only [OracleComp.withSampleList, hdrop, List.headD_cons, List.tail_cons,
      PMF.monad_map_eq_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    obtain ⟨hu₁, hv₁⟩ := simPresampledSlotOracle_preserves desc uVec rVec cVec st hlt hv q hp
    dsimp only [Function.comp_def]
    rw [← hu₁]
    exact ih p.1 p.2 (by omega) hv₁

private theorem interpret_countingUniform_typedStep {α : Type} {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (prog : OracleComp RawShamirSpec α)
    (fst : ShamirForkState) (cnt : ℕ) :
    ((interpret OracleComp.countingUniform
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) pk banks req) prog).run fst)).run
        cnt) =
      PMF.map (fun p => ((p.1, p.2.1), p.2.2))
        ((interpret (m := StateT (ShamirForkState × ℕ) PMF) (fun req q =>
            PMF.map (fun r => (r.1.1, r.1.2, r.2))
              ((interpret OracleComp.countingUniform
                (shamirTypedStep (w := w) pk banks req q.1)).run q.2))
            prog).run (fst, cnt)) := by
  induction prog using OracleComp.induction generalizing fst cnt with
  | pure a =>
    simp [interpret_pure, StateT.run_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    dsimp only [StateT.run]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    exact ih p.1.1 p.1.2 p.2

private def h2TagInv (bound : ℕ) (st : ShamirForkState) : Prop :=
  st.count ≤ bound ∧
    (∀ e ∈ st.h2Table,
      (e.tag = 0 → ∃ im ∈ st.signLog, ∃ t : ℕ, e.point = hashPoint im.1 t im.2) ∧
      (e.tag ≠ 0 → 1 ≤ e.tag ∧ e.tag ≤ st.count))

private theorem h2TagInv_shamirTypedStep {w bound : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (req : ShamirOracleOp × List Bool)
    {st st' : ShamirForkState} {res : List Bool} {cnt' : ℕ} (hinv : h2TagInv bound st)
    (hmem : (res, st', cnt') ∈ (PMF.map (fun p => (p.1.1, p.1.2, p.2))
      ((interpret (OracleComp.countingUniform (Query := List Bool × ℕ × ℕ) (H := BitString w))
        (shamirTypedStep pk banks req st)).run st.count)).support) :
    h2TagInv (bound + 1) st' ∧ cnt' = st'.count := by
  have hext : ∀ id, (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table ∧
      (shamirEnsureId pk banks st id).2.2.signLog = st.signLog ∧
      (shamirEnsureId pk banks st id).2.2.count = st.count := fun id => by
    unfold shamirEnsureId
    cases List.find? (fun e => e.id == id) st.h1Table <;>
      [split_ifs <;> exact ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩]
  have hkeep : ∀ {id} {ex : List (List Bool)} {ab : Bool} {us : ℕ},
      h2TagInv (bound + 1) { (shamirEnsureId pk banks st id).2.2 with
        extractLog := ex, aborted := ab, used := us } ∧
      st.count = (shamirEnsureId pk banks st id).2.2.count := fun {id ex ab us} => by
    obtain ⟨h2, hs, hc⟩ := hext id
    exact ⟨⟨Nat.le_succ_of_le (hc ▸ hinv.1),
      fun e he => by simpa [h2, hs, hc] using hinv.2 e (h2 ▸ he)⟩, hc.symm⟩
  rcases req with ⟨op, word⟩
  cases op <;> simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte] at hmem
  · simp only [interp_norm, StateT.run_pure, shamirForkStep, shamirStepHashId] at hmem
    supp_cases hmem
    exact hkeep
  · obtain ⟨h2, hs, hc⟩ := hext (idOfHashPoint word)
    cases hf : List.find? (fun e => e.point == word)
        (shamirEnsureId pk banks st (idOfHashPoint word)).2.2.h2Table <;> rw [hf] at hmem
    · simp only [Option.elim_none, interp_norm] at hmem
      dsimp only [OracleComp.countingUniform, StateT.run] at hmem
      supp_cases hmem
      refine ⟨⟨by rw [hc]; exact Nat.add_le_add_right hinv.1 1, fun e he => ?_⟩, by simp [hc]⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨fun hz => False.elim (Nat.succ_ne_zero _ hz), fun _ => ⟨Nat.succ_pos _, le_rfl⟩⟩
      · have he'' := hinv.2 e (h2 ▸ he')
        exact ⟨fun hz => by simpa [hs] using he''.1 hz,
          fun hne => ⟨(he''.2 hne).1, by rw [hc]; exact Nat.le_succ_of_le (he''.2 hne).2⟩⟩
    · simp only [Option.elim_some, interp_norm, StateT.run_pure] at hmem
      supp_cases hmem
      exact hkeep
  · simp only [interp_norm, StateT.run_pure, shamirForkStep, shamirStepExtract] at hmem
    supp_cases hmem
    split_ifs <;> exact hkeep
  · simp only [interp_norm, StateT.run_pure, shamirForkStep, shamirStepSign] at hmem
    supp_cases hmem
    set im := (Decoder.bits.pair Decoder.bits).decode word
    obtain ⟨h2, hs, hc⟩ := hext im.1
    refine ⟨⟨Nat.le_succ_of_le (hc ▸ hinv.1), fun e he => ?_⟩, hc.symm⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨fun _ => ⟨im, List.mem_cons_self, _, rfl⟩, fun hne => False.elim (hne rfl)⟩
    · have he'' := hinv.2 e (h2 ▸ he')
      refine ⟨fun hz => ?_, fun hne => by simpa [hc] using he''.2 hne⟩
      rcases he''.1 hz with ⟨im', him', t, hpt⟩
      exact ⟨im', by simp [hs, him'], t, hpt⟩

private theorem h2TagInv_run_typed {w m bound : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {α : Type} (prog : OracleComp RawShamirSpec α) (hprog : IsQueryBounded prog m)
    (st : ShamirForkState) (hinv : h2TagInv bound st)
    {out : α} {st' : ShamirForkState} {cnt' : ℕ}
    (hmem : ((out, st'), cnt') ∈ ((interpret OracleComp.countingUniform
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep (w := w) pk banks req) prog).run st)).run
      st.count).support) :
    h2TagInv (bound + m) st' ∧ cnt' = st'.count := by
  rw [interpret_countingUniform_typedStep] at hmem
  rw [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨out₀, st₀, cnt₀⟩, hmem₀, h⟩
  obtain ⟨rfl, rfl, rfl⟩ : out₀ = out ∧ st₀ = st' ∧ cnt₀ = cnt' := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, h2⟩
  clear h
  induction hprog generalizing st bound with
  | pure a n =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hmem₀
    obtain ⟨_, rfl, rfl⟩ := hmem₀
    exact ⟨⟨Nat.le_add_right_of_le hinv.1, hinv.2⟩, rfl⟩
  | liftBind q cont n hc ih =>
    simp only [interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem₀
    rcases hmem₀ with ⟨⟨res, st₁, cnt₁⟩, hq, hcont⟩
    obtain ⟨hinv₁, hcnt₁⟩ := h2TagInv_shamirTypedStep pk banks q hinv
      (by simpa only [StateT.run] using hq)
    rw [hcnt₁] at hcont
    have ih' := ih res st₁ hinv₁ hcont
    rwa [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc] at ih'

private theorem h2TagInv_shamirTypedFinish_tag_ne_zero {B : ℕ} {st : ShamirForkState}
    (hinv : h2TagInv B st) {id msg sig : List Bool} {e : ShamirForkEntry}
    (hnotSign : !st.signLog.contains (id, msg) = true)
    (hfind : List.find? (fun entry =>
      entry.point == hashPoint id (decodeSig sig).1 msg) st.h2Table = some e) :
    e.tag ≠ 0 := by
  intro hz
  rcases (hinv.2 e (List.mem_of_find?_eq_some hfind)).1 hz with ⟨im, him, t', hpt⟩
  have hbeq := List.find?_some (p := fun entry : ShamirForkEntry =>
    entry.point == hashPoint id (decodeSig sig).1 msg) hfind
  have heq_pt : e.point = hashPoint id (decodeSig sig).1 msg := beq_iff_eq.mp hbeq
  have hinj := @hashPoint_injective (im.1, t', im.2) (id, (decodeSig sig).1, msg)
    (hpt.symm.trans heq_pt)
  obtain ⟨h1, h23⟩ := Prod.mk.inj hinj
  obtain ⟨_, h2⟩ := Prod.mk.inj h23
  have him_eq : im = (id, msg) := Prod.ext h1 h2
  rw [him_eq] at him
  exact absurd him (by simpa using hnotSign)

private theorem realH1Query_slotH1Step {N : ℕ} [NeZero N] (id : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) :
    realH1Query N id ((slotH1Step id u st).2.h1Table.map fun e => (e.1, e.2.2)) =
      PMF.pure ((slotH1Step id u st).1,
        (slotH1Step id u st).2.h1Table.map fun e => (e.1, e.2.2)) := by
  unfold realH1Query slotH1Step
  have hlook : List.lookup id st.h1Table =
      (List.find? (fun e => e.1 == id) st.h1Table).map Prod.snd := by
    rw [List.lookup_eq_map_find?]
    congr 2
    funext e
    simp [eq_comm]
  have hlook' := List.lookup_map_snd st.h1Table Prod.snd id
  cases hf : List.find? (fun e => e.1 == id) st.h1Table with
  | none =>
    have hsome : List.lookup id (((id, st.used, u) :: st.h1Table).map fun e => (e.1, e.2.2)) =
        some u := by simp
    have hm := memoize_of_some (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) _ _ _ hsome
    simp only [PMF.monad_pure_eq_pure] at hm
    simpa [hf] using hm
  | some e =>
    rw [hf] at hlook; simp only [Option.map_some] at hlook
    rw [hlook] at hlook'
    have hm := memoize_of_some (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) _ _ _ hlook'
    simp only [PMF.monad_pure_eq_pure] at hm
    simpa [hf] using hm

private theorem shamirSimFinish_eq_typedFinish {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (out : List Bool × List Bool × List Bool) (st : ShamirSlotState desc.modulus)
    (hused : st.used ≤ B) (hv : validH1Slots desc uVec st)
    (hinv : h2TagInv B (slotToForkState desc st)) :
    ((OracleComp.withSampleList fallback (simPresampledSlotOracle w desc)
        (.hashId, out.1)
        (st, List.drop st.used (List.ofFn fun i => (uVec i, rVec i, cVec i)))).bind
        fun (_, st₂, _) => shamirSimFinishCheck w desc out (slotToSimState st₂)) =
      ((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        (out, slotToForkState desc st))).run st.count).map
        fun run => decide (0 < run.1.2.forkTag) := by
  dsimp only [slotToForkState] at hinv
  have hcnt_le : st.count ≤ B := hinv.1
  have hlt : st.used < B + 1 := Nat.lt_succ_of_le hused
  have hdrop := drop_ofFn_eq_cons (fun i => (uVec i, rVec i, cVec i)) hlt
  obtain ⟨slot, _, hens, _, _⟩ :=
    shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hlt hv out.1
  have hu := @realH1Query_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ out.1
    (uVec ⟨st.used, hlt⟩) st
  have hh1_logs := slotH1Step_logs out.1 (uVec ⟨st.used, hlt⟩) st
  have hh1_cnt := (slotH1Step_counters out.1 (uVec ⟨st.used, hlt⟩) st).1
  simp only [OracleComp.withSampleList, hdrop, List.headD_cons, List.tail_cons,
    simPresampledSlotOracle, PMF.monad_map_eq_map, PMF.pure_map, PMF.pure_bind,
    shamirSimFinishCheck, slotToSimState, hh1_logs]
  rw [hu, shamirTypedFinish]; dsimp only; rw [hens]; dsimp only
  simp only [slotToForkState, hh1_logs, hh1_cnt, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind]
  set pt := hashPoint out.1 (decodeSig out.2.2).1 out.2.1
  have hh2 := lookup_h2_slotToSimState pt st.h2Table
  cases hf : List.find? (fun entry => entry.point == pt) st.h2Table with
  | none =>
    rw [hf] at hh2; simp only [Option.map_none] at hh2
    rw [realH2Query, memoize_of_none _ _ _ hh2]
    dsimp only [pt] at hf
    simp only [Option.elim_none, interp_norm, StateT.run_map]
    simp only [BitString.uniformList, OracleComp.countingUniform, StateT.run,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind, Bool.not_false, Bool.true_and]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    cases verifyWord desc.publicKey
      (zmodUnitToNat ((slotH1Step out.1 (uVec ⟨st.used, hlt⟩) st).1 ^ desc.e))
      (challengeVal (List.ofFn ch)) out.2.2 &&
      !st.extractLog.contains out.1 && !st.signLog.contains (out.1, out.2.1) <;> simp [hcnt_le]
  | some e =>
    rw [hf] at hh2; simp only [Option.map_some] at hh2
    rw [realH2Query, memoize_of_some _ _ _ _ hh2]
    dsimp only [pt] at hf
    simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.map, Function.comp_def, Bool.not_false, Bool.true_and]
    by_cases hsgn : !st.signLog.contains (out.1, out.2.1) = true
    · have hne : e.tag ≠ 0 := h2TagInv_shamirTypedFinish_tag_ne_zero hinv hsgn hf
      have hbounds := (hinv.2 e (List.mem_of_find?_eq_some hf)).2 hne
      dsimp only at hbounds
      have hpos : (if e.tag = 0 then (none : Option ℕ) else some (e.tag - 1)).elim 0 (· + 1) =
          e.tag := by simp [hne]; omega
      have h1 : decide (0 < e.tag) = true := decide_eq_true hbounds.1
      have h2 : decide (e.tag ≤ B + 1) = true := decide_eq_true (by omega)
      have h3 : decide (e.tag ≤ st.count) = true := decide_eq_true hbounds.2
      simp only [hpos, h1, h2, h3, Bool.and_true]
      cases verifyWord desc.publicKey
        (zmodUnitToNat ((slotH1Step out.1 (uVec ⟨st.used, hlt⟩) st).1 ^ desc.e))
        (challengeVal e.challenge) out.2.2 &&
        !st.extractLog.contains out.1 && !st.signLog.contains (out.1, out.2.1) <;> simp [h1]
    · have hmem : (out.1, out.2.1) ∈ st.signLog := List.contains_iff_mem.mp
        (by cases h : st.signLog.contains (out.1, out.2.1) <;> simp_all)
      simp [hmem]

private theorem hop5_fixed_vals_branch_eq {w B : ℕ} (desc : RSADesc) (answers : List (List Bool))
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) :
    let st0 : ShamirSlotState desc.modulus := ⟨[], [], [], [], 0, 0⟩
    let banks := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
    ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc)) prog).run
        (st0, List.ofFn fun i => (uVec i, rVec i, cVec i))).bind (fun p =>
          ((OracleComp.withSampleList fallback (simPresampledSlotOracle w desc)
            (.hashId, p.1.1)).run p.2).bind fun q =>
            shamirSimFinishCheck w desc p.1 (slotToSimState q.2.1)) =
      (PMF.map (fun x => (x.1, slotToForkState desc x.2.1, x.2.1.count))
          ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc))
            prog).run (st0, List.ofFn fun i => (uVec i, rVec i, cVec i)))).bind fun q =>
        ((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          banks (q.1, q.2.1))).run q.2.2).map fun run => decide (0 < run.1.2.forkTag) := by
  intro st0 banks
  let fst0 : ShamirForkState := ⟨[], [], [], [], false, 0, 0⟩
  have hv0 : validH1Slots desc uVec st0 := fun _ h => by cases h
  have hinv0 : h2TagInv 0 fst0 := ⟨le_rfl, fun _ h => by cases h⟩
  have hrun := run_withSampleList_simPresampled_eq_typed (w := w) desc uVec rVec cVec answers
    fallback prog hprog st0 (by simp [st0]) hv0
  have hmap := interpret_countingUniform_typedStep (w := w) desc.publicKey banks prog fst0 0
  rw [PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  obtain ⟨hused, hrem, hv⟩ := withSampleList_simPresampled_support desc uVec rVec cVec fallback
    prog hprog st0 (by simp [st0]) hv0 (by simpa [st0] using hp)
  have hp' : (p.1, slotToForkState desc p.2.1, p.2.1.count) ∈
      (PMF.map (fun x => (x.1, slotToForkState desc x.2.1, x.2.1.count))
        ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc))
          prog).run (st0, List.drop st0.used (List.ofFn fun i =>
            (uVec i, rVec i, cVec i))))).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨p, by simpa [st0] using hp, rfl⟩
  rw [hrun] at hp'
  have hmem_cu : ((p.1, slotToForkState desc p.2.1), p.2.1.count) ∈
      ((interpret OracleComp.countingUniform
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) desc.publicKey banks req) prog).run fst0)).run
          0).support := by
    rw [hmap]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hp', rfl⟩
  obtain ⟨hinv, _⟩ := h2TagInv_run_typed desc.publicKey banks prog hprog fst0 hinv0 hmem_cu
  rw [show p.2 = (p.2.1, List.drop p.2.1.used (List.ofFn fun i => (uVec i, rVec i, cVec i))) from
    Prod.ext rfl hrem]
  exact shamirSimFinish_eq_typedFinish desc uVec rVec cVec answers fallback p.1 p.2.1
    (by simpa [st0] using hused) hv (by simpa using hinv)

private theorem hop5_fixed_vals_eq_typed {w B : ℕ} (desc : RSADesc) (answers : List (List Bool))
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) :
    ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc))
        (withFinishH1 prog)).run
        (⟨[], [], [], [], 0, 0⟩, List.ofFn fun i => (uVec i, rVec i, cVec i))).bind
      (fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2.1)) =
      ((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
            (fun req => shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run
            ⟨[], [], [], [], false, 0, 0⟩).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
        fun run => decide (0 < run.1.2.forkTag) := by
  let st0 : ShamirSlotState desc.modulus := ⟨[], [], [], [], 0, 0⟩
  let fst0 : ShamirForkState := ⟨[], [], [], [], false, 0, 0⟩
  let banks := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
  have hv0 : validH1Slots desc uVec st0 := fun _ h => by cases h
  have hrun := run_withSampleList_simPresampled_eq_typed (w := w) desc uVec rVec cVec
    answers fallback prog hprog st0 (by simp [st0]) hv0
  dsimp only [st0] at hrun
  rw [List.drop_zero] at hrun
  have hmap := interpret_countingUniform_typedStep (w := w) desc.publicKey banks prog fst0 0
  rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind,
    Probability.PMF.monad_bind_eq_bind, PMF.map_bind, hmap, PMF.bind_map]
  simp only [withFinishH1, interpret_bind, interpret_query, interpret_pure, StateT.run_bind,
    StateT.run_pure, Probability.PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  rw [hop5_fixed_vals_branch_eq desc answers uVec rVec cVec fallback prog hprog, hrun]
  rfl

private theorem hop5_simOverwrite_eq_noTargetTyped {w B : ℕ} (desc : RSADesc)
    (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) :
    ((interpret (simOverwriteOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
        fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
          fun rVec =>
          (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
            ((interpret OracleComp.countingUniform (
              ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                  (fun req => shamirTypedStep (w := w) desc.publicKey
                    (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run
                  ⟨[], [], [], [], false, 0, 0⟩).bind
                (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
              fun run => decide (0 < run.1.2.forkTag) := by
  let st0 : ShamirSlotState desc.modulus := ⟨[], [], [], [], 0, 0⟩
  let fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w :=
    (1, 1, fun _ => false)
  have hpre := (isQueryBounded_withFinishH1 hprog).run_interpret_presample
    (shamirSlotSampleSource w desc) fallback (simPresampledSlotOracle w desc) st0
  have hpre' : ((Probability.PMF.iid (shamirSlotSampleSource w desc) (B + 1)).bind
      fun f => ((interpret (OracleComp.withSampleList fallback
        (simPresampledSlotOracle w desc)) (withFinishH1 prog)).run (st0, List.ofFn f)).bind
        fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2.1)) =
      ((interpret (simSlotOracle w desc) (withFinishH1 prog)).run st0).bind
        fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2) := by
    have hbind := congrArg (fun m => m.bind fun p =>
      shamirSimFinishCheck w desc p.1 (slotToSimState p.2)) hpre
    have hsim : (fun q state => (shamirSlotSampleSource w desc).bind fun value =>
        simPresampledSlotOracle w desc value q state) = simSlotOracle w desc := rfl
    rw [hsim] at hbind
    simpa only [pmf_norm, Function.comp_def] using hbind
  rw [simOverwrite_withFinishH1, show (⟨[], [], [], []⟩ : ShamirOracleState desc.modulus) =
    slotToSimState st0 from rfl, ← simOverwrite_eq_simSlotOracle desc (withFinishH1 prog) st0,
    ← hpre', iid_shamirSlotSampleSource_eq w desc (B + 1)]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun uVec =>
    congrArg (PMF.bind _) (funext fun rVec =>
      congrArg (PMF.bind _) (funext fun cVec => ?_)))
  exact hop5_fixed_vals_eq_typed desc answers uVec rVec cVec fallback prog hprog

/-! ### Game hop 6: guessing the target identity slot and embedding `y = x ^ e` -/

private noncomputable def shiftUnitAt {N B : ℕ} (k : Fin (B + 1)) (x : (ZMod N)ˣ)
    (uVec : Fin (B + 1) → (ZMod N)ˣ) : Fin (B + 1) → (ZMod N)ˣ :=
  fun i => if i = k then uVec k * x⁻¹ else uVec i

private noncomputable def shiftUnitEquiv {N B : ℕ} (k : Fin (B + 1)) (x : (ZMod N)ˣ) :
    (Fin (B + 1) → (ZMod N)ˣ) ≃ (Fin (B + 1) → (ZMod N)ˣ) where
  toFun := shiftUnitAt k x
  invFun := shiftUnitAt k x⁻¹
  left_inv u := by funext i; by_cases hi : i = k <;> simp [shiftUnitAt, hi]
  right_inv u := by funext i; by_cases hi : i = k <;> simp [shiftUnitAt, hi]

private theorem iid_map_shiftUnitAt {N B : ℕ} [NeZero N] (k : Fin (B + 1)) (x : (ZMod N)ˣ) :
    (Probability.PMF.iid (PMF.uniformOfFintype (ZMod N)ˣ) (B + 1)).map (shiftUnitAt k x) =
      Probability.PMF.iid (PMF.uniformOfFintype (ZMod N)ˣ) (B + 1) := by
  rw [Probability.PMF.iid_uniformOfFintype]
  exact Probability.PMF.uniformOfFintype_map_equiv (shiftUnitEquiv k x)

private theorem zmodUnitToNat_shiftUnitAt_pow_e (desc : RSADesc) {B : ℕ}
    (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (uVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (slot : ℕ) (hslot : slot < B + 1) :
    (if slot == k.val then
        (zmodUnitToNat (x ^ desc.e) * powMod desc.modulus
          (zmodUnitToNat (shiftUnitAt k x uVec ⟨slot, hslot⟩)) desc.e) % desc.modulus
      else
        powMod desc.modulus
          (zmodUnitToNat (shiftUnitAt k x uVec ⟨slot, hslot⟩)) desc.e % desc.modulus) =
      powMod desc.modulus (zmodUnitToNat (uVec ⟨slot, hslot⟩)) desc.e % desc.modulus := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  have : NeZero desc.modulus := ⟨hne0⟩
  by_cases hs : slot = k.val
  · have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) = k := Fin.ext hs
    simp only [beq_iff_eq.mpr hs, ↓reduceIte, hfin, shiftUnitAt]
    rw [← zmodUnitToNat_pow_e desc (uVec k * x⁻¹), ← zmodUnitToNat_pow_e desc (uVec k),
      Nat.mod_eq_of_lt (@zmodUnitToNat_lt desc.modulus ⟨hne0⟩ _)]
    have hprod : x ^ desc.e * (uVec k * x⁻¹) ^ desc.e = uVec k ^ desc.e := by
      rw [mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    have hval := congrArg (fun u : (ZMod desc.modulus)ˣ => ZMod.val (u : ZMod desc.modulus)) hprod
    simp only [Units.val_mul, ZMod.val_mul] at hval
    simpa [zmodUnitToNat, hne0] using hval
  · have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) ≠ k := fun h => hs (congrArg Fin.val h)
    simp [beq_false_of_ne hs, shiftUnitAt, hfin]

private theorem shamirEnsureId_target_eq {w B : ℕ} (desc : RSADesc) (k : Fin (B + 1))
    (x : (ZMod desc.modulus)ˣ) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (st : ShamirForkState) (hused : st.used < B + 1) (id : List Bool) :
    shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id =
      shamirEnsureId desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
        (shiftUnitAt k x uVec) rVec cVec answers) st id := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  unfold shamirEnsureId
  cases st.h1Table.find? (fun entry => entry.id == id) with
  | some _ => rfl
  | none =>
    have hne : (st.used == B + 1) = false := beq_false_of_ne hused.ne
    have hmul := zmodUnitToNat_shiftUnitAt_pow_e desc k x uVec st.used hused
    dsimp only [banksOfVals] at *
    have hget1 : (List.ofFn fun i : Fin (B + 1) => zmodUnitToNat (uVec i)).getD st.used 1 =
        zmodUnitToNat (uVec ⟨st.used, hused⟩) :=
      List.getD_ofFn_of_lt _ hused 1
    have hget2 : (List.ofFn fun i : Fin (B + 1) =>
        zmodUnitToNat (shiftUnitAt k x uVec i)).getD st.used 1 =
        zmodUnitToNat (shiftUnitAt k x uVec ⟨st.used, hused⟩) :=
      List.getD_ofFn_of_lt _ hused 1
    simp only [List.length_ofFn, hused, ↓reduceIte, hne0, hget1, hget2, hne, Bool.false_eq_true]
    rw [hmul]

private structure ShamirSlotInv (B : ℕ) (st : ShamirForkState) : Prop where
  used_le : st.used ≤ B
  h1_slots_lt : ∀ e ∈ st.h1Table, e.slot < st.used
  h1_slot_inj : ∀ e₁ ∈ st.h1Table, ∀ e₂ ∈ st.h1Table, e₁.slot = e₂.slot → e₁.id = e₂.id
  h1_id_inj : ∀ e₁ ∈ st.h1Table, ∀ e₂ ∈ st.h1Table, e₁.id = e₂.id → e₁.slot = e₂.slot
  extract_mem : ∀ id ∈ st.extractLog, ∃ e ∈ st.h1Table, e.id = id
  not_aborted : st.aborted = false

private def noSlotExtract (k : ℕ) (st : ShamirForkState) : Prop :=
  ∀ e ∈ st.h1Table, e.slot = k → e.id ∉ st.extractLog

private theorem shamirEnsureId_slotInv {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1)
    (id : List Bool) :
    let banks := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
    let ens := shamirEnsureId desc.publicKey banks st id
    ens.1 < B + 1 ∧
      (∃ e ∈ ens.2.2.h1Table, e.id = id ∧ e.slot = ens.1) ∧
      ens.2.2.used = st.used ∧ ens.2.2.extractLog = st.extractLog ∧
      ens.2.2.aborted = st.aborted ∧
      (∀ e ∈ ens.2.2.h1Table, e.slot < st.used + 1) ∧
      (∀ e₁ ∈ ens.2.2.h1Table, ∀ e₂ ∈ ens.2.2.h1Table, e₁.slot = e₂.slot → e₁.id = e₂.id) ∧
      (∀ e₁ ∈ ens.2.2.h1Table, ∀ e₂ ∈ ens.2.2.h1Table, e₁.id = e₂.id → e₁.slot = e₂.slot) ∧
      (∀ id' ∈ ens.2.2.extractLog, ∃ e ∈ ens.2.2.h1Table, e.id = id') ∧
      (∀ e ∈ st.h1Table, e ∈ ens.2.2.h1Table) := by
  dsimp only
  unfold shamirEnsureId
  cases hf : st.h1Table.find? (fun entry => entry.id == id) with
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hid : e.id = id := beq_iff_eq.mp (List.find?_some (p := fun entry : ShamirH1Entry =>
      entry.id == id) hf)
    refine ⟨(hinv.h1_slots_lt e he).trans hused, ⟨e, he, hid, rfl⟩, rfl, rfl, rfl,
      fun e' he' => (hinv.h1_slots_lt e' he').trans (Nat.lt_succ_self _),
      hinv.h1_slot_inj, hinv.h1_id_inj, hinv.extract_mem, fun _ h => h⟩
  | none =>
    have hlen : (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).uSlots.length = B + 1 := by
      simp [banksOfVals]
    simp only [hlen, hused, ↓reduceIte]
    have hno : ∀ e ∈ st.h1Table, e.id ≠ id := fun e he heq => by
      have hnone := List.find?_eq_none.mp hf e he
      simp [heq] at hnone
    refine ⟨hused, ⟨_, List.mem_cons_self, rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Nat.lt_succ_self _
      · exact (hinv.h1_slots_lt e he').trans (Nat.lt_succ_self _)
    · intro e₁ he₁ e₂ he₂ hs
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
        rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact False.elim ((hinv.h1_slots_lt e₂ he₂').ne hs.symm)
      · exact False.elim ((hinv.h1_slots_lt e₁ he₁').ne hs)
      · exact hinv.h1_slot_inj e₁ he₁' e₂ he₂' hs
    · intro e₁ he₁ e₂ he₂ hi
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
        rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact False.elim (hno e₂ he₂' hi.symm)
      · exact False.elim (hno e₁ he₁' hi)
      · exact hinv.h1_id_inj e₁ he₁' e₂ he₂' hi
    · intro id' hid'
      obtain ⟨e, he, hid⟩ := hinv.extract_mem id' hid'
      exact ⟨e, List.mem_cons_of_mem _ he, hid⟩
    · intro e he
      exact List.mem_cons_of_mem _ he

private theorem shamirTypedStep_extract_noTarget_slotInv {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (k : ℕ) (word : List Bool) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) {cnt : ℕ}
    {res : List Bool} {st' : ShamirForkState} {cnt' : ℕ}
    (hmem : ((res, st'), cnt') ∈ ((interpret OracleComp.countingUniform
      (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        (.extract, word) st)).run cnt).support) :
    ShamirSlotInv (B + 1) st' ∧ st'.used = st.used + 1 ∧
      (¬ noSlotExtract k st → ¬ noSlotExtract k st') := by
  obtain ⟨hslot, hemem, hu, hex, hab, hsl, hinj1, hinj2, hext, hsub⟩ :=
    shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused word
  have hne_tar : ((shamirEnsureId desc.publicKey
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st word).1 ==
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).targetIdx) = false :=
    beq_false_of_ne hslot.ne
  simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepExtract] at hmem
  simp only [hne_tar, Bool.false_eq_true, ↓reduceIte, interp_norm, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  obtain ⟨⟨_, rfl⟩, _⟩ := hmem
  refine ⟨⟨by dsimp only; rw [hu]; exact hused, by simpa [hu] using hsl, hinj1, hinj2,
    fun id' hid' => ?_, by simpa [hab] using hinv.not_aborted⟩,
    by simp [hu], fun hbad hnse => hbad fun e he hs => ?_⟩
  · rcases List.mem_cons.mp hid' with rfl | hid''
    · obtain ⟨e₀, he₀, hid₀, _⟩ := hemem; exact ⟨e₀, he₀, hid₀⟩
    · exact hext id' (hex ▸ hid'')
  · exact fun hin => hnse e (hsub e he) hs (List.mem_cons_of_mem _ (hex ▸ hin))

private theorem shamirTypedStep_noTarget_slotInv {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (k : ℕ) (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) {cnt : ℕ}
    {res : List Bool} {st' : ShamirForkState} {cnt' : ℕ}
    (hmem : ((res, st'), cnt') ∈ ((interpret OracleComp.countingUniform
      (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req st)).run cnt).support) :
    ShamirSlotInv (B + 1) st' ∧ st'.used = st.used + 1 ∧
      (¬ noSlotExtract k st → ¬ noSlotExtract k st') := by
  have hkeep : ∀ (id : List Bool) (st' : ShamirForkState),
      st'.h1Table = (shamirEnsureId desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id).2.2.h1Table →
      st'.extractLog = (shamirEnsureId desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id).2.2.extractLog →
      st'.aborted = (shamirEnsureId desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id).2.2.aborted →
      st'.used = (shamirEnsureId desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id).2.2.used + 1 →
      ShamirSlotInv (B + 1) st' ∧ st'.used = st.used + 1 ∧
        (¬ noSlotExtract k st → ¬ noSlotExtract k st') := by
    intro id st' hh1 hex hab huse
    obtain ⟨_, _, hu, hex0, hab0, hsl, hinj1, hinj2, hext, hsub⟩ :=
      shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused id
    have hused' : st'.used = st.used + 1 := huse.trans (congrArg (· + 1) hu)
    refine ⟨⟨hused'.trans_le hused, fun e he => by simpa [hused'] using hsl e (hh1 ▸ he),
      fun e₁ he₁ e₂ he₂ => hinj1 e₁ (hh1 ▸ he₁) e₂ (hh1 ▸ he₂),
      fun e₁ he₁ e₂ he₂ => hinj2 e₁ (hh1 ▸ he₁) e₂ (hh1 ▸ he₂),
      fun id' hid' => ?_, hab.trans (hab0.trans hinv.not_aborted)⟩,
      hused', fun hbad hnse => hbad fun e he hs => ?_⟩
    · obtain ⟨e, he, hid⟩ := hext id' (hex ▸ hid')
      exact ⟨e, hh1 ▸ he, hid⟩
    · exact by simpa [hex, hex0] using hnse e (hh1 ▸ hsub e he) hs
  rcases req with ⟨op, word⟩
  cases op
  · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, interp_norm, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, shamirForkStep, shamirStepHashId,
      Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, _⟩ := hmem
    exact hkeep word _ rfl rfl rfl rfl
  · simp only [shamirTypedStep, ↓reduceIte] at hmem
    cases hf : (shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        st (idOfHashPoint word)).2.2.h2Table.find? (fun entry => entry.point == word) with
    | some e =>
      rw [hf] at hmem
      simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨_, rfl⟩, _⟩ := hmem
      exact hkeep (idOfHashPoint word) _ rfl rfl rfl rfl
    | none =>
      rw [hf] at hmem
      simp only [Option.elim_none, interp_norm, StateT.run_map] at hmem
      simp only [OracleComp.countingUniform, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨ch, _, hch⟩
      simp only [Prod.mk.injEq] at hch
      obtain ⟨⟨_, rfl⟩, _⟩ := hch
      exact hkeep (idOfHashPoint word) _ rfl rfl rfl rfl
  · exact shamirTypedStep_extract_noTarget_slotInv desc uVec rVec cVec answers k word st hinv
      hused hmem
  · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, interp_norm, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, shamirForkStep, shamirStepSign,
      Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, _⟩ := hmem
    exact hkeep ((Decoder.bits.pair Decoder.bits).decode word).1 _ rfl rfl rfl rfl

private theorem shamirEnsureId_noSlotExtract {w B : ℕ} (desc : RSADesc) (k : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1)
    (hnse : noSlotExtract k st) (id : List Bool) :
    noSlotExtract k (shamirEnsureId desc.publicKey
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st id).2.2 := by
  let banksA := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
  intro e he hs hex
  obtain ⟨_, _, _, hext, _, _, _, _, _, _⟩ :=
    shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused id
  have hex' : e.id ∈ st.extractLog := hext ▸ hex
  obtain ⟨e₀, he₀, hid₀⟩ := hinv.extract_mem e.id hex'
  unfold shamirEnsureId at he
  cases hf : st.h1Table.find? (fun entry => entry.id == id) with
  | some _ => rw [hf] at he; exact hnse e he hs hex'
  | none =>
    have hlen : banksA.uSlots.length = B + 1 := by simp [banksA, banksOfVals]
    rw [hf, hlen] at he
    simp only [hused, ↓reduceIte] at he
    rcases List.mem_cons.mp he with rfl | he'
    · have hnone := List.find?_eq_none.mp hf e₀ he₀
      simp [hid₀] at hnone
    · exact hnse e he' hs hex'

private theorem shamirTypedStep_extract_target_or_bad {w B : ℕ} (desc : RSADesc)
    (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (word : List Bool) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1)
    (hpres : noSlotExtract k.val (shamirEnsureId desc.publicKey
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st word).2.2)
    (cnt : ℕ) :
    ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) (.extract, word) st)).run cnt =
      (interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
          (shiftUnitAt k x uVec) rVec cVec answers) (.extract, word) st)).run cnt ∧
      ∀ p ∈ ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        (.extract, word) st)).run cnt).support,
        noSlotExtract k.val p.1.2) ∨
    (∀ p ∈ ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        (.extract, word) st)).run cnt).support,
        ¬ noSlotExtract k.val p.1.2) := by
  let banksA := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
  let banksB := banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val (shiftUnitAt k x uVec)
    rVec cVec answers
  obtain ⟨hslot, ⟨e₀, he₀, hid₀, hs₀⟩, _, hext, _, _, _, hinj2, _, _⟩ :=
    shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused word
  set slot := (shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
    st word).1
  have hneA : ((shamirEnsureId desc.publicKey
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st word).1 ==
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers).targetIdx) = false :=
    beq_false_of_ne hslot.ne
  by_cases hsk : slot = k.val
  · refine Or.inr fun p hp => ?_
    simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepExtract] at hp
    simp only [hneA, Bool.false_eq_true, ↓reduceIte, interp_norm, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
    rw [congrArg (fun q => q.1.2) hp]
    dsimp only
    intro hbad
    exact hbad e₀ he₀ (hs₀.trans hsk) (hid₀ ▸ List.mem_cons_self)
  · have hneB : ((shamirEnsureId desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
          (shiftUnitAt k x uVec) rVec cVec answers) st word).1 ==
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
          (shiftUnitAt k x uVec) rVec cVec answers).targetIdx) = false := by
      rw [← shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused word]
      exact beq_false_of_ne hsk
    refine Or.inl ⟨?_, fun p hp => ?_⟩
    · have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) ≠ k := fun h => hsk (congrArg Fin.val h)
      have huget : banksB.uSlots.getD slot 1 = banksA.uSlots.getD slot 1 := by
        simp only [banksA, banksB, banksOfVals, List.getD_ofFn_of_lt _ hslot, shiftUnitAt, hfin,
          ↓reduceIte]
      simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepExtract]
      simp only [hneA, hneB, Bool.false_eq_true, ↓reduceIte]
      rw [← shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused word]
      simp only [slot] at huget
      rw [huget]
    · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepExtract] at hp
      simp only [hneA, Bool.false_eq_true, ↓reduceIte, interp_norm, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
      rw [congrArg (fun q => q.1.2) hp]
      dsimp only
      intro e he hs hex
      rcases List.mem_cons.mp hex with hword | hex'
      · have heq_s := hinj2 e he e₀ he₀ (hword.trans hid₀.symm)
        exact hsk (hs₀.symm.trans (heq_s.symm.trans hs))
      · exact hpres e he hs (hext.symm ▸ hex')

private theorem shamirTypedStep_target_step_or_bad {w B : ℕ} (desc : RSADesc)
    (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) (hnse : noSlotExtract k.val st)
    (cnt : ℕ) :
    ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req st)).run cnt =
      (interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
          (shiftUnitAt k x uVec) rVec cVec answers) req st)).run cnt ∧
      ∀ p ∈ ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req st)).run cnt).support,
        noSlotExtract k.val p.1.2) ∨
    (∀ p ∈ ((interpret OracleComp.countingUniform (shamirTypedStep (w := w) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req st)).run cnt).support,
        ¬ noSlotExtract k.val p.1.2) := by
  let banksA := banksOfVals desc 0 (B + 1) uVec rVec cVec answers
  have hpres_nse := shamirEnsureId_noSlotExtract desc k.val uVec rVec cVec answers st hinv hused
    hnse
  rcases req with ⟨op, word⟩
  cases op
  · refine Or.inl ⟨?_, fun p hp => ?_⟩
    · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepHashId,
        shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused word]
    · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepHashId,
        interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
      rw [congrArg (fun q => q.1.2) hp]
      exact hpres_nse word
  · refine Or.inl ⟨?_, fun p hp => ?_⟩
    · simp only [shamirTypedStep, ↓reduceIte]
      rw [shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused (idOfHashPoint word)]
    · simp only [shamirTypedStep, ↓reduceIte] at hp
      cases hf : (shamirEnsureId desc.publicKey banksA st (idOfHashPoint word)).2.2.h2Table.find?
          (fun entry => entry.point == word) with
      | some e =>
        rw [hf] at hp
        simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.mem_support_pure_iff] at hp
        rw [congrArg (fun q => q.1.2) hp]
        exact hpres_nse (idOfHashPoint word)
      | none =>
        rw [hf] at hp
        simp only [Option.elim_none, interp_norm, StateT.run_map] at hp
        simp only [OracleComp.countingUniform, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
          Function.comp_def, PMF.mem_support_map_iff] at hp
        rcases hp with ⟨ch, _, rfl⟩
        exact hpres_nse (idOfHashPoint word)
  · exact shamirTypedStep_extract_target_or_bad desc k x uVec rVec cVec answers word st hinv
      hused (hpres_nse word) cnt
  · refine Or.inl ⟨?_, fun p hp => ?_⟩
    · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepSign]
      rw [← shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused
        ((Decoder.bits.pair Decoder.bits).decode word).1]
      rfl
    · simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep, shamirStepSign,
        interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
      rw [congrArg (fun q => q.1.2) hp]
      exact hpres_nse ((Decoder.bits.pair Decoder.bits).decode word).1

private theorem shamirTypedFinish_noSlotExtract_eq {w B : ℕ} (desc : RSADesc) (k : Fin (B + 1))
    (x : (ZMod desc.modulus)ˣ) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (out : List Bool × List Bool × List Bool) (st : ShamirForkState) (hused : st.used < B + 1) :
    (interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) (out, st))) =
      interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1) desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
          (shiftUnitAt k x uVec) rVec cVec answers) (out, st)) := by
  unfold shamirTypedFinish
  dsimp only
  rw [shamirEnsureId_target_eq desc k x uVec rVec cVec answers st hused out.1]

private theorem shamirTypedFinish_support_fields {w B : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (out : List Bool × List Bool × List Bool) (st : ShamirForkState) (cnt : ℕ) {run}
    (hrun : run ∈ ((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1)
      desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
      (out, st))).run cnt).support) :
    let ens := shamirEnsureId desc.publicKey
      (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st out.1
    run.1.2.slot = ens.1 ∧
      (0 < run.1.2.forkTag → (!ens.2.2.extractLog.contains out.1) = true) := by
  dsimp only [shamirTypedFinish] at hrun
  set ens := shamirEnsureId desc.publicKey
    (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st out.1
  cases hf : ens.2.2.h2Table.find?
      (fun entry => entry.point == hashPoint out.1 (decodeSig out.2.2).1 out.2.1) with
  | some entry =>
    rw [hf] at hrun
    simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hrun
    subst hrun
    refine ⟨rfl, fun hpos => ?_⟩
    by_contra hfalse
    simp_all
  | none =>
    rw [hf] at hrun
    simp only [Option.elim_none, interp_norm, StateT.run_map] at hrun
    simp only [OracleComp.countingUniform, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
      Function.comp_def, PMF.mem_support_map_iff] at hrun
    rcases hrun with ⟨ch, _, rfl⟩
    refine ⟨rfl, fun hpos => ?_⟩
    by_contra hfalse
    simp_all

private theorem shamirTypedFinish_bad_slot_zero {w B : ℕ} (desc : RSADesc) (k : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (out : List Bool × List Bool × List Bool) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) (hbad : ¬ noSlotExtract k st)
    (cnt : ℕ) :
    (((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1) desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) (out, st))).run cnt).map
        fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k)) true = 0 := by
  have hmem0 : ∀ run ∈ ((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1)
      desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
      (out, st))).run cnt).support, decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k) = false := by
    obtain ⟨e₀, he₀, hs₀, hext₀⟩ : ∃ e ∈ st.h1Table, e.slot = k ∧ e.id ∈ st.extractLog := by
      by_contra hnone
      exact hbad fun e he hs hex => hnone ⟨e, he, hs, hex⟩
    obtain ⟨_, ⟨e₁, he₁, hid₁, hsl₁⟩, _, hext, _, _, hinj1, _, _, hsub⟩ :=
      shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused out.1
    intro run hrun
    obtain ⟨hslot, hpos_not⟩ :=
      shamirTypedFinish_support_fields desc uVec rVec cVec answers out st cnt hrun
    rw [decide_eq_false_iff_not]
    rintro ⟨hpos, hsk'⟩
    have hsk : (shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        st out.1).1 = k := hslot.symm.trans hsk'
    have hid_eq : e₁.id = e₀.id :=
      hinj1 e₁ he₁ e₀ (hsub e₀ he₀) (hsl₁.trans (hsk.trans hs₀.symm))
    have hout_mem : out.1 ∈ (shamirEnsureId desc.publicKey
        (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) st out.1).2.2.extractLog :=
      hext.symm ▸ hid₁ ▸ hid_eq ▸ hext₀
    have hfalse := hpos_not hpos
    rw [List.contains_iff_mem.mpr hout_mem] at hfalse
    simp at hfalse
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro run
  by_cases hr : run ∈ ((interpret OracleComp.countingUniform (shamirTypedFinish (w := w) (B + 1)
      desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
      (out, st))).run cnt).support
  · simp [hmem0 run hr]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hr
    simp [hr]

private theorem hop6_bad_run_zero {w B m : ℕ} (desc : RSADesc) (k : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used + m ≤ B)
    (hbad : ¬ noSlotExtract k st) (cnt : ℕ) :
    (((interpret OracleComp.countingUniform (
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
        (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run cnt).map
      fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k)) true = 0 := by
  induction hprog generalizing st cnt with
  | pure a n =>
    simp only [interpret_pure, StateT.run_pure, PFunctor.FreeM.bind_eq_bind, pure_bind]
    exact shamirTypedFinish_bad_slot_zero desc k uVec rVec cVec answers a st hinv
      (by omega) hbad cnt
  | liftBind q cont n hc ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      bind_assoc]
    simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    rintro ⟨⟨res₁, st₁⟩, cnt₁⟩
    by_cases hp : ((res₁, st₁), cnt₁) ∈ ((interpret OracleComp.countingUniform (shamirTypedStep
        (w := w) desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q st)).run
        cnt).support
    · obtain ⟨hinv₁, hu₁, hbad₁⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
        k q st hinv (by omega) hp
      have ih' := ih res₁ st₁ hinv₁ (by omega) (hbad₁ hbad) cnt₁
      simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind,
        Probability.PMF.monad_bind_eq_bind, PMF.map_bind] at ih'
      rw [ih', mul_zero]
    · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
      exact mul_eq_zero.mpr (Or.inl (by simpa [StateT.run] using hp))

private theorem hop6_fixed_slot_le {w B m : ℕ} (desc : RSADesc) (k : Fin (B + 1))
    (x : (ZMod desc.modulus)ˣ) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used + m ≤ B)
    (hnse : noSlotExtract k.val st) (cnt : ℕ) :
    (((interpret OracleComp.countingUniform (
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
        (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run cnt).map
      fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true ≤
      (((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
              (shiftUnitAt k x uVec) rVec cVec answers) req) prog).run st).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
              (shiftUnitAt k x uVec) rVec cVec answers)))).run cnt).map
        fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
  induction hprog generalizing st cnt with
  | pure a n =>
    simp only [interpret_pure, StateT.run_pure, PFunctor.FreeM.bind_eq_bind, pure_bind]
    rw [shamirTypedFinish_noSlotExtract_eq desc k x uVec rVec cVec answers a st (by omega)]
  | liftBind q cont n hc ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      bind_assoc]
    simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    rcases shamirTypedStep_target_step_or_bad desc k x uVec rVec cVec answers q st hinv
        (by omega) hnse cnt with ⟨heq, hgood⟩ | hbad
    · have hrunA : StateT.run (shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q) st =
          shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q st := rfl
      have hrunB : StateT.run (shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
            (shiftUnitAt k x uVec) rVec cVec answers) q) st =
          shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
              (shiftUnitAt k x uVec) rVec cVec answers) q st := rfl
      rw [PMF.bind_apply, PMF.bind_apply, hrunA, hrunB]
      refine tsum_le_tsum fun ⟨⟨res₁, st₁⟩, cnt₁⟩ => ?_
      by_cases hp : ((res₁, st₁), cnt₁) ∈ ((interpret OracleComp.countingUniform (shamirTypedStep
          (w := w) desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q st)).run
          cnt).support
      · obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
          k.val q st hinv (by omega) hp
        rw [heq]
        have hih := ih res₁ st₁ hinv₁ (by omega) (hgood _ hp) cnt₁
        simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind,
          Probability.PMF.monad_bind_eq_bind, PMF.map_bind] at hih
        gcongr
      · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
        rw [← heq, hp, zero_mul, zero_mul]
    · calc _
          = (0 : ℝ≥0∞) := by
            rw [PMF.bind_apply, tsum_eq_zero_iff]
            rintro ⟨⟨res₁, st₁⟩, cnt₁⟩
            by_cases hp : ((res₁, st₁), cnt₁) ∈ ((interpret OracleComp.countingUniform
                (shamirTypedStep (w := w) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q st)).run cnt).support
            · obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
                k.val q st hinv (by omega) hp
              have hz := hop6_bad_run_zero desc k.val uVec rVec cVec answers (cont res₁) (hc res₁)
                st₁ hinv₁ (by omega) (hbad _ hp) cnt₁
              simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind] at hz
              change ((((interpret OracleComp.countingUniform (shamirTypedStep (w := w)
                  desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) q st)).run
                  cnt) ((res₁, st₁), cnt₁)) * _) = 0
              rw [hz, mul_zero]
            · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
              exact mul_eq_zero.mpr (Or.inl (by simpa [StateT.run] using hp))
        _ ≤ _ := zero_le

private theorem hop6_noTarget_slot_lt {w B m : ℕ} (desc : RSADesc)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used + m ≤ B) (cnt : ℕ)
    {run : (Option ℕ × ShamirForkResult) × ℕ}
    (hmem : run ∈ ((interpret OracleComp.countingUniform (((interpret
      (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep (w := w) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
        (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run cnt).support) :
    run.1.2.slot < B + 1 := by
  induction hprog generalizing st cnt with
  | pure a n =>
    simp only [interpret_pure, StateT.run_pure, PFunctor.FreeM.bind_eq_bind, pure_bind] at hmem
    obtain ⟨hslot, _⟩ := shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv
      (by omega) a.1
    dsimp only [shamirTypedFinish] at hmem
    cases hf : (shamirEnsureId desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        st a.1).2.2.h2Table.find?
        (fun entry => entry.point == hashPoint a.1 (decodeSig a.2.2).1 a.2.1) with
    | some entry =>
      rw [hf] at hmem
      simp only [Option.elim_some, interp_norm, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff] at hmem
      subst hmem; exact hslot
    | none =>
      rw [hf] at hmem
      simp only [Option.elim_none, interp_norm, StateT.run_map] at hmem
      simp only [OracleComp.countingUniform, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨ch, _, rfl⟩; exact hslot
  | liftBind q cont n hc ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      bind_assoc] at hmem
    rw [Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨⟨res₁, st₁⟩, cnt₁⟩, hp, hcont⟩
    obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
      0 q st hinv (by omega) hp
    exact ih res₁ st₁ hinv₁ (by omega) cnt₁
      (by simpa only [PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind] using hcont)

private theorem hop6_sum_slot_split {w B : ℕ} (desc : RSADesc)
    (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used + B ≤ B) :
    ((interpret OracleComp.countingUniform (
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
        (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
      (fun run => decide (0 < run.1.2.forkTag)) true ≤
      ∑ k : Fin (B + 1), ((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
            (fun req => shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
        (fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
  simp only [PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun run => ?_
  by_cases hr : run ∈ ((interpret OracleComp.countingUniform (
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
        (shamirTypedFinish (w := w) (B + 1) desc.publicKey
          (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).support
  · have hlt := hop6_noTarget_slot_lt desc uVec rVec cVec answers prog hprog st hinv hused 0 hr
    let k0 : Fin (B + 1) := ⟨run.1.2.slot, hlt⟩
    by_cases htag : 0 < run.1.2.forkTag
    · have hle : ((interpret OracleComp.countingUniform (
          ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
              (fun req => shamirTypedStep (w := w) desc.publicKey
                (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
            (shamirTypedFinish (w := w) (B + 1) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0) run ≤
          ∑ k : Fin (B + 1), if 0 < run.1.2.forkTag ∧ run.1.2.slot = k.val then
            ((interpret OracleComp.countingUniform (
              ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                  (fun req => shamirTypedStep (w := w) desc.publicKey
                    (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
                (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0) run
            else 0 := by
        simpa [htag, k0] using Finset.single_le_sum (f := fun k : Fin (B + 1) =>
          if 0 < run.1.2.forkTag ∧ run.1.2.slot = k.val then
            ((interpret OracleComp.countingUniform (
              ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                  (fun req => shamirTypedStep (w := w) desc.publicKey
                    (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run st).bind
                (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0) run
            else 0) (fun _ _ => zero_le) (Finset.mem_univ k0)
      simpa [htag] using hle
    · simp [htag]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hr
    simp only [hr, ite_self, Finset.sum_const_zero, le_refl]

private theorem hop6_noTarget_le_sum_target {w B : ℕ} (desc : RSADesc)
    (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B)
    (rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (x : (ZMod desc.modulus)ˣ) :
    ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
      ((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
            (fun req => shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run
            ⟨[], [], [], [], false, 0, 0⟩).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
        fun run => decide (0 < run.1.2.forkTag)) true ≤
      ∑ k : Fin (B + 1),
        ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
          fun uVec =>
          ((interpret OracleComp.countingUniform (
            ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                (fun req => shamirTypedStep (w := w) desc.publicKey
                  (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
                    uVec rVec cVec answers) req) prog).run
                ⟨[], [], [], [], false, 0, 0⟩).bind
              (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
                  uVec rVec cVec answers)))).run 0).map
            fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
  let _ : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  let fst0 : ShamirForkState := ⟨[], [], [], [], false, 0, 0⟩
  have hinv0 : ShamirSlotInv (B + 1) fst0 :=
    ⟨Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), rfl⟩
  have hnse0 : ∀ k, noSlotExtract k fst0 := fun _ _ h => by cases h
  rw [PMF.bind_apply]
  calc ∑' uVec, (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)) uVec *
          ((interpret OracleComp.countingUniform (
            ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                (fun req => shamirTypedStep (w := w) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run fst0).bind
              (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
            (fun run => decide (0 < run.1.2.forkTag)) true
      ≤ ∑' uVec, (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)) uVec *
          ∑ k : Fin (B + 1), ((interpret OracleComp.countingUniform (
            ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                (fun req => shamirTypedStep (w := w) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run fst0).bind
              (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
            (fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
        refine tsum_le_tsum fun uVec => mul_le_mul_of_nonneg_left
          (hop6_sum_slot_split desc answers prog hprog uVec rVec cVec fst0 hinv0
            (by simp [fst0])) zero_le
    _ = ∑ k : Fin (B + 1),
          ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
            fun uVec => ((interpret OracleComp.countingUniform (
              ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                  (fun req => shamirTypedStep (w := w) desc.publicKey
                    (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run fst0).bind
                (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                  (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
              fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
        simp_rw [Finset.mul_sum, PMF.bind_apply]
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc _
            ≤ ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
                fun uVec => ((interpret OracleComp.countingUniform (
                  ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                      (fun req => shamirTypedStep (w := w) desc.publicKey
                        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
                          (shiftUnitAt k x uVec) rVec cVec answers) req) prog).run fst0).bind
                    (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                      (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
                        (shiftUnitAt k x uVec) rVec cVec answers)))).run 0).map
                  fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = k.val)) true := by
              rw [PMF.bind_apply, PMF.bind_apply]
              refine tsum_le_tsum fun uVec => mul_le_mul_of_nonneg_left
                (hop6_fixed_slot_le desc k x uVec rVec cVec answers prog hprog fst0 hinv0
                  (by simp [fst0]) (hnse0 k.val) 0) zero_le
          _ = _ := by
              conv_rhs => rw [← iid_map_shiftUnitAt k x]
              rw [PMF.bind_map]
              rfl

private theorem hop6_noTarget_le_dyadic_target {w B : ℕ} (desc : RSADesc)
    (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B)
    (rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (x : (ZMod desc.modulus)ˣ) :
    ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
      ((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
            (fun req => shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) req) prog).run
            ⟨[], [], [], [], false, 0, 0⟩).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)))).run 0).map
        fun run => decide (0 < run.1.2.forkTag)) true ≤
      (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
          (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
            fun uVec =>
            ((interpret OracleComp.countingUniform (
              ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                  (fun req => shamirTypedStep (w := w) desc.publicKey
                    (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx
                      uVec rVec cVec answers) req) prog).run
                  ⟨[], [], [], [], false, 0, 0⟩).bind
                (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                  (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx
                    uVec rVec cVec answers)))).run 0).map
              fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = targetIdx)) true := by
  let gTgt : ℕ → ℝ≥0∞ := fun idx =>
    ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
      fun uVec =>
      ((interpret OracleComp.countingUniform (
        ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
            (fun req => shamirTypedStep (w := w) desc.publicKey
              (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) idx
                uVec rVec cVec answers) req) prog).run
            ⟨[], [], [], [], false, 0, 0⟩).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) idx
              uVec rVec cVec answers)))).run 0).map
        fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = idx)) true
  have hcast_le : ∑ k : Fin (B + 1), gTgt k.val ≤
      ∑ idx : Fin (Probability.dyadicSize (B + 1)), gTgt idx.val := by
    let emb : Fin (B + 1) → Fin (Probability.dyadicSize (B + 1)) :=
      Fin.castLE (Probability.lt_dyadicSize (B + 1)).le
    have himg : ∑ k : Fin (B + 1), gTgt k.val =
        ∑ idx ∈ Finset.univ.image emb, gTgt idx.val := by
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
      rfl
    rw [himg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hrhs : (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
      ((ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
          fun uVec =>
          ((interpret OracleComp.countingUniform (
            ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
                (fun req => shamirTypedStep (w := w) desc.publicKey
                  (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx
                    uVec rVec cVec answers) req) prog).run
                ⟨[], [], [], [], false, 0, 0⟩).bind
              (shamirTypedFinish (w := w) (B + 1) desc.publicKey
                (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx
                  uVec rVec cVec answers)))).run 0).map
            fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = targetIdx)) true =
      ∑ idx : Fin (Probability.dyadicSize (B + 1)), gTgt idx.val := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos (B + 1)).ne')
        (ENNReal.natCast_ne_top _),
      one_mul]
  exact (hop6_noTarget_le_sum_target desc answers prog hprog rVec cVec x).trans
    (hcast_le.trans hrhs.ge)

/-! ### Game hop 7: target-slot forking lemma, RSA root extraction, and uniform nonces -/

private def ShamirForkBanks.withAnswers (b : ShamirForkBanks) (answers : List (List Bool)) :
    ShamirForkBanks :=
  ⟨b.y, b.targetIdx, b.uSlots, b.signNonces, b.signChals, answers⟩

private def shamirTargetForkProgram {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) : OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  (fun r => (if r.2.slot == banks.targetIdx then r.1 else none, r.2)) <$>
    shamirTypedProgram machine c d keyC keyD n pk banks tape

private theorem shamirTypedStep_withAnswers {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (answers : List (List Bool)) :
    shamirTypedStep (w := w) pk (banks.withAnswers answers) =
      shamirTypedStep (w := w) pk banks := by
  funext ⟨op, word⟩ st
  cases op <;>
    simp only [shamirTypedStep, shamirForkStep, shamirStepHashId, shamirStepExtract,
      shamirStepSign, ShamirForkBanks.withAnswers, reduceCtorEq, ↓reduceIte]
  all_goals rfl

private theorem shamirTypedProgram_withAnswers {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (List Bool)) (tape : List Bool)
    (hlen : answers.length = banks.answers.length) :
    shamirTypedProgram (w := w) machine c d keyC keyD n pk (banks.withAnswers answers) tape =
      shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape := by
  dsimp only [shamirTypedProgram]
  have hstep : (fun req => shamirTypedStep (w := w) pk (banks.withAnswers answers) req) =
      (fun req => shamirTypedStep (w := w) pk banks req) := by
    rw [shamirTypedStep_withAnswers]
  have hfin : shamirTypedFinish (w := w) (banks.withAnswers answers).answers.length pk
      (banks.withAnswers answers) = shamirTypedFinish (w := w) banks.answers.length pk banks := by
    funext ⟨⟨id, msg, sig⟩, st⟩
    simp only [shamirTypedFinish, ShamirForkBanks.withAnswers, hlen]
    rfl
  rw [hstep, hfin]

private theorem isQueryBounded_interpret_shamirTypedStep {w B : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) {α : Type} (prog : OracleComp RawShamirSpec α)
    (hprog : OracleComp.IsQueryBounded prog B) (st : ShamirForkState) :
    OracleComp.IsQueryBounded
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep pk banks req) prog).run st) B := by
  induction hprog generalizing st with
  | pure a m => exact .pure _ _
  | @liftBind q cont m _ ih =>
    simp only [interpret_bind, interpret_query, StateT.run_bind]
    change OracleComp.IsCostBounded (fun _ => 1)
      ((shamirTypedStep (w := w) pk banks q st) >>= fun p =>
        (interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep pk banks req) (cont p.1)).run p.2) (m + 1)
    dsimp only [shamirTypedStep]
    split_ifs with hq
    · cases hfd : ((shamirEnsureId pk banks st (idOfHashPoint q.2)).2.2.h2Table.find?
        (fun entry => entry.point == q.2)) with
      | none =>
        simp only [Option.elim, ← bind_pure_comp, bind_assoc, pure_bind]
        exact .liftBind _ _ m fun ch => ih _ _
      | some entry =>
        simp only [Option.elim, pure_bind]
        exact (ih _ _).mono (Nat.le_succ m)
    · simp only [pure_bind]
      exact (ih _ _).mono (Nat.le_succ m)

private theorem isQueryBounded_shamirTypedFinish {w : ℕ} (len : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (out : (List Bool × List Bool × List Bool) × ShamirForkState) :
    OracleComp.IsQueryBounded (shamirTypedFinish (w := w) len pk banks out) 1 := by
  rcases out with ⟨⟨id, msg, sig⟩, st⟩
  dsimp only [shamirTypedFinish]
  cases ((shamirEnsureId pk banks st id).2.2.h2Table.find? _) with
  | none =>
    simp only [Option.elim, ← bind_pure_comp]
    exact .liftBind _ _ 0 fun _ => .pure _ _
  | some _ => exact .pure _ _

private theorem isQueryBounded_shamirTargetForkProgram {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) :
    OracleComp.IsQueryBounded
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n pk banks tape)
      (savedCoinBudget c d keyC keyD n + 1) := by
  simp only [shamirTargetForkProgram, OracleComp.isCostBounded_map_iff, shamirTypedProgram]
  exact OracleComp.IsCostBounded.bind
    (isQueryBounded_interpret_shamirTypedStep pk banks _
      (isQueryBounded_savedShamirReplay machine
        (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
        (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _) c d keyC keyD n
        (encRSAPublicKey pk) tape) _)
    (isQueryBounded_shamirTypedFinish banks.answers.length pk banks)

private def H1EntryTargetOk (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (e : ShamirH1Entry) : Prop :=
  (0 < pk.N → e.idVal < pk.N) ∧
    e.slot < banks.uSlots.length ∧
    (e.slot = banks.targetIdx → 0 < pk.N →
      e.idVal = (banks.y * powMod pk.N (banks.uSlots.getD banks.targetIdx 1) pk.e) % pk.N)

private def H1Stable (banks : ShamirForkBanks) (st₁ st₂ : ShamirForkState) : Prop :=
  (∀ k e, st₁.h1Table.find? (fun x => x.id == k) = some e →
    st₂.h1Table.find? (fun x => x.id == k) = some e) ∧
    st₁.used ≤ st₂.used ∧
    (banks.uSlots.length ≤ st₁.used → st₂.h1Table = st₁.h1Table)

private structure ShamirEnsureSpec (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (r : ℕ × ℕ × ShamirForkState) : Prop where
  stab : H1Stable banks st r.2.2
  h1Ok : ∀ e ∈ r.2.2.h1Table, H1EntryTargetOk pk banks e
  used_eq : r.2.2.used = st.used
  count_eq : r.2.2.count = st.count
  h2_eq : r.2.2.h2Table = st.h2Table
  slot_lt : st.used < banks.uSlots.length → r.1 < banks.uSlots.length
  target_idVal : st.used < banks.uSlots.length → r.1 = banks.targetIdx → 0 < pk.N →
    r.2.1 = (banks.y * powMod pk.N (banks.uSlots.getD banks.targetIdx 1) pk.e) % pk.N

private theorem shamirEnsureId_h1Stable (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (k : List Bool)
    (hok : ∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e) :
    ShamirEnsureSpec pk banks st (shamirEnsureId pk banks st k) := by
  dsimp only [shamirEnsureId]
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hfd
    refine ⟨⟨fun _ _ h => h, le_rfl, fun _ => rfl⟩, hok, rfl, rfl, rfl,
      fun _ => (hok e he_mem).2.1, fun _ hslot hN => ?_⟩
    simp only [Option.elim_some, hN.ne', ↓reduceIte, Nat.mod_eq_of_lt ((hok e he_mem).1 hN)]
    exact (hok e he_mem).2.2 hslot hN
  | none =>
    by_cases hlt : st.used < banks.uSlots.length
    · simp only [Option.elim_none, hlt, ↓reduceIte]
      let v := if pk.N = 0 then 0 else
        if st.used == banks.targetIdx then
          banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
        else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
      have hst : ∀ k' e', st.h1Table.find? (fun x => x.id == k') = some e' →
          ({ id := k, slot := st.used, idVal := v } :: st.h1Table).find?
            (fun x => x.id == k') = some e' := by
        intro k' e' hk'
        have hne : (k == k') = false := by
          by_contra h
          simp only [Bool.not_eq_false, beq_iff_eq] at h
          subst h
          simp [hfd] at hk'
        simpa [List.find?_cons, hne] using hk'
      have hnew : H1EntryTargetOk pk banks ⟨k, st.used, v⟩ := by
        refine ⟨fun hN => ?_, hlt, fun hslot hN => ?_⟩
        · dsimp only [v]; simp only [hN.ne', ↓reduceIte]
          split_ifs <;> exact Nat.mod_lt _ hN
        · dsimp only at hslot
          simp [v, hN.ne', hslot]
      refine ⟨⟨hst, le_rfl, fun hle => absurd hlt (Nat.not_lt.mpr hle)⟩,
        fun e he => by rcases List.mem_cons.mp he with rfl | hmem; exacts [hnew, hok e hmem],
        rfl, rfl, rfl, fun _ => hlt, fun _ hslot hN => ?_⟩
      dsimp only at hslot
      simp [hN.ne', hslot]
    · simp only [Option.elim_none, hlt, ↓reduceIte]
      exact ⟨⟨fun _ _ h => h, le_rfl, fun _ => rfl⟩, hok, rfl, rfl, rfl,
        fun hbad => absurd hbad hlt, fun hbad => absurd hbad hlt⟩

private theorem shamirEnsureId_eq_of_h1Stable (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {st st' : ShamirForkState} (k : List Bool)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e)
    (hstab : H1Stable banks (shamirEnsureId pk banks st k).2.2 st') :
    (shamirEnsureId pk banks st' k).1 = (shamirEnsureId pk banks st k).1 ∧
      (shamirEnsureId pk banks st' k).2.1 = (shamirEnsureId pk banks st k).2.1 := by
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some e =>
    dsimp only [shamirEnsureId] at hstab ⊢
    simp only [hfd, Option.elim_some] at hstab ⊢
    simp [hstab.1 k e hfd]
  | none =>
    by_cases hlt : st.used < banks.uSlots.length
    · let v := if pk.N = 0 then 0 else
        if (st.used == banks.targetIdx) = true then
          banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
        else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
      have hhead : (({ id := k, slot := st.used, idVal := v } :: st.h1Table).find?
          (fun entry => entry.id == k)) = some ⟨k, st.used, v⟩ := by simp
      dsimp only [shamirEnsureId] at hstab ⊢
      simp only [hfd, Option.elim_none, hlt, ↓reduceIte] at hstab ⊢
      have hfd' := hstab.1 k _ hhead
      have hlt_val := (hok' _ (List.mem_of_find?_eq_some hfd')).1
      simp only [hfd', Option.elim_some]
      refine ⟨trivial, ?_⟩
      by_cases hN : pk.N = 0
      · simp [hN]
      · simp only [hN, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (hlt_val (Nat.pos_of_ne_zero hN))]
        dsimp only [v]
        simp [hN]
    · dsimp only [shamirEnsureId] at hstab ⊢
      simp only [hfd, Option.elim_none, hlt, ↓reduceIte] at hstab ⊢
      have hst'_used : banks.uSlots.length ≤ st'.used := (Nat.not_lt.mp hlt).trans hstab.2.1
      have htbl : st'.h1Table = st.h1Table := hstab.2.2 (Nat.not_lt.mp hlt)
      simp [htbl, hfd, Nat.not_lt.mpr hst'_used]

private theorem shamirEnsureId_self_settled (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (k : List Bool) :
    let st₁ := (shamirEnsureId pk banks st k).2.2
    (st₁.h1Table.find? (fun x => x.id == k)).isSome ∨ banks.uSlots.length ≤ st₁.used := by
  dsimp only [shamirEnsureId]
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some e => simp [hfd]
  | none =>
    by_cases hlt : st.used < banks.uSlots.length <;>
      simp only [Option.elim_none, hlt, ↓reduceIte]
    · simp
    · exact Or.inr (Nat.not_lt.mp hlt)

private theorem shamirEnsureId_eq_of_settled (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {st st' : ShamirForkState} (k : List Bool)
    (hset : (st.h1Table.find? (fun x => x.id == k)).isSome ∨ banks.uSlots.length ≤ st.used)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e)
    (hstab : H1Stable banks st st') :
    (shamirEnsureId pk banks st' k).1 = (shamirEnsureId pk banks st k).1 ∧
      (shamirEnsureId pk banks st' k).2.1 = (shamirEnsureId pk banks st k).2.1 := by
  have hnoop : (shamirEnsureId pk banks st k).2.2 = st := by
    cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
    | some e => dsimp only [shamirEnsureId]; simp [hfd]
    | none =>
      simp only [hfd, Option.isSome_none, Bool.false_eq_true, false_or] at hset
      dsimp only [shamirEnsureId]
      simp [hfd, Nat.not_lt.mpr hset]
  have hstab' : H1Stable banks (shamirEnsureId pk banks st k).2.2 st' := by
    rw [hnoop]; exact hstab
  exact shamirEnsureId_eq_of_h1Stable pk banks k hok' hstab'

private def H2ForkInv {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (default : BitString w) (answers : List (BitString w))
    (st : ShamirForkState) (queries : List (List Bool × ℕ × ℕ)) : Prop :=
  st.count = queries.length ∧
    (∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e) ∧
    (∀ entry ∈ st.h2Table, entry.tag ≠ 0 →
      ∃ idx, entry.tag = idx + 1 ∧ idx < queries.length ∧
        ((st.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
          banks.uSlots.length ≤ st.used) ∧
        queries[idx]? = some (entry.point,
          (shamirEnsureId pk banks st (idOfHashPoint entry.point)).1,
          (shamirEnsureId pk banks st (idOfHashPoint entry.point)).2.1) ∧
        entry.challenge = List.ofFn (answers.getD idx default))

private theorem H2ForkInv_step_preserve {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (default : BitString w) (answers : List (BitString w))
    {st st' : ShamirForkState} {queries qs : List (List Bool × ℕ × ℕ)}
    (hinv : H2ForkInv pk banks default answers st queries)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e)
    (hstab : H1Stable banks st st')
    (hcnt : st'.count = queries.length + qs.length)
    (hh2 : ∀ entry ∈ st'.h2Table, entry.tag ≠ 0 →
      entry ∈ st.h2Table ∨
        (entry.tag = queries.length + 1 ∧ qs.length = 1 ∧
          ((st'.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
            banks.uSlots.length ≤ st'.used) ∧
          qs[0]? = some (entry.point,
            (shamirEnsureId pk banks st' (idOfHashPoint entry.point)).1,
            (shamirEnsureId pk banks st' (idOfHashPoint entry.point)).2.1) ∧
          entry.challenge = List.ofFn (answers.getD queries.length default))) :
    H2ForkInv pk banks default answers st' (queries ++ qs) := by
  refine ⟨by rw [List.length_append, hcnt], hok', fun entry hmem htag => ?_⟩
  rcases hh2 entry hmem htag with h_old | ⟨htag_eq, hqs_len, hset, hqs0, hch⟩
  · rcases hinv.2.2 entry h_old htag with ⟨idx, htag_eq, hidx_lt, hset, hq_old, hch⟩
    have hset' : (st'.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
        banks.uSlots.length ≤ st'.used := by
      rcases hset with hs | hle
      · rw [Option.isSome_iff_exists] at hs
        rcases hs with ⟨e, he⟩
        exact Or.inl (by simp [hstab.1 _ _ he])
      · exact Or.inr (hle.trans hstab.2.1)
    have heq := shamirEnsureId_eq_of_settled pk banks (idOfHashPoint entry.point) hset hok' hstab
    have hidx_lt' : idx < (queries ++ qs).length := by rw [List.length_append]; omega
    refine ⟨idx, htag_eq, hidx_lt', hset', ?_, hch⟩
    rw [List.getElem?_append_left hidx_lt, hq_old, heq.1, heq.2]
  · refine ⟨queries.length, htag_eq, by simp [hqs_len], hset, ?_, hch⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqs0]

private theorem shamirStep_h1Stable_noQuery (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hok : ∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e)
    (hne : req.1 ≠ .hashMsg) :
    let res := shamirForkStep pk banks req st
    H1Stable banks st res.2 ∧ (∀ e ∈ res.2.h1Table, H1EntryTargetOk pk banks e) ∧
      res.2.used ≤ st.used + 1 ∧ res.2.count = st.count ∧
      (∀ entry ∈ res.2.h2Table, entry.tag ≠ 0 → entry ∈ st.h2Table) := by
  cases hop : req.1 with
  | hashMsg => exact absurd hop hne
  | hashId =>
    have hs := shamirEnsureId_h1Stable pk banks st req.2 hok
    simp only [shamirForkStep, hop, ↓reduceIte, shamirStepHashId]
    exact ⟨⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩, hs.h1Ok,
      by simp [hs.used_eq], hs.count_eq, fun _ h _ => hs.h2_eq ▸ h⟩
  | extract =>
    have hs := shamirEnsureId_h1Stable pk banks st req.2 hok
    simp only [shamirForkStep, hop, ↓reduceIte, reduceCtorEq, shamirStepExtract]
    split_ifs <;>
      exact ⟨⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩, hs.h1Ok,
        by simp [hs.used_eq], hs.count_eq, fun _ h _ => hs.h2_eq ▸ h⟩
  | sign =>
    have hs := shamirEnsureId_h1Stable pk banks st
      ((Decoder.bits.pair Decoder.bits).decode req.2).1 hok
    simp only [shamirForkStep, hop, ↓reduceIte, reduceCtorEq, shamirStepSign]
    refine ⟨⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩, hs.h1Ok,
      by simp [hs.used_eq], hs.count_eq, fun entry he hnz => ?_⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact absurd rfl hnz
    · exact hs.h2_eq ▸ hmem

private theorem runWithAnswers_query_drop {Query H : Type} (default : H)
    (q : Query) (answers : List H) (idx : ℕ) :
    OracleComp.runWithAnswers default (OracleComp.query (spec := fun _ : Query => H) q)
      (answers.drop idx) = (answers.getD idx default, [q]) := by
  rw [← bind_pure (OracleComp.query (spec := fun _ : Query => H) q),
    OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure]
  cases h : answers.drop idx with
  | nil =>
    have hlen : answers.length ≤ idx := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  | cons a rest =>
    have hget : answers[idx]? = some a := by
      rw [← add_zero idx, ← List.getElem?_drop, h]
      rfl
    simp [List.getD_eq_getElem?_getD, hget]

private theorem shamirTypedStep_runWithAnswers_h2ForkInv {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (default : BitString w) (answers : List (BitString w))
    (q : ShamirOracleOp × List Bool) (st : ShamirForkState) (queries : List (List Bool × ℕ × ℕ))
    (hinv : H2ForkInv pk banks default answers st queries) :
    let res := OracleComp.runWithAnswers default
      (shamirTypedStep (w := w) pk banks q st) (answers.drop queries.length)
    H2ForkInv pk banks default answers res.1.2 (queries ++ res.2) ∧
      res.1.2.used ≤ st.used + 1 := by
  dsimp only [shamirTypedStep]
  split_ifs with hq
  · have hs := shamirEnsureId_h1Stable pk banks st (idOfHashPoint q.2) hinv.2.1
    set p := shamirEnsureId pk banks st (idOfHashPoint q.2)
    cases hfd : p.2.2.h2Table.find? (fun entry => entry.point == q.2) with
    | none =>
      simp only [Option.elim, OracleComp.runWithAnswers_map, runWithAnswers_query_drop]
      let st2 : ShamirForkState :=
        ⟨p.2.2.h1Table, ⟨q.2, List.ofFn (answers.getD queries.length default), p.2.2.count + 1⟩ ::
          p.2.2.h2Table, p.2.2.extractLog, p.2.2.signLog, p.2.2.aborted,
          p.2.2.count + 1, p.2.2.used + 1⟩
      refine ⟨H2ForkInv_step_preserve pk banks default answers hinv hs.h1Ok
        ⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩
        (by rw [hs.count_eq, hinv.1]; simp) fun entry he hnz => ?_, by simp [hs.used_eq]⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · have hset1 := shamirEnsureId_self_settled pk banks st (idOfHashPoint q.2)
        have hset' : (st2.h1Table.find? (fun x => x.id == idOfHashPoint q.2)).isSome ∨
            banks.uSlots.length ≤ st2.used :=
          hset1.imp id (fun hle => hle.trans (Nat.le_succ _))
        have heq := shamirEnsureId_eq_of_h1Stable pk banks (idOfHashPoint q.2) hs.h1Ok
          (st' := st2) ⟨fun _ _ h => h, Nat.le_succ _, fun _ => rfl⟩
        dsimp only [st2] at heq
        exact Or.inr ⟨by rw [hs.count_eq, hinv.1], rfl, hset',
          by rw [← heq.1, ← heq.2]; simp, rfl⟩
      · exact Or.inl (hs.h2_eq ▸ hmem)
    | some entry =>
      simp only [Option.elim, OracleComp.runWithAnswers_pure]
      exact ⟨H2ForkInv_step_preserve pk banks default answers hinv hs.h1Ok
        ⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩
        (by simp [hs.count_eq, hinv.1]) (fun entry he _ => Or.inl (hs.h2_eq ▸ he)),
        by simp [hs.used_eq]⟩
  · have hs := shamirStep_h1Stable_noQuery pk banks q st hinv.2.1 hq
    simp only [OracleComp.runWithAnswers_pure]
    exact ⟨H2ForkInv_step_preserve pk banks default answers hinv hs.2.1 hs.1
      (by simp [hs.2.2.2.1, hinv.1]) (fun entry he hnz => Or.inl (hs.2.2.2.2 _ he hnz)),
      hs.2.2.1⟩

private theorem shamirTyped_interpret_h2ForkInv_used {w B : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (default : BitString w) (answers : List (BitString w))
    {α : Type} (prog : OracleComp RawShamirSpec α)
    (hprog : OracleComp.IsQueryBounded prog B)
    (st : ShamirForkState) (queries : List (List Bool × ℕ × ℕ))
    (hinv : H2ForkInv pk banks default answers st queries) :
    let res := OracleComp.runWithAnswers default
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep pk banks req) prog).run st) (answers.drop queries.length)
    H2ForkInv pk banks default answers res.1.2 (queries ++ res.2) ∧
      res.1.2.used ≤ st.used + B := by
  induction hprog generalizing st queries with
  | pure a m =>
    simp only [interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | @liftBind q cont m _ ih =>
    simp only [interpret_bind, interpret_query, StateT.run_bind, OracleComp.runWithAnswers_bind]
    have hstep : StateT.run (shamirTypedStep (w := w) pk banks q) st =
        shamirTypedStep (w := w) pk banks q st := rfl
    rw [hstep]
    let res1 := OracleComp.runWithAnswers default
      (shamirTypedStep (w := w) pk banks q st) (answers.drop queries.length)
    have h1 := shamirTypedStep_runWithAnswers_h2ForkInv pk banks default answers q st queries hinv
    have hdrop : List.drop res1.2.length (answers.drop queries.length) =
        answers.drop (queries ++ res1.2).length := by
      rw [List.drop_drop, List.length_append, add_comm]
    have h2 := ih res1.1.1 res1.1.2 (queries ++ res1.2) h1.1
    rw [← hdrop] at h2
    dsimp only [res1] at h1 h2
    refine ⟨?_, h2.2.trans (by omega)⟩
    simpa only [List.append_assoc] using h2.1

private theorem shamirTypedProgram_queries_len_and_used {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (default : BitString w) (answers : List (BitString w)) (tape : List Bool) :
    let stepRes := OracleComp.runWithAnswers default
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep pk banks req)
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
        ⟨[], [], [], [], false, 0, 0⟩) answers
    H2ForkInv pk banks default answers stepRes.1.2 stepRes.2 ∧
      stepRes.1.2.used ≤ savedCoinBudget c d keyC keyD n := by
  have h0 : H2ForkInv pk banks default answers ⟨[], [], [], [], false, 0, 0⟩ [] :=
    ⟨rfl, by simp, by simp⟩
  have hbd := isQueryBounded_savedShamirReplay machine
    (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
    (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _) c d keyC keyD n (encRSAPublicKey pk) tape
  simpa only [List.nil_append, List.length_nil, List.drop_zero, zero_add] using
    shamirTyped_interpret_h2ForkInv_used pk banks default answers _ hbd
      ⟨[], [], [], [], false, 0, 0⟩ [] h0

private theorem shamirTypedFinish_checkWith_spec {w B : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (id msg sig : List Bool) (st : ShamirForkState)
    (ans : Fin (B + 1) → BitString w) (huLen : banks.uSlots.length = B + 1)
    (hst_used : st.used ≤ B) (hok : ∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e)
    (chBits : List Bool) (pos : Option ℕ) (queries : ℕ)
    (runQs : List (List Bool × ℕ × ℕ))
    (hpos : ∀ idx, pos = some idx →
      idx < queries ∧ idx < runQs.length ∧
      (∀ h : idx < B + 1, chBits = List.ofFn (ans ⟨idx, h⟩)) ∧
      runQs[idx]? = some (hashPoint id (decodeSig sig).1 msg,
        (shamirEnsureId pk banks st id).1, (shamirEnsureId pk banks st id).2.1)) :
    let ens := shamirEnsureId pk banks st id
    let won := (!ens.2.2.aborted) && verifyWord pk ens.2.1 (challengeVal chBits) sig &&
      (!ens.2.2.extractLog.contains id) && (!ens.2.2.signLog.contains (id, msg))
    let tag := pos.elim 0 (· + 1)
    let valid := won && (0 < tag) && (tag ≤ B + 1) && (tag ≤ queries)
    let out : Option ℕ × ShamirForkResult :=
      (if won then pos else none, ⟨if valid then tag else 0, ens.1, chBits, id, msg, sig⟩)
    (∀ j : Fin (B + 1),
      (if out.2.slot == banks.targetIdx then out.1 else none) = some j.val →
      out.2.forkTag = j.val + 1 ∧ out.2.slot = banks.targetIdx ∧ out.2.slot < B + 1 ∧
        out.2.challenge = List.ofFn (ans j) ∧
        (0 < pk.N →
          let idVal := (banks.y * powMod pk.N (banks.uSlots.getD banks.targetIdx 1) pk.e) % pk.N
          verifyWord pk idVal (challengeVal out.2.challenge) out.2.sig = true ∧
          runQs[j.val]? = some (hashPoint out.2.id (decodeSig out.2.sig).1 out.2.msg,
            banks.targetIdx, idVal))) ∧
      (0 < out.2.forkTag ∧ out.2.slot = banks.targetIdx →
        ∃ j : Fin (B + 1),
          (if out.2.slot == banks.targetIdx then out.1 else none) = some j.val ∧
          j.val < runQs.length) := by
  intro ens won tag valid out
  have hlt_u : st.used < banks.uSlots.length := by rw [huLen]; exact Nat.lt_succ_of_le hst_used
  have hs := shamirEnsureId_h1Stable pk banks st id hok
  have hslot_lt : ens.1 < B + 1 := huLen ▸ hs.slot_lt hlt_u
  constructor
  · intro j hj
    dsimp only [out] at hj ⊢
    split_ifs at hj with hslot hwon
    · have htarget : ens.1 = banks.targetIdx := by simpa using hslot
      obtain ⟨hj_lt_q, _, hch, hq⟩ := hpos j.val hj
      have htag : tag = j.val + 1 := by simp [tag, hj]
      have hvalid : valid = true := by
        simp only [valid, htag, hwon, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt j.isLt⟩, Nat.succ_le_of_lt hj_lt_q⟩
      refine ⟨by simp [hvalid, htag], htarget, hslot_lt, hch j.isLt, fun hN => ?_⟩
      have hidVal := hs.target_idVal hlt_u htarget hN
      simp only [won, Bool.and_eq_true] at hwon
      exact ⟨hidVal ▸ hwon.1.1.2, by rwa [← hidVal, ← htarget]⟩
  · rintro ⟨hgt, htarget⟩
    dsimp only [out] at hgt htarget ⊢
    split_ifs at hgt with hvalid
    · simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      rcases hvalid with ⟨⟨⟨hwon, _⟩, hle_B⟩, _⟩
      cases hp : pos with
      | none => simp [tag, hp] at hgt
      | some idx =>
        have hlt_B : idx < B + 1 := by simpa [tag, hp] using hle_B
        refine ⟨⟨idx, hlt_B⟩, ?_, (hpos idx hp).2.1⟩
        simp [htarget, hwon]
    · simp at hgt

private theorem shamirTargetForkProgram_run_specs {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) (default : BitString w)
    (ans : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (huLen : banks.uSlots.length = savedCoinBudget c d keyC keyD n + 1)
    (haLen : banks.answers.length = savedCoinBudget c d keyC keyD n + 1) :
    let B := savedCoinBudget c d keyC keyD n
    let run := OracleComp.runWithAnswers default
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n pk banks tape) (List.ofFn ans)
    (∀ j : Fin (B + 1), run.1.1 = some j.val →
      run.1.2.forkTag = j.val + 1 ∧ run.1.2.slot = banks.targetIdx ∧ run.1.2.slot < B + 1 ∧
        run.1.2.challenge = List.ofFn (ans j) ∧
        (0 < pk.N →
          let idVal := (banks.y * powMod pk.N (banks.uSlots.getD banks.targetIdx 1) pk.e) % pk.N
          verifyWord pk idVal (challengeVal run.1.2.challenge) run.1.2.sig = true ∧
          run.2[j.val]? = some (hashPoint run.1.2.id (decodeSig run.1.2.sig).1 run.1.2.msg,
            banks.targetIdx, idVal))) ∧
      (let runTyped := OracleComp.runWithAnswers default
        (shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape) (List.ofFn ans)
      0 < runTyped.1.2.forkTag ∧ runTyped.1.2.slot = banks.targetIdx →
        ∃ j : Fin (B + 1), run.1.1 = some j.val ∧ j.val < run.2.length) := by
  intro B
  dsimp only [B, shamirTargetForkProgram, shamirTypedProgram]
  rw [OracleComp.runWithAnswers_map, OracleComp.runWithAnswers_bind]
  set stepRes := OracleComp.runWithAnswers default
    ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
      (fun req => shamirTypedStep pk banks req)
      (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
        (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
      ⟨[], [], [], [], false, 0, 0⟩) (List.ofFn ans)
  have hstep := shamirTypedProgram_queries_len_and_used machine c d keyC keyD n pk banks
    default (List.ofFn ans) tape
  change H2ForkInv pk banks default (List.ofFn ans) stepRes.1.2 stepRes.2 ∧
    stepRes.1.2.used ≤ savedCoinBudget c d keyC keyD n at hstep
  rcases hstep with ⟨hstepInv, hstepUsed⟩
  rcases stepRes with ⟨⟨⟨id, msg, sig⟩, st⟩, qs⟩
  have hs := shamirEnsureId_h1Stable pk banks st id hstepInv.2.1
  have hcnt_qs : (shamirEnsureId pk banks st id).2.2.count = qs.length :=
    hs.count_eq.trans hstepInv.1
  dsimp only [shamirTypedFinish]
  by_cases hnone : (shamirEnsureId pk banks st id).2.2.h2Table.find?
      (fun entry => entry.point == hashPoint id (decodeSig sig).1 msg) = none
  · simp only [hnone, Option.elim_none, haLen, OracleComp.runWithAnswers_map,
      runWithAnswers_query_drop]
    refine shamirTypedFinish_checkWith_spec pk banks id msg sig st ans huLen hstepUsed
      hstepInv.2.1 _ _ _ _ fun idx hidx => ?_
    obtain rfl : (shamirEnsureId pk banks st id).2.2.count = idx := Option.some.inj hidx
    refine ⟨Nat.lt_succ_self _, by simp [hcnt_qs], fun hlt => ?_, ?_⟩
    · rw [← hcnt_qs, List.getD_ofFn_of_lt _ hlt]
    · rw [hcnt_qs, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  · obtain ⟨entry, hfind⟩ := Option.ne_none_iff_exists'.mp hnone
    simp only [hfind, Option.elim_some, haLen, OracleComp.runWithAnswers_pure, List.append_nil]
    have hmem : entry ∈ st.h2Table := hs.h2_eq ▸ List.mem_of_find?_eq_some hfind
    have hpt : entry.point = hashPoint id (decodeSig sig).1 msg := by
      simpa using List.find?_some hfind
    refine shamirTypedFinish_checkWith_spec pk banks id msg sig st ans huLen hstepUsed
      hstepInv.2.1 _ _ _ _ fun idx hidx => ?_
    split_ifs at hidx with h0
    obtain ⟨idx', htag, hlt_qs, _, hq, hch⟩ := hstepInv.2.2 entry hmem h0
    have hidx_eq : idx' = idx := by
      have := Option.some.inj hidx
      omega
    subst hidx_eq
    refine ⟨hcnt_qs ▸ hlt_qs, hlt_qs, fun hlt => ?_, ?_⟩
    · rw [hch, List.getD_ofFn_of_lt _ hlt]
    · rwa [hpt, idOfHashPoint_hashPoint] at hq

private theorem shamirFork_verify_modEq (desc : RSADesc) {idVal : ℕ}
    (hid : Nat.Coprime idVal desc.modulus) (c : ℕ) (sig : List Bool)
    (hver : verifyWord desc.publicKey idVal c sig = true) :
    Nat.Coprime (decodeSig sig).1 desc.modulus ∧
      Nat.Coprime (decodeSig sig).2 desc.modulus ∧
      (decodeSig sig).2 ^ desc.e ≡ idVal * (decodeSig sig).1 ^ c [MOD desc.modulus] := by
  obtain ⟨_, _, htc, hsc, hvr⟩ :=
    (verifyWord_eq_true_iff_verify desc.publicKey desc.modulus_pos hid sig).mp hver
  dsimp [Protocols.ShamirIBS.Verify] at hvr
  have hc := congrArg (fun a : (ZMod desc.modulus)ˣ => (a : ZMod desc.modulus)) hvr
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime] at hc
  refine ⟨htc, hsc, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact hc

private theorem shamirFork_challengeVal_ne {k w : ℕ} {c₁ c₂ : List Bool} {j : Fin k}
    {h h' : Fin k → BitString w} (hne : h j ≠ h' j)
    (hc₁ : c₁ = List.ofFn (h j)) (hc₂ : c₂ = List.ofFn (h' j)) :
    ofBits c₁ ≠ ofBits c₂ ∧ challengeVal c₁ ≠ challengeVal c₂ := by
  have hof : ofBits c₁ ≠ ofBits c₂ := by
    intro heq
    have hbits := ofBits_injective_of_length_eq (by rw [hc₁, hc₂]; simp) heq
    rw [hc₁, hc₂] at hbits
    apply hne
    funext m
    simpa using congrArg (fun xs : List Bool => xs.getD m.val false) hbits
  exact ⟨hof, fun hce => hof (by simp only [challengeVal] at hce; omega)⟩

private theorem shamirFork_ht_eq {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (desc : RSADesc) (tape : List Bool) (banks : ShamirForkBanks)
    (default : BitString w) {j : Fin (savedCoinBudget c d keyC keyD n + 1)}
    {h h' : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w}
    (hq1 : (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
      keyC keyD n desc.publicKey banks tape) (List.ofFn h)).2[j.val]? = some
      (hashPoint (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
        keyC keyD n desc.publicKey banks tape) (List.ofFn h)).1.2.id
        (decodeSig (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
          keyC keyD n desc.publicKey banks tape) (List.ofFn h)).1.2.sig).1
        (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
          keyC keyD n desc.publicKey banks tape) (List.ofFn h)).1.2.msg, banks.targetIdx,
        (banks.y * powMod desc.modulus (banks.uSlots.getD banks.targetIdx 1) desc.e) %
          desc.modulus))
    (hq2 : (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
      keyC keyD n desc.publicKey banks tape)
      (List.ofFn (Probability.Forking.splice j h h'))).2[j.val]? = some
      (hashPoint (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
        keyC keyD n desc.publicKey banks tape)
        (List.ofFn (Probability.Forking.splice j h h'))).1.2.id
        (decodeSig (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
          keyC keyD n desc.publicKey banks tape)
          (List.ofFn (Probability.Forking.splice j h h'))).1.2.sig).1
        (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
          keyC keyD n desc.publicKey banks tape)
          (List.ofFn (Probability.Forking.splice j h h'))).1.2.msg, banks.targetIdx,
        (banks.y * powMod desc.modulus (banks.uSlots.getD banks.targetIdx 1) desc.e) %
          desc.modulus)) :
    (decodeSig (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
      keyC keyD n desc.publicKey banks tape) (List.ofFn h)).1.2.sig).1 =
      (decodeSig (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
        keyC keyD n desc.publicKey banks tape)
        (List.ofFn (Probability.Forking.splice j h h'))).1.2.sig).1 := by
  have htake := OracleComp.take_runWithAnswers default
    (shamirTargetForkProgram (w := w) machine c d keyC keyD n desc.publicKey banks tape)
    (answers := List.ofFn h) (answers' := List.ofFn (Probability.Forking.splice j h h'))
    (n := j.val)
    (by rw [Probability.Forking.ofFn_splice]; simp [j.isLt.le])
  have he1 := congrArg (fun xs : List (List Bool × ℕ × ℕ) => xs[j.val]?) htake
  simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at he1
  have hq_12 := (hq1.symm.trans he1).trans hq2
  revert hq_12
  generalize OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
    keyC keyD n desc.publicKey banks tape) (List.ofFn h) = r1
  generalize OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d
    keyC keyD n desc.publicKey banks tape) (List.ofFn (Probability.Forking.splice j h h')) = r2
  intro hq_12
  have hpt := congrArg Prod.fst (Option.some.inj hq_12)
  exact congrArg (fun x => x.2.1) (hashPoint_injective (a₁ := (r1.1.2.id,
    (decodeSig r1.1.2.sig).1, r1.1.2.msg)) (a₂ := (r2.1.2.id,
    (decodeSig r2.1.2.sig).1, r2.1.2.msg)) hpt)

private theorem shamirIdVal_coprime_and_modEq (desc : RSADesc) (x u_unit : (ZMod desc.modulus)ˣ) :
    let y := zmodUnitToNat (x ^ desc.e)
    let u := zmodUnitToNat u_unit
    let idVal := (y * powMod desc.modulus u desc.e) % desc.modulus
    Nat.Coprime idVal desc.modulus ∧ idVal ≡ y * u ^ desc.e [MOD desc.modulus] ∧
      (y : ZMod desc.modulus) = ((desc.unitResidue x : ℕ) : ZMod desc.modulus) ^ desc.e := by
  intro y u idVal
  have hmod_cop : ∀ a : ℕ, Nat.Coprime a desc.modulus →
      Nat.Coprime (a % desc.modulus) desc.modulus := fun a ha => by
    rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hu_cop : Nat.Coprime u desc.modulus := ZMod.val_coe_unit_coprime u_unit
  have hid_cop : Nat.Coprime idVal desc.modulus := by
    dsimp only [idVal]
    rw [powMod_of_ne_zero desc.modulus_pos.ne']
    exact hmod_cop _ ((ZMod.val_coe_unit_coprime (x ^ desc.e)).mul_left
      (hmod_cop _ (hu_cop.pow_left desc.e)))
  have hpow : powMod desc.modulus u desc.e ≡ u ^ desc.e [MOD desc.modulus] := by
    rw [powMod_of_ne_zero desc.modulus_pos.ne']
    exact Nat.mod_modEq _ _
  have hid_eq : idVal ≡ y * u ^ desc.e [MOD desc.modulus] :=
    (Nat.mod_modEq _ _).trans (hpow.mul_left y)
  have hy_zmod : (y : ZMod desc.modulus) =
      ((desc.unitResidue x : ℕ) : ZMod desc.modulus) ^ desc.e := by
    change ((x ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      ((x : ZMod desc.modulus).val : ZMod desc.modulus) ^ desc.e
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  exact ⟨hid_cop, hid_eq, hy_zmod⟩

private theorem shamirForkExtractOut_eq_of_results {w B : ℕ}
    (desc : RSADesc) (hw : 2 ^ w < desc.e.minFac) (banks : ShamirForkBanks)
    (targetIdx : ℕ) (x u_unit : (ZMod desc.modulus)ˣ)
    (hu_eq : banks.uSlots.getD targetIdx 1 = zmodUnitToNat u_unit)
    (ht_target : banks.targetIdx = targetIdx)
    (r1 r2 : ShamirForkResult) (j : Fin (B + 1))
    {h h' : Fin (B + 1) → BitString w} (hne : h j ≠ h' j)
    (h1_tag : r1.forkTag = j.val + 1) (h1_slot : r1.slot = banks.targetIdx)
    (h1_ch : r1.challenge = List.ofFn (h j))
    (h2_tag : r2.forkTag = j.val + 1) (h2_slot : r2.slot = banks.targetIdx)
    (h2_ch : r2.challenge = List.ofFn (Probability.Forking.splice j h h' j))
    (hver1 : verifyWord desc.publicKey
      ((banks.y * powMod desc.modulus (banks.uSlots.getD banks.targetIdx 1) desc.e) % desc.modulus)
      (challengeVal r1.challenge) r1.sig = true)
    (hver2 : verifyWord desc.publicKey
      ((banks.y * powMod desc.modulus (banks.uSlots.getD banks.targetIdx 1) desc.e) % desc.modulus)
      (challengeVal r2.challenge) r2.sig = true)
    (hy_eq : banks.y = zmodUnitToNat (x ^ desc.e))
    (ht_eq : (decodeSig r1.sig).1 = (decodeSig r2.sig).1) :
    r1.forkTag = j.val + 1 ∧ r2.forkTag = j.val + 1 ∧
      shamirForkExtractOut desc.publicKey banks r1 r2 % desc.modulus =
        (desc.unitResidue x).val := by
  obtain ⟨hid_cop, hid_eq, hy_zmod⟩ := shamirIdVal_coprime_and_modEq desc x u_unit
  rw [← hy_eq, ← hu_eq] at hid_cop hid_eq
  rw [← ht_target] at hid_cop hid_eq
  rw [← hy_eq] at hy_zmod
  have hu_cop : Nat.Coprime (banks.uSlots.getD banks.targetIdx 1) desc.modulus := by
    rw [ht_target, hu_eq]; exact ZMod.val_coe_unit_coprime u_unit
  have hsp_j : Probability.Forking.splice j h h' j = h' j := by
    simp only [Probability.Forking.splice, lt_self_iff_false, ↓reduceIte]
  have ⟨hof_ne, hch_ne⟩ := shamirFork_challengeVal_ne hne h1_ch (hsp_j ▸ h2_ch)
  have hcop_sub := coprime_sub_challengeVal (by rw [h1_ch, List.length_ofFn])
    (by rw [h2_ch, List.length_ofFn]) hof_ne hw
  obtain ⟨htc1, hsc1, hmod1⟩ := shamirFork_verify_modEq desc hid_cop _ _ hver1
  obtain ⟨_, hsc2, hmod2⟩ := shamirFork_verify_modEq desc hid_cop _ _ hver2
  rw [← ht_eq] at hmod2
  have hsk := forkExtractKeyWord_pow_modEq desc.modulus_pos hch_ne hcop_sub htc1 hsc1 hsc2
    hid_cop hmod1 hmod2
  have hunb := unblind_eq_of_pow_modEq desc (desc.unitResidue x).isLt hsk.1
    hu_cop hy_zmod (hsk.2.trans hid_eq)
  have hne_bool : (challengeVal r1.challenge != challengeVal r2.challenge) = true :=
    bne_iff_ne.mpr hch_ne
  have hcond : ((0 < r1.forkTag) && (r1.forkTag == r2.forkTag) &&
      (challengeVal r1.challenge != challengeVal r2.challenge) &&
      (r1.slot == banks.targetIdx) && (r2.slot == banks.targetIdx)) = true := by
    simp only [h1_tag, h2_tag, hne_bool, h1_slot, h2_slot, Nat.zero_lt_succ, decide_true,
      beq_self_eq_true, Bool.and_self]
  refine ⟨h1_tag, h2_tag, ?_⟩
  simp only [shamirForkExtractOut, hcond, ↓reduceIte,
    Nat.mod_eq_of_lt (Nat.mod_lt _ desc.modulus_pos)]
  exact hunb

private theorem shamirForkExtract_eq_of_onTapes {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (desc : RSADesc) (hw : 2 ^ w < desc.e.minFac)
    (tape : List Bool) (targetIdx : ℕ)
    (uVec rVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (x : (ZMod desc.modulus)ˣ) (default : BitString w)
    {j : Fin (savedCoinBudget c d keyC keyD n + 1)}
    {h h' : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w}
    (hne : h j ≠ h' j)
    (hj1 : (OracleComp.runWithAnswers default
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
          (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) tape)
      (List.ofFn h)).1.1 = some j.val)
    (hj2 : (OracleComp.runWithAnswers default
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
          (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) tape)
      (List.ofFn (Probability.Forking.splice j h h'))).1.1 = some j.val) :
    let banks := banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
      (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])
    let prog := shamirTargetForkProgram (w := w) machine c d keyC keyD n desc.publicKey banks tape
    let out := OracleComp.runWithAnswers default prog (List.ofFn h)
    let out' :=
      OracleComp.runWithAnswers default prog (List.ofFn (Probability.Forking.splice j h h'))
    out.1.2.forkTag = j.val + 1 ∧ out'.1.2.forkTag = j.val + 1 ∧
      shamirForkExtractOut desc.publicKey banks out.1.2 out'.1.2 % desc.modulus =
        (desc.unitResidue x).val := by
  intro banks prog out out'
  dsimp only [out, out', prog]
  have hlen_u : banks.uSlots.length = savedCoinBudget c d keyC keyD n + 1 := by
    simp only [banks, banksOfVals, List.length_ofFn]
  have hlen_a : banks.answers.length = savedCoinBudget c d keyC keyD n + 1 := by
    simp only [banks, banksOfVals, List.length_replicate]
  obtain ⟨h1_tag, h1_slot, h1_slot_lt, h1_ch, h1_rest⟩ :=
    (shamirTargetForkProgram_run_specs machine c d keyC keyD n desc.publicKey banks
      tape default h hlen_u hlen_a).1 j hj1
  obtain ⟨h2_tag, h2_slot, _, h2_ch, h2_rest⟩ :=
    (shamirTargetForkProgram_run_specs machine c d keyC keyD n desc.publicKey banks
      tape default (Probability.Forking.splice j h h') hlen_u hlen_a).1 j hj2
  obtain ⟨hver1, hq1⟩ := h1_rest desc.modulus_pos
  obtain ⟨hver2, hq2⟩ := h2_rest desc.modulus_pos
  have ht_eq := shamirFork_ht_eq machine c d keyC keyD n desc tape banks default hq1 hq2
  have hslot_lt : targetIdx < savedCoinBudget c d keyC keyD n + 1 := by
    change banks.targetIdx < savedCoinBudget c d keyC keyD n + 1
    rw [← h1_slot]; exact h1_slot_lt
  have hu_eq : banks.uSlots.getD targetIdx 1 = zmodUnitToNat (uVec ⟨targetIdx, hslot_lt⟩) :=
    List.getD_ofFn_of_lt _ hslot_lt 1
  exact shamirForkExtractOut_eq_of_results desc hw banks targetIdx x (uVec ⟨targetIdx, hslot_lt⟩)
    hu_eq rfl _ _ j hne h1_tag h1_slot h1_ch h2_tag h2_slot h2_ch hver1 hver2 rfl ht_eq

private structure ShamirFirstState (c d keyC keyD n w : ℕ) where
  desc : RSADesc
  x : (ZMod desc.modulus)ˣ
  tape : List Bool
  targetIdx : ℕ
  uVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ
  rVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ
  cVec : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w

private def ShamirFirstState.banks {c d keyC keyD n w : ℕ}
    (s : ShamirFirstState c d keyC keyD n w) (answers : List (List Bool)) : ShamirForkBanks :=
  banksOfVals s.desc (zmodUnitToNat (s.x ^ s.desc.e)) s.targetIdx s.uVec s.rVec s.cVec answers

private noncomputable def shamirFirstDist (gen : RSAGen) (c d keyC keyD n : ℕ)
    (challengeWidth : ℕ → ℕ) :
    PMF (ShamirFirstState c d keyC keyD n (challengeWidth n)) := do
  let desc ← gen n
  let x ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let tape ← BitString.uniformList (savedCoinBudget c d keyC keyD n)
  let targetIdx ← ProbComp.eval (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n + 1))
  let uVec ← Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
    (savedCoinBudget c d keyC keyD n + 1)
  let rVec ← Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
    (savedCoinBudget c d keyC keyD n + 1)
  let cVec ← PMF.uniformOfFintype
    (Fin (savedCoinBudget c d keyC keyD n + 1) → BitString (challengeWidth n))
  return ⟨desc, x, tape, targetIdx, uVec, rVec, cVec⟩

private noncomputable def shamirIdealRSAUnitGame {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ) : Game := do
  let B := savedCoinBudget c d keyC keyD n
  let w := challengeWidth n
  let s ← shamirFirstDist gen c d keyC keyD n challengeWidth
  let h ← PMF.uniformOfFintype (Fin (B + 1) → BitString w)
  let h' ← PMF.uniformOfFintype (Fin (B + 1) → BitString w)
  let out ← ProbComp.eval (shamirRunFork machine c d keyC keyD
    (⟨n, s.desc.publicKey, s.tape, s.banks (List.ofFn fun i => List.ofFn (h i))⟩,
      List.ofFn fun i => List.ofFn (h' i)))
  return decide ((⟨out % s.desc.modulus, Nat.mod_lt _ s.desc.modulus_pos⟩ :
    Fin s.desc.modulus) = s.desc.unitResidue s.x)

private noncomputable def shamirIdealBankGameDesc {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (w : ℕ) (desc : RSADesc)
    (uLaw : ProbComp ℕ) : Game :=
  let B := savedCoinBudget c d keyC keyD n
  (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun x =>
  (BitString.uniformList B).bind fun tape =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
  (ProbComp.eval (OracleComp.replicate (B + 1) uLaw)).bind fun uSlots =>
  (ProbComp.eval (OracleComp.replicate (B + 1) uLaw)).bind fun signNonces =>
  (ProbComp.eval (OracleComp.replicate (B + 1) (BitString.sampleList w))).bind fun signChals =>
  (ProbComp.eval (OracleComp.replicate (B + 1) (BitString.sampleList w))).bind fun answers =>
  (ProbComp.eval (OracleComp.replicate (B + 1) (BitString.sampleList w))).bind fun answers' =>
  (ProbComp.eval (shamirRunFork machine c d keyC keyD
    (⟨n, desc.publicKey, tape,
      ⟨zmodUnitToNat (x ^ desc.e), targetIdx, uSlots, signNonces, signChals, answers⟩⟩,
      answers'))).bind fun out =>
  PMF.pure (decide ((⟨out % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) =
    desc.unitResidue x))

private theorem eval_replicate_zmodUnit {N m : ℕ} [NeZero N] :
    ProbComp.eval (OracleComp.replicate m (zmodUnitToNat <$> ProbComp.uniform (ZMod N)ˣ)) =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod N)ˣ) m).map
        (fun v => List.ofFn fun i => zmodUnitToNat (v i)) := by
  have h1 : ProbComp.eval (zmodUnitToNat <$> ProbComp.uniform (ZMod N)ˣ) =
      (ProbComp.eval (ProbComp.uniform (ZMod N)ˣ)).map zmodUnitToNat := by
    simp [ProbComp.eval_map]
  rw [ProbComp.eval_replicate_map h1 m, ProbComp.eval_replicate_iid, ProbComp.eval_uniform,
    PMF.map_comp]
  congr 1
  funext v
  exact List.map_ofFn

private theorem eval_replicate_sampleList_ofFn {m w : ℕ} :
    ProbComp.eval (OracleComp.replicate m (BitString.sampleList w)) =
      (PMF.uniformOfFintype (Fin m → BitString w)).map
        (fun v => List.ofFn fun i => List.ofFn (v i)) := by
  rw [ProbComp.eval_replicate_sampleList]
  congr 1
  funext v
  exact List.map_ofFn

private theorem shamirIdealRSAUnitGame_eq_bind_bank {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ) :
    shamirIdealRSAUnitGame gen machine c d keyC keyD n challengeWidth =
      (gen n).bind fun desc =>
        shamirIdealBankGameDesc machine c d keyC keyD n (challengeWidth n) desc
          (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ) := by
  dsimp only [shamirIdealRSAUnitGame, shamirFirstDist, shamirIdealBankGameDesc]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind (gen n)) (funext fun desc => ?_)
  rw [eval_replicate_zmodUnit, eval_replicate_sampleList_ofFn]
  simp only [PMF.bind_map, Function.comp_def, ShamirFirstState.banks, banksOfVals]

private theorem closeTo_idealRSAUnitGame_real {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) :
    CloseTo (shamirIdealRSAUnitGame gen machine c d keyC keyD n challengeWidth)
      (rsaUnitInversionGame gen (shamirToRSAInverter machine c d keyC keyD challengeWidth) n)
      ((2 : ℝ≥0∞) * (savedCoinBudget c d keyC keyD n + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞)) := by
  let B := savedCoinBudget c d keyC keyD n
  let w := challengeWidth n
  rw [shamirIdealRSAUnitGame_eq_bind_bank, rsaUnitInversionGame_eq]
  have hy_eq : ∀ (desc : RSADesc) (x : (ZMod desc.modulus)ˣ),
      (desc.publicKey.eval (desc.unitResidue x)).val = zmodUnitToNat (x ^ desc.e) := fun d x => by
    rw [RSAPublicKey.val_eval, rsaEval, ← powMod_of_ne_zero d.modulus_pos.ne']
    change powMod d.modulus (zmodUnitToNat x) d.e = zmodUnitToNat (x ^ d.e)
    rw [← zmodUnitToNat_pow_e]
  have hrhs_eq : (do
      let desc ← gen n
      let x ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
      let x' ← ProbComp.eval (shamirToRSAInverter machine c d keyC keyD challengeWidth n
        desc.publicKey (desc.publicKey.eval (desc.unitResidue x)))
      return decide (x' = desc.unitResidue x)) =
      (gen n).bind fun desc =>
        shamirIdealBankGameDesc machine c d keyC keyD n w desc
          (sampleNonceWord n desc.modulus) := by
    refine congrArg (PMF.bind (gen n)) (funext fun desc =>
      congrArg (PMF.bind _) (funext fun x => ?_))
    simp only [shamirToRSAInverter, shamirSampleBanks, hy_eq,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  rw [hrhs_eq]
  have hclose_desc : ∀ desc ∈ (gen n).support,
      CloseTo
        (shamirIdealBankGameDesc machine c d keyC keyD n w desc
          (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ))
        (shamirIdealBankGameDesc machine c d keyC keyD n w desc (sampleNonceWord n desc.modulus))
        ((2 : ℝ≥0∞) * (B + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞)) := by
    intro desc hdesc
    have hnq := hsize desc hdesc
    have h5 := (closeTo_sampleNonceWord_uniform desc n hnq.1 hnq.2).symm
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)] at h5
    have h1 : CloseTo (ProbComp.eval (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ))
        (ProbComp.eval (sampleNonceWord n desc.modulus)) (5 / 2 ^ n : ℝ≥0∞) := by
      simpa only [ProbComp.eval_map, ProbComp.eval_uniform, ENNReal.coe_ofNat, ENNReal.coe_pow]
        using h5
    have hrep := CloseTo.eval_replicate h1 (B + 1)
    dsimp only [shamirIdealBankGameDesc]
    peel_binds _ _ _
    refine (hrep.bind fun _ _ => hrep.bind fun _ _ => CloseTo.refl _).mono ?_
    rw [add_zero, ← two_mul, mul_assoc]
  refine (CloseTo.bind_right_tsum (gen n) hclose_desc).mono ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem mem_gen_support_of_shamirFirstDist {gen : RSAGen} {c d keyC keyD n : ℕ}
    {challengeWidth : ℕ → ℕ}
    {s : ShamirFirstState c d keyC keyD n (challengeWidth n)}
    (hs : s ∈ (shamirFirstDist gen c d keyC keyD n challengeWidth).support) :
    s.desc ∈ (gen n).support := by
  dsimp only [shamirFirstDist] at hs
  supp_cases hs
  assumption

private theorem shamirForkPass_eval_withAnswers {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (desc : RSADesc) (y targetIdx : ℕ)
    (uVec rVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (tape : List Bool) (default : BitString w)
    (ans : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w) :
    let banks0 := banksOfVals desc y targetIdx uVec rVec cVec
      (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])
    let banks := banksOfVals desc y targetIdx uVec rVec cVec
      (List.ofFn fun i => List.ofFn (ans i))
    ProbComp.eval (shamirForkPass machine c d keyC keyD ⟨n, desc.publicKey, tape, banks⟩) =
      PMF.pure (OracleComp.runWithAnswers default
        (shamirTargetForkProgram (w := w) machine c d keyC keyD n desc.publicKey banks0 tape)
        (List.ofFn ans)).1.2 := by
  intro banks0 banks
  have ha : banks.answers = List.map List.ofFn (List.ofFn ans) := by
    dsimp only [banks, banksOfVals]
    exact (List.map_ofFn (f := ans) (g := List.ofFn)).symm
  rw [eval_shamirForkPass (w := w) machine c d keyC keyD n desc.publicKey banks tape ans ha
    default]
  have hcongr := shamirTypedProgram_withAnswers (w := w) machine c d keyC keyD n
    desc.publicKey banks0 banks.answers tape
    (by simp only [banks, banks0, banksOfVals, List.length_ofFn, List.length_replicate])
  have hbanks_eq : banks0.withAnswers banks.answers = banks := rfl
  rw [hbanks_eq] at hcongr
  dsimp only [OracleComp.forkingAlgorithm, OracleComp.runWithAnswersOutput, shamirTargetForkProgram]
  rw [OracleComp.runWithAnswers_map]
  dsimp only
  rw [← hcongr]

private theorem shamirForkExtractOut_banks_congr (pk : RSAPublicKey) (b₁ b₂ : ShamirForkBanks)
    (ht : b₁.targetIdx = b₂.targetIdx) (hu : b₁.uSlots = b₂.uSlots)
    (r₁ r₂ : ShamirForkResult) :
    shamirForkExtractOut pk b₁ r₁ r₂ = shamirForkExtractOut pk b₂ r₁ r₂ := by
  simp only [shamirForkExtractOut, ht, hu]

private theorem banksOfVals_with_answers {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (ans₁ ans₂ : List (List Bool)) :
    let b := banksOfVals desc y targetIdx uVec rVec cVec ans₁
    ({ y := b.y, targetIdx := b.targetIdx, uSlots := b.uSlots,
       signNonces := b.signNonces, signChals := b.signChals, answers := ans₂ } :
       ShamirForkBanks) = banksOfVals desc y targetIdx uVec rVec cVec ans₂ :=
  rfl

private theorem fork_onTapes_idealShamirUnitInversion {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let first := shamirFirstDist gen c d keyC keyD n challengeWidth
    let default : BitString (challengeWidth n) := fun _ => false
    let prog := fun s : ShamirFirstState c d keyC keyD n (challengeWidth n) =>
      shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
        (s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) s.tape
    ∀ s ∈ first.support, ∀ h h',
      (Probability.Forking.onTapes
        (OracleComp.forkingAlgorithm default (savedCoinBudget c d keyC keyD n + 1) prog)
        s h h').isSome = true →
      (do
        let banks := s.banks (List.ofFn fun i => List.ofFn (h i))
        let out ← ProbComp.eval (shamirRunFork machine c d keyC keyD
          (⟨n, s.desc.publicKey, s.tape, banks⟩, List.ofFn fun i => List.ofFn (h' i)))
        PMF.pure (decide ((⟨out % s.desc.modulus, Nat.mod_lt _ s.desc.modulus_pos⟩ :
          Fin s.desc.modulus) = s.desc.unitResidue s.x))) true = 1 := by
  intro first default prog s hs h h' hsome
  rcases s with ⟨desc, x, tape, targetIdx, uVec, rVec, cVec⟩
  have hmem : desc ∈ (gen n).support := mem_gen_support_of_shamirFirstDist hs
  rw [Option.isSome_iff_exists] at hsome
  rcases hsome with ⟨⟨j, out, out'⟩, hon⟩
  dsimp only [Probability.Forking.onTapes] at hon
  cases halg1 : (OracleComp.forkingAlgorithm default (savedCoinBudget c d keyC keyD n + 1)
      prog ⟨desc, x, tape, targetIdx, uVec, rVec, cVec⟩ h).1 with
  | none => simp [halg1] at hon
  | some j1 =>
    simp only [halg1] at hon
    split_ifs at hon with hcond
    rcases hon with ⟨rfl, rfl, rfl⟩
    have hcond1 := hcond.1
    dsimp only [OracleComp.forkingAlgorithm] at halg1 hcond1
    have hj1 := (OracleComp.validIndex_eq_some halg1).1
    have hj2 := (OracleComp.validIndex_eq_some hcond1).1
    dsimp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
      prog, ShamirFirstState.banks, default] at hj1 hj2
    have hsp := shamirForkExtract_eq_of_onTapes (w := challengeWidth n) machine c d keyC keyD n
      desc (hw desc hmem) tape targetIdx uVec rVec cVec x (fun _ => false)
      (j := j) (h := h) (h' := h') hcond.2 hj1 hj2
    have hpass1 := shamirForkPass_eval_withAnswers machine c d keyC keyD n desc
      (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec tape (fun _ => false) h
    have hb2 : ((List.ofFn fun i : Fin (savedCoinBudget c d keyC keyD n + 1) =>
        List.ofFn (h i)).take (j.val + 1 - 1) ++
        (List.ofFn fun i : Fin (savedCoinBudget c d keyC keyD n + 1) =>
        List.ofFn (h' i)).drop (j.val + 1 - 1)) =
        List.ofFn fun i => List.ofFn (Probability.Forking.splice j h h' i) := by
      rw [Nat.add_sub_cancel]
      change List.take j.val (List.ofFn (List.ofFn ∘ h)) ++
        List.drop j.val (List.ofFn (List.ofFn ∘ h')) =
        List.ofFn (List.ofFn ∘ Probability.Forking.splice j h h')
      rw [← List.map_ofFn, ← List.map_ofFn, ← List.map_ofFn, ← List.map_take,
        ← List.map_drop, ← List.map_append, ← Probability.Forking.ofFn_splice]
    have hpass2 := shamirForkPass_eval_withAnswers machine c d keyC keyD n desc
      (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec tape (fun _ => false)
      (Probability.Forking.splice j h h')
    have hbanks_ans : (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
        (List.ofFn fun i => List.ofFn (h i))).answers = List.ofFn fun i => List.ofFn (h i) :=
      rfl
    dsimp only [shamirRunFork, ShamirFirstState.banks]
    rw [ProbComp.eval_bind, PMF.monad_bind_eq_bind, hpass1, PMF.pure_bind, hsp.1, hbanks_ans,
      hb2, banksOfVals_with_answers, ProbComp.eval_bind, hpass2, PMF.pure_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    refine (congrArg (fun b : Bool => (PMF.pure b : PMF Bool) true = 1)
      (decide_eq_true (Fin.ext ?_))).mpr (by simp)
    dsimp only
    refine (Nat.mod_mod _ desc.modulus).trans ?_
    refine (congrArg (· % desc.modulus) (shamirForkExtractOut_banks_congr desc.publicKey _
      (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
        (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) rfl rfl _ _)).trans ?_
    exact hsp.2.2

private theorem fork_le_idealUnitInversion {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let B := savedCoinBudget c d keyC keyD n
    let w := challengeWidth n
    let default : BitString w := fun _ => false
    let first := shamirFirstDist gen c d keyC keyD n challengeWidth
    let prog := fun s : ShamirFirstState c d keyC keyD n w =>
      shamirTargetForkProgram (w := w) machine c d keyC keyD n s.desc.publicKey
        (s.banks (List.replicate (B + 1) [])) s.tape
    (PMF.map Option.isSome
      (Probability.Forking.fork first (OracleComp.forkingAlgorithm default (B + 1) prog))) true ≤
      (rsaUnitInversionGame gen (shamirToRSAInverter machine c d keyC keyD challengeWidth) n) true +
        (2 : ℝ≥0∞) * (B + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) := by
  intro B w default first prog
  have hle_ideal :
      (PMF.map Option.isSome
        (Probability.Forking.fork first (OracleComp.forkingAlgorithm default (B + 1) prog))) true ≤
        (shamirIdealRSAUnitGame gen machine c d keyC keyD n challengeWidth) true := by
    dsimp only [Probability.Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.map_bind, shamirIdealRSAUnitGame]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun s hs => ?_
    rw [PMF.map_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun h _ => ?_
    rw [PMF.map_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun h' _ => ?_
    dsimp only [Function.comp_def, PMF.monad_pure_eq_pure]
    rw [PMF.pure_map, PMF.pure_apply]
    by_cases hsome : (Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
        s h h').isSome = true
    · rw [fork_onTapes_idealShamirUnitInversion gen machine c d keyC keyD n challengeWidth hw s hs
        h h' hsome, hsome]
      simp
    · simp [hsome]
  have hclose := (closeTo_idealRSAUnitGame_real gen machine c d keyC keyD n challengeWidth
    hsize) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hclose
  exact hle_ideal.trans hclose

private theorem hop7_countingUniform_le_validIndex {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ) :
    let first := shamirFirstDist gen c d keyC keyD n challengeWidth
    (first.bind fun s =>
      ((interpret OracleComp.countingUniform
        (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
          (s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) s.tape)).run 0).map
        fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = s.targetIdx)) true ≤
      (first.bind fun s =>
        ((interpret OracleComp.countingUniform
          (shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n
            s.desc.publicKey (s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) []))
            s.tape)).run 0).bind fun run =>
          PMF.pure
            (OracleComp.validIndex (savedCoinBudget c d keyC keyD n + 1) run.2
              (OracleComp.forkNamedPosition run)).isSome)
        true := by
  intro first
  let default : BitString (challengeWidth n) := fun _ => false
  refine Probability.PMF.bind_apply_mono_on_support first true fun s _ => ?_
  set banks := s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])
  have hbd1 : OracleComp.IsQueryBounded
      (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey banks
        s.tape) (savedCoinBudget c d keyC keyD n + 1) := by
    dsimp only [shamirTypedProgram]
    refine OracleComp.IsCostBounded.bind
      (isQueryBounded_interpret_shamirTypedStep s.desc.publicKey banks _
        (isQueryBounded_savedShamirReplay machine
          (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
          (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _)
          c d keyC keyD n (encRSAPublicKey s.desc.publicKey) s.tape) _)
      (isQueryBounded_shamirTypedFinish banks.answers.length s.desc.publicKey banks)
  rw [OracleComp.run_interpret_countingUniform_eq default _ hbd1 0,
    OracleComp.run_interpret_countingUniform_eq default _
      (isQueryBounded_shamirTargetForkProgram machine c d keyC keyD n _ _ _) 0]
  rw [PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_map]
  simp only [Function.comp_def, zero_add]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ans _ => ?_
  by_cases hpos : (0 < (OracleComp.runWithAnswers default
      (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey banks
        s.tape) (List.ofFn ans)).1.2.forkTag ∧
      (OracleComp.runWithAnswers default (shamirTypedProgram (w := challengeWidth n) machine c d
        keyC keyD n s.desc.publicKey banks s.tape) (List.ofFn ans)).1.2.slot = s.targetIdx)
  · have hspec := (shamirTargetForkProgram_run_specs (w := challengeWidth n) machine c d keyC keyD n
      s.desc.publicKey banks s.tape default ans
      (by simp only [banks, ShamirFirstState.banks, banksOfVals, List.length_ofFn])
      (by simp only [banks, ShamirFirstState.banks, banksOfVals, List.length_replicate])).2
    have hpos' : 0 < (OracleComp.runWithAnswers default
        (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
          banks s.tape) (List.ofFn ans)).1.2.forkTag ∧
        (OracleComp.runWithAnswers default (shamirTypedProgram (w := challengeWidth n) machine c d
          keyC keyD n s.desc.publicKey banks s.tape) (List.ofFn ans)).1.2.slot =
          banks.targetIdx := hpos
    obtain ⟨j, hj1, hj2⟩ := hspec hpos'
    have hval : (OracleComp.validIndex (savedCoinBudget c d keyC keyD n + 1)
        (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := challengeWidth n)
          machine c d keyC keyD n s.desc.publicKey banks s.tape) (List.ofFn ans)).2.length
        (OracleComp.forkNamedPosition ((OracleComp.runWithAnswers default
          (shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
            banks s.tape) (List.ofFn ans)).1,
          (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := challengeWidth n)
            machine c d keyC keyD n s.desc.publicKey banks s.tape)
            (List.ofFn ans)).2.length))).isSome = true := by
      simp only [OracleComp.validIndex, OracleComp.forkNamedPosition,
        OracleComp.runWithAnswersOutput, hj1, Option.bind_some, j.isLt, hj2,
        and_self, ↓reduceDIte, Option.isSome_some]
    rw [decide_eq_true hpos, hval]
  · rw [decide_eq_false hpos, PMF.pure_apply]
    simp only [reduceCtorEq, ↓reduceIte, zero_le]

private theorem hop7_ideal_toReal_le {k : ℕ} {Control : Type}
    (gen : RSAGen) (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac)
    {p : ℝ≥0∞}
    (hp : p ≤
      (Probability.dyadicSize (savedCoinBudget c d keyC keyD n + 1) : ℝ≥0∞) *
        ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
          ((interpret OracleComp.countingUniform
            (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
              (s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) []))
              s.tape)).run 0).map
            fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = s.targetIdx)) true) :
    let B := savedCoinBudget c d keyC keyD n
    let w := challengeWidth n
    let succ := Game.succProbability
      (rsaUnitInversionGame gen (shamirToRSAInverter machine c d keyC keyD challengeWidth) n)
    p.toReal ≤ (Probability.dyadicSize (B + 1) : ℝ) *
      (((B + 1 : ℕ) : ℝ) / (2 ^ w : ℝ) +
        √(((B + 1 : ℕ) : ℝ) *
          ((succ : ℝ) + 2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / (2 ^ n : ℝ))))) := by
  intro B w succ
  set default : BitString w := fun _ => false
  set first := shamirFirstDist gen c d keyC keyD n challengeWidth
  set prog := fun s : ShamirFirstState c d keyC keyD n w =>
    shamirTargetForkProgram (w := w) machine c d keyC keyD n s.desc.publicKey
      (s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) s.tape
  set rhsProb : ℝ≥0∞ :=
    (first.bind fun s =>
      ((interpret OracleComp.countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex (B + 1) run.2 (OracleComp.forkNamedPosition run)).isSome)
      true
  have hle_rhs := hop7_countingUniform_le_validIndex gen machine c d keyC keyD n challengeWidth
  have hp' : p ≤ (Probability.dyadicSize (B + 1) : ℝ≥0∞) * rhsProb :=
    hp.trans (mul_le_mul_of_nonneg_left hle_rhs zero_le)
  have hfork_le : (PMF.map Option.isSome
      (Probability.Forking.fork first (OracleComp.forkingAlgorithm default (B + 1) prog))) true ≤
      (succ : ℝ≥0∞) + (2 : ℝ≥0∞) * (B + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) := by
    rw [Game.coe_succProbability_ennreal]
    exact fork_le_idealUnitInversion gen machine c d keyC keyD n challengeWidth hsize hw
  have hsucc_ne : (succ : ℝ≥0∞) + (2 : ℝ≥0∞) * (B + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (pow_ne_zero _ (by norm_num)))
  have hrhs_real := OracleComp.toReal_le_add_sqrt_fork_of_le first prog default
    (fun s => isQueryBounded_shamirTargetForkProgram machine c d keyC keyD n _ _ _)
    (ε := 0) ENNReal.zero_ne_top (by simpa only [add_zero] using le_rfl) hfork_le hsucc_ne
  have hcard : Fintype.card (BitString w) = 2 ^ w := by simp
  have htoReal : p.toReal ≤ (Probability.dyadicSize (B + 1) : ℝ) * rhsProb.toReal := by
    have hp_real := hp'
    ennreal_to_real at hp_real
    exact hp_real
  refine htoReal.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine hrhs_real.trans_eq ?_
  rw [hcard]
  ennreal_to_real
  dsimp only [B, w]
  push_cast
  ring_nf

/-! ### Main adaptive EUF-ID-CMA theorems -/

private theorem rsaDesc_totient_inv_le {n : ℕ} (desc : RSADesc) (hpn : n ≤ desc.p.size) :
    (desc.totient : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞) / 2 ^ n := by
  have hnat : 2 ^ n ≤ 4 * desc.totient := by
    have hqt : 1 ≤ desc.q - 1 := Nat.sub_pos_of_lt desc.hq.two_le
    rcases le_or_gt n 2 with hn | hn
    · have htot : 1 ≤ desc.totient := le_of_lt desc.totient_gt_one
      have hpow : 2 ^ n ≤ 4 := Nat.pow_le_pow_right (by norm_num) hn
      exact hpow.trans (Nat.le_mul_of_pos_right 4 htot)
    · have hp : 2 ^ (n - 1) ≤ desc.p := Nat.lt_size.mp (by omega)
      have hsub : 2 ^ (n - 2) ≤ desc.p - 1 := by
        have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
        omega
      calc
        2 ^ n = 2 ^ ((n - 2) + 2) := by rw [show n - 2 + 2 = n by omega]
        _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring
        _ ≤ 4 * ((desc.p - 1) * (desc.q - 1)) := by
          refine Nat.mul_le_mul_left 4 ?_
          simpa only [mul_one] using Nat.mul_le_mul hsub hqt
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
    (Or.inl (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one desc.totient_gt_one).ne'))
    (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hnat

private theorem minFac_lt_implies_two_le_e {w : ℕ} (desc : RSADesc) (hw : 2 ^ w < desc.e.minFac) :
    2 ≤ desc.e := by
  have h0 : desc.e ≠ 0 := by
    intro hzero
    have hcop := desc.he
    rw [hzero, Nat.coprime_zero_left] at hcop
    exact absurd hcop desc.totient_gt_one.ne'
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  exact (show 2 ≤ desc.e.minFac by omega).trans (Nat.minFac_le (Nat.pos_of_ne_zero h0))

private theorem hop1to4_closeTo_desc {n w B : ℕ} (desc : RSADesc)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size) (hw : 2 ^ w < desc.e.minFac)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hB : IsQueryBounded prog B) :
    CloseTo
      (((interpret (realShamirOracle n w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      (((interpret (simOverwriteOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
        (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)) := by
  have h1 : CloseTo
      (((interpret (realShamirOracle n w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      (((interpret (uniformSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞)) := by
    simpa only [add_zero] using
      (hop1_closeTo_uniformSign desc hpn hqn prog hB ⟨[], [], [], []⟩).bind
        fun _ _ => CloseTo.refl _
  rw [hop2_eq_touchSignOracle prog ⟨[], [], [], []⟩] at h1
  have h3 := hop3_closeTo_overwrite (w := w) (desc := desc) prog hB
  have h4 := hop4_eq_simSign desc (minFac_lt_implies_two_le_e desc hw) hw prog ⟨[], [], [], []⟩
  dsimp only [mapStatePowE, List.map] at h4
  rw [← h4] at h3
  refine (h1.trans h3).mono ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rsaDesc_totient_inv_le desc hpn) zero_le)

private theorem hop5to6_le_ideal_desc {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n w : ℕ) (desc : RSADesc) (tape : List Bool) :
    let B := savedCoinBudget c d keyC keyD n
    let prog := savedShamirReplay machine
      (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
      c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape)
    (((interpret (simOverwriteOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2) true ≤
      (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun x =>
          (ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
            (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
              fun uVec =>
              (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
                fun rVec =>
                (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
                  ((interpret OracleComp.countingUniform
                    (shamirTypedProgram (w := w) machine c d keyC keyD n desc.publicKey
                      (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
                        (List.replicate (B + 1) []))
                      tape)).run 0).map
                    fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = targetIdx)) true := by
  intro B prog
  have hbd := isQueryBounded_savedShamirReplay machine
    (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
    (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _)
    c d keyC keyD n (encRSAPublicKey desc.publicKey) tape
  rw [hop5_simOverwrite_eq_noTargetTyped desc (List.replicate (B + 1) []) prog hbd]
  set noTgt :
      (Fin (B + 1) → (ZMod desc.modulus)ˣ) → (Fin (B + 1) → (ZMod desc.modulus)ˣ) →
        (Fin (B + 1) → BitString w) → PMF Bool :=
    fun uVec rVec cVec =>
      ((interpret OracleComp.countingUniform
        (((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
          (fun req => shamirTypedStep (w := w) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec (List.replicate (B + 1) [])) req)
          prog).run ⟨[], [], [], [], false, 0, 0⟩).bind
          (shamirTypedFinish (w := w) (B + 1) desc.publicKey
            (banksOfVals desc 0 (B + 1) uVec rVec cVec (List.replicate (B + 1) []))))).run
        0).map fun run => decide (0 < run.1.2.forkTag)
  have hlhs_eq :
      ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun rVec =>
          (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
            noTgt uVec rVec cVec) =
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
          fun rVec => (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
            (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
              fun uVec => noTgt uVec rVec cVec) := by
    pmf_swap
  have hle_mid :
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
          fun rVec => (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
            (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
              fun uVec => noTgt uVec rVec cVec) true ≤
      (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun x =>
          (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
            fun rVec => (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
              (ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
                (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
                  fun uVec => ((interpret OracleComp.countingUniform
                    (shamirTypedProgram (w := w) machine c d keyC keyD n desc.publicKey
                      (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
                        (List.replicate (B + 1) []))
                      tape)).run 0).map
                    fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = targetIdx)) true := by
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun x _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun rVec _ =>
        Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun cVec _ => ?_
    simpa only [noTgt, shamirTypedProgram, banksOfVals, List.length_replicate, B, prog,
      PFunctor.FreeM.bind_eq_bind] using
      hop6_noTarget_le_dyadic_target desc (List.replicate (B + 1) []) prog hbd rVec cVec x
  refine (le_of_eq (congrArg (fun m : PMF Bool => m true) hlhs_eq)).trans
    (hle_mid.trans_eq (congrArg ((Probability.dyadicSize (B + 1) : ℝ≥0∞) * ·)
      (congrArg (fun m : PMF Bool => m true) (by pmf_swap))))

private theorem hop1to6_le_idealTarget {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let B := savedCoinBudget c d keyC keyD n
    let w := challengeWidth n
    let err : ℝ≥0∞ := (B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
      (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)
    shamirIBSEufIdCmaGame gen challengeWidth program n true ≤
      (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
        ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
          ((interpret OracleComp.countingUniform
            (shamirTypedProgram (w := w) machine c d keyC keyD n s.desc.publicKey
              (s.banks (List.replicate (B + 1) [])) s.tape)).run 0).map
            fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = s.targetIdx)) true + err := by
  intro B w err
  let simGame : Game := (gen n).bind fun desc =>
    (BitString.uniformList B).bind fun tape =>
      ((interpret (simOverwriteOracle w desc) (savedShamirReplay machine
        (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape))).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2
  have hclose_desc : ∀ desc ∈ (gen n).support,
      CloseTo
        ((ProbOracleComp.runWith (realShamirOracle n w desc)
          (program n (encRSAPublicKey desc.publicKey)) ⟨[], [], [], []⟩).bind
          fun p => shamirFinishCheck w desc p.1 p.2)
        ((BitString.uniformList B).bind fun tape =>
          ((interpret (simOverwriteOracle w desc) (savedShamirReplay machine
            (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
            c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape))).run ⟨[], [], [], []⟩).bind
            fun p => shamirSimFinishCheck w desc p.1 p.2)
        err := by
    intro desc hdesc
    have hpk := hkey desc hdesc
    rw [runWith_shamir_eq_savedShamirReplay program machine c d keyC keyD hpk
      (realShamirOracle n w desc) ⟨[], [], [], []⟩ (hcoins _ hpk _ _ _), PMF.bind_bind]
    refine ((CloseTo.refl (BitString.uniformList B)).bind fun tape _ => ?_).mono
      (by rw [zero_add])
    exact hop1to4_closeTo_desc desc (hsize desc hdesc).1 (hsize desc hdesc).2
      (hw desc hdesc) _ (isQueryBounded_savedShamirReplay machine _
        (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _) c d keyC keyD n
        (encRSAPublicKey desc.publicKey) tape)
  have hclose : CloseTo (shamirIBSEufIdCmaGame gen challengeWidth program n) simGame err := by
    dsimp only [shamirIBSEufIdCmaGame, PMF.monad_bind_eq_bind]
    refine (CloseTo.bind_right_tsum (gen n) hclose_desc).mono ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h1 := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  have h2 : simGame true ≤ (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
      ((gen n).bind fun desc =>
        (BitString.uniformList B).bind fun tape =>
          (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun x =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
              (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
                fun uVec =>
                (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind
                  fun rVec =>
                  (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
                    ((interpret OracleComp.countingUniform
                      (shamirTypedProgram (w := w) machine c d keyC keyD n desc.publicKey
                        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
                          (List.replicate (B + 1) []))
                        tape)).run 0).map
                      fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = targetIdx)) true := by
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun desc _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun tape _ =>
        hop5to6_le_ideal_desc machine c d keyC keyD n w desc tape
  refine h2.trans_eq (congrArg ((Probability.dyadicSize (B + 1) : ℝ≥0∞) * ·)
    (congrArg (fun m : PMF Bool => m true) ?_))
  simp only [shamirFirstDist, ShamirFirstState.banks, pmf_norm]
  pmf_swap

/-- Concrete per-parameter adaptive `EUF-ID-CMA` security bound for RSA Shamir IBS: on any
security parameter `n` where keys in `(gen n).support` fit within `keyC * (n + 1) ^ keyD`,
have `n`-bit prime factors, and satisfy `2 ^ challengeWidth n < desc.e.minFac`, the forging
probability of `program` is bounded by the RSA unit-inversion probability of
`shamirToRSAInverter machine c d keyC keyD challengeWidth`. -/
theorem succProbability_shamirIBSEufIdCma_le {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let B := savedCoinBudget c d keyC keyD n
    let w := challengeWidth n
    let succ := Game.succProbability
      (rsaUnitInversionGame gen (shamirToRSAInverter machine c d keyC keyD challengeWidth) n)
    (Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) : ℝ) ≤
      (B : ℝ) * ((5 : ℝ) / 2 ^ n) +
        (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) +
        (Probability.dyadicSize (B + 1) : ℝ) *
          (((B + 1 : ℕ) : ℝ) / (2 ^ w : ℝ) +
            √(((B + 1 : ℕ) : ℝ) *
              ((succ : ℝ) + 2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n : ℝ)))) := by
  intro B w succ
  set rhsMid : ℝ≥0∞ := (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
    ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
      ((interpret OracleComp.countingUniform
        (shamirTypedProgram (w := w) machine c d keyC keyD n s.desc.publicKey
          (s.banks (List.replicate (B + 1) [])) s.tape)).run 0).map
        fun run => decide (0 < run.1.2.forkTag ∧ run.1.2.slot = s.targetIdx)) true
  set err : ℝ≥0∞ := (B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
    (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)
  have hrhsNe : rhsMid ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
  have h1 : (Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) : ℝ≥0∞) ≤
      rhsMid + err := by
    rw [Game.coe_succProbability_ennreal]
    exact hop1to6_le_idealTarget gen challengeWidth program machine c d keyC keyD n
      hkey hcoins hsize hw
  ennreal_to_real at h1
  dsimp only [err] at h1
  ennreal_to_real at h1
  have h7 := hop7_ideal_toReal_le gen machine c d keyC keyD n challengeWidth hsize hw
    (p := rhsMid) le_rfl
  linarith [h1, h7]

end Cslib.Crypto.ShamirIBS

namespace Cslib.Crypto

open ShamirIBS Turing.MultiTapeTM
open scoped NNReal

/-- Adaptive `EUF-ID-CMA` security of word-level RSA Shamir IBS under `RSAUnitOneWay`:
if `challengeWidth` is unary polynomial-time computable with `1 / 2 ^ challengeWidth n`
negligible, public keys in `(gen n).support` have polynomially bounded encoded length, prime
factors have at least `n` bits eventually, and `2 ^ challengeWidth n < desc.e.minFac` eventually,
then `ShamirIBS.EUFIDCMA gen challengeWidth` holds. -/
theorem RSAUnitOneWay.shamirIBSEufIdCma {gen : RSAGen} (h : RSAUnitOneWay gen)
    {challengeWidth : ℕ → ℕ}
    (hwidth : _root_.Turing.MultiTapeTM.ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth := by
  intro program hprog
  obtain ⟨p, hp, hpk⟩ := hkey
  obtain ⟨keyD, hpd⟩ := hp
  obtain ⟨k, Control, hfinite, machine, c, d, -, -, hcoins⟩ :=
    hprog.exists_savedCoins_of_length_le 1 keyD
  have hinv := h _ (isPPT_shamirToRSAInverter machine c d 1 keyD hwidth)
  have hbudget : PolynomiallyBounded (Probability.savedCoinBudget c d 1 keyD) :=
    Probability.polynomiallyBounded_savedCoinBudget c d 1 keyD
  have hpk' : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ 1 * (n + 1) ^ keyD := by
    refine (hpk.and hpd).mono fun n ⟨hn1, hn2⟩ desc hdesc => ?_
    calc
      (encRSAPublicKey desc.publicKey).length ≤ p n := hn1 desc hdesc
      _ ≤ n ^ keyD := hn2
      _ ≤ 1 * (n + 1) ^ keyD := by
        rw [one_mul]
        exact Nat.pow_le_pow_left (Nat.le_succ n) _
  have hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) : ℝ) ≤
        (Probability.savedCoinBudget c d 1 keyD n : ℝ) * ((5 : ℝ) / 2 ^ n) +
          (((2 * Probability.savedCoinBudget c d 1 keyD n) *
              Probability.savedCoinBudget c d 1 keyD n +
            (2 * Probability.savedCoinBudget c d 1 keyD n) *
              (2 * Probability.savedCoinBudget c d 1 keyD n) : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) +
          ((2 * (Probability.savedCoinBudget c d 1 keyD n + 2) : ℕ) : ℝ) *
            (((Probability.savedCoinBudget c d 1 keyD n + 1 : ℕ) : ℝ) *
                ((1 / 2 ^ challengeWidth n : ℝ≥0) : ℝ) +
              √(((Probability.savedCoinBudget c d 1 keyD n + 1 : ℕ) : ℝ) *
                ((Game.succProbability (rsaUnitInversionGame gen
                  (shamirToRSAInverter machine c d 1 keyD challengeWidth) n) : ℝ) +
                  2 * ((Probability.savedCoinBudget c d 1 keyD n + 1 : ℕ) : ℝ) *
                    ((5 : ℝ) / 2 ^ n : ℝ)))) := by
    refine (hpk'.and (hsize.and hw)).mono fun n ⟨hn_pk, hn_size, hn_w⟩ => ?_
    have hle := succProbability_shamirIBSEufIdCma_le gen challengeWidth program machine
      c d 1 keyD n hn_pk (hcoins n) hn_size hn_w
    set B := Probability.savedCoinBudget c d 1 keyD n
    have hch : (2 * B).choose 2 ≤ (2 * B) * (2 * B) := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hdy : Probability.dyadicSize (B + 1) ≤ 2 * (B + 2) :=
      (Probability.dyadicSize_le (B + 1)).trans_eq (by ring)
    have hchR : (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ) ≤
        (((2 * B) * B + (2 * B) * (2 * B) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hch _
    have hdyR : (Probability.dyadicSize (B + 1) : ℝ) ≤ ((2 * (B + 2) : ℕ) : ℝ) := by
      exact_mod_cast hdy
    have hdiv : ((B + 1 : ℕ) : ℝ) / (2 ^ challengeWidth n : ℝ) =
        ((B + 1 : ℕ) : ℝ) * ((1 / 2 ^ challengeWidth n : ℝ≥0) : ℝ) := by
      simp [div_eq_mul_inv]
    refine hle.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hchR (by positivity))) ?_)
    rw [hdiv]
    exact mul_le_mul_of_nonneg_right hdyR (by positivity)
  negligible eventually hbound

/-- Adaptive `EUF-ID-CMA` security of word-level RSA Shamir IBS under the standard `RSAOneWay`
assumption, obtained from `RSAOneWay.rsaUnitOneWay` and `RSAUnitOneWay.shamirIBSEufIdCma`. -/
theorem RSAOneWay.shamirIBSEufIdCma {gen : RSAGen} (h : RSAOneWay gen)
    {challengeWidth : ℕ → ℕ}
    (hwidth : _root_.Turing.MultiTapeTM.ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth :=
  h.rsaUnitOneWay.shamirIBSEufIdCma hwidth hchallenge hkey hsize hw

end Cslib.Crypto
