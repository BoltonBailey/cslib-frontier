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

/-!
# Adaptive EUF-ID-CMA Game and Assumption for Shamir IBS

Defines the real adaptive EUF-ID-CMA random-oracle security game (`ShamirOracleState`,
`realH1Query`, `realH2Query`, `realShamirOracle`, `shamirFinishCheck`, `shamirIBSEufIdCmaGame`)
and security notion (`EUFIDCMA`) for word-level RSA Shamir identity-based signatures.
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM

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

end Cslib.Crypto.ShamirIBS
