/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs

/-!
# Definitions for computational signer anonymity of word-level LSAG signatures

This module defines the two-stage adaptive word-ROM signer anonymity challenge, adversary,
admissibility predicate, security game, and asymptotic security property for the fixed-tag-base,
no-`Corrupt` word-level LSAG scheme of
`CslibFrontier/Crypto/Computational/LinkableRingSig/Scheme.lean` (intermediate step toward Liu,
Wei, and Wong, ACISP 2004, tracked in `#5293`, `#640`).

## Main definitions

* `Cslib.Crypto.WordLSAGAnonChallenge`, `Cslib.Crypto.encWordLSAGAnonChallenge`:
  challenge data `(ring, msg, idx0, idx1)` and its framed word encoding.
* `Cslib.Crypto.WordLSAGAnonAdversary`, `Cslib.Crypto.WordLSAGAnonAdversary.IsPPT`:
  two-stage adaptive word-ROM anonymity adversary and its uniform strict-PPT predicate.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonChallengeValid`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGFixedBaseNoCorruptAnonSecure`:
  challenge validity predicate, anonymity game, and asymptotic fixed-base, no-`Corrupt` signer
  anonymity security definition.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp

/-- Challenge `(ring, msg, idx0, idx1)` output by Phase 1 of an LSAG anonymity adversary. -/
@[ext]
structure WordLSAGAnonChallenge where
  /-- Encoded public-key ring for the challenge signature. -/
  ring : List (List Bool)
  /-- Message bit word to be signed in the challenge. -/
  msg : List Bool
  /-- First honest signer index in `ring`. -/
  idx0 : ℕ
  /-- Second honest signer index in `ring`. -/
  idx1 : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGAnonChallenge`. -/
enc_structure encWordLSAGAnonChallenge : WordLSAGAnonChallenge where
  ring : (encList encBits), msg : encBits, idx0 : encUnary, idx1 : encUnary

/-- Two-stage adaptive word-ROM adversary for LSAG signer anonymity. -/
structure WordLSAGAnonAdversary (F : DecodablePrimeOrderGroupFamily) where
  /-- Phase 1: choose challenge `(ring, msg, idx0, idx1)` and saved state word. -/
  choose : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool (WordLSAGAnonChallenge × List Bool)
  /-- Phase 2: given `(n, state, sig)`, output a distinguishing bit. -/
  guess : ℕ × List Bool × WordLSAGSig → FunctionOracleComp Bool Bool

/-- Uniform strict oracle-PPT certificate for both stages of a `WordLSAGAnonAdversary`. -/
structure WordLSAGAnonAdversary.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (adv : WordLSAGAnonAdversary F) : Prop where
  /-- Phase 1 is uniform strict oracle PPT. -/
  choosePPT : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F))
    (encProd encWordLSAGAnonChallenge encBits) adv.choose
  /-- Phase 2 is uniform strict oracle PPT. -/
  guessPPT : IsOraclePPTOn (encProd encUnary (encProd encBits encWordLSAGSig))
    encBool adv.guess

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Challenge admissibility predicate for LSAG anonymity: both indices pass `lsagSignPrecheck`,
both corresponding public keys belong to `pkList`, and neither was signed for in Phase 1. -/
@[expose] def lsagAnonChallengeValid (d : F.Desc) (hWord : List Bool)
    (pkList : List (List Bool)) (st1 : LSAGOracleState) (chal : WordLSAGAnonChallenge) : Bool :=
  F.lsagSignPrecheck d hWord chal.ring chal.idx0 &&
  F.lsagSignPrecheck d hWord chal.ring chal.idx1 &&
  let pk0 := chal.ring.getD chal.idx0 []
  let pk1 := chal.ring.getD chal.idx1 []
  pkList.contains pk0 && pkList.contains pk1 &&
  !st1.signedHonestKeys.contains pk0 && !st1.signedHonestKeys.contains pk1

/-- Word-level LSAG signer anonymity game parameterized by `bit ∈ {false, true}`. -/
@[expose] noncomputable def lsagAnonGame (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res1 ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
  let (chal, advState) := res1.1
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let idx := if bit then chal.idx1 else chal.idx0
    let pk := chal.ring.getD idx []
    match keyPairs.find? (fun p => p.1 == pk) with
    | some (_, skWord) =>
      let sigRes ← ProbOracleComp.runWith
        (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
        (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
      let res2 ← ProbOracleComp.runWith
        (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs
          (fun k => k == pk0 || k == pk1))
        (adv.guess (n, advState, sigRes.1)) { res1.2 with table := sigRes.2 }
      return res2.1
    | none => return false
  else
    return false

/-- Asymptotic word-level LSAG signer anonymity in the fixed-tag-base (`h` vs. `H₂(ring)`),
no-`Corrupt` shared random-oracle model (intermediate step toward Liu–Wei–Wong, ACISP 2004, `#5293`,
`#640`). -/
@[expose] def LSAGFixedBaseNoCorruptAnonSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ adv : WordLSAGAnonAdversary F, adv.IsPPT →
    Negligible fun n =>
      Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
        (F.lsagAnonGame setup ringSize chalBits adv true n)

-- Negative-witness sanity check: a zero-query adversary choosing the 1-member honest ring with
-- `idx0 = idx1 = 0` and returning `true` passes `lsagAnonChallengeValid` and reaches `true`
-- with probability `1` (showing `lsagAnonGame` is not vacuously `PMF.pure false`).
private example (setup : ℕ → PMF F.Desc) (chalBits : ℕ → ℕ) (bit : Bool) (n : ℕ) :
    F.lsagAnonGame setup (fun _ => 1) chalBits
      ⟨fun (_, pub) => pure (⟨pub.ringKeys, [], 0, 0⟩, []), fun _ => pure true⟩ bit n =
      PMF.pure true := by
  simp [lsagAnonGame, lsagTagBaseGen, lsagKeysGen, OracleComp.replicate,
    F.eval_schnorrSigKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.bind_map, Function.comp_def, ProbOracleComp.runWith_pure, lsagAnonChallengeValid,
    lsagSignPrecheck, F.smul_encode, F.isElem_encode, PMF.bind_const]

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
