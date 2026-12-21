/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.MerkleDamgard
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# The Hash-and-Sign Paradigm from Collision-Resistant Hashing

This module formalizes the single-public-key **hash-and-sign** paradigm ([KatzLindell2020],
Section 13.3, Construction 13.3 and Theorem 13.4, pp. 467–468; locator not verified), which
upgrades a fixed-length `SignatureScheme` signing `n`-bit digests at security parameter `n` to an
unrestricted `WordSignatureScheme` signing arbitrary bit strings `msg : List Bool` using a
collision-resistant hash family `H`.

At security parameter `n`:
* `HashAndSign.keyGen S n` runs `(pk₀, sk₀) ← S.keyGen n`, samples a single hash key
  `s ← {0, 1}^n`, and outputs the public key `encProd encBits encBits (pk₀, s)` together with
  the secret key `encProd encBits encBits (sk₀, s)`.
* `HashAndSign.sign S H sk msg` decodes `(sk₀, s)` from `sk` and outputs `σ ← S.sign sk₀ (H s msg)`.
* `HashAndSign.verify S H pk msg sig` decodes `(pk₀, s)` from `pk` and checks
  `S.verify pk₀ (H s msg) sig`.

Unlike the target collision-resistant construction `TCRSignature.wordScheme`
([BonehShoup2023], Section 13.2.1), which must sample a fresh hash key per signature and attach it
to every signature because a universal one-way hash family cannot expose its key before the target
message is chosen, full collision resistance allows a single hash key `s` to be fixed once in the
public key so that signatures carry no hash-key overhead (`sign` returns a raw `S`-signature).
Following `CollisionResistant` and `HashFamily`, hash keys and digests both have length `n` with
uniform key sampling, specializing Construction 13.3 to digest length `ℓ(n) = n` and uniform `Gen`.

For the security reduction ([KatzLindell2020], Theorem 13.4, p. 468; locator not verified), any
execution of an `EUFCMA` forger producing a fresh valid forgery `(m*, σ*)` against
`HashAndSign.scheme` splits pointwise into two cases:
1. If some queried message `m ∈ queried` satisfies `H s m = H s m*`, then `m ≠ m*` (since
   `m* ∉ queried`), so `HashAndSign.collisionFinder` extracts a hash collision `(m*, m)` under the
   challenge key `s`.
2. Otherwise `H s m* ∉ queried.map (H s)` and `(H s m*).length = n`, so `HashAndSign.baseForger`
   forwards `(H s m*, σ*)` as a fresh valid `n`-bit forgery in `S.eufCmaGame`.

This yields the tight pointwise bound `succProbability_eufCmaGame_le` with loss factor `1` on both
terms, and hence `SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`,
`SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily`, and
`SignatureScheme.EUFCMA.wordEUFCMA_merkleDamgard`; `isQueryBounded_baseForger` also records exact
factor-`1` signing-query preservation for `baseForger`.

In the negative direction, `HashAndSign.not_eufCMA_scheme_of_collision` shows that key-independent
collisions break the scheme: if two distinct messages `m₀ ≠ m₁` collide under every hash key `s`,
`WordSignatureScheme.fixedPairForger` queries `m₀` and outputs its signature on `m₁`, winning
`eufCmaGame` with probability `1` at every security parameter `n` regardless of the underlying
`SignatureScheme` `S`.

## Main definitions

* `Cslib.Crypto.HashAndSign.keyGen`, `Cslib.Crypto.HashAndSign.sign`,
  `Cslib.Crypto.HashAndSign.verify`, `Cslib.Crypto.HashAndSign.scheme`: Construction 13.3 of
  [KatzLindell2020] (locator not verified) packaged as a `WordSignatureScheme`.
* `Cslib.Crypto.HashAndSign.collisionFinder`: collision-finding reduction from an `EUFCMA` forger.
* `Cslib.Crypto.HashAndSign.baseForger`: underlying fixed-length signature reduction from an
  `EUFCMA` forger.

## Main results

* `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_le`: forging against `HashAndSign.scheme`
  succeeds at most as often as forging against `S` plus finding a collision in `H`.
* `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`: Theorem 13.4 of [KatzLindell2020]
  (locator not verified).
* `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily`: specialization to a bundled
  `HashFamily`.
* `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_merkleDamgard`: specialization to a
  `CompressionFamily` via the one-bit-per-block Merkle–Damgård instance `merkleDamgard`.
* `Cslib.Crypto.HashAndSign.not_eufCMA_scheme_of_collision`: key-independent collisions break the
  scheme.
* `Cslib.Crypto.HashAndSign.isQueryBounded_baseForger`: exact factor-`1` signing-query
  preservation for `baseForger`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Construction 13.3 and Theorem 13.4, pp. 467–468; locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace HashAndSign

variable (S : SignatureScheme) (H : List Bool → List Bool → List Bool)

/-! ### Construction 13.3 (locator not verified): Single-Key Hash-and-Sign Scheme -/

/-- Total polynomial-time decoder for a paired key `encProd encBits encBits (key₀, s)`. -/
def keyDecoder : Decoder (encProd encBits encBits) :=
  Decoder.bits.pair Decoder.bits

/-- Key generation for Construction 13.3 ([KatzLindell2020], p. 468; locator not verified): sample
`(pk₀, sk₀) ← S.keyGen n` and a single `n`-bit hash key `s ← {0, 1}^n`, returning `⟨pk₀, s⟩` and
`⟨sk₀, s⟩`. -/
noncomputable def keyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let keys ← S.keyGen n
  let s ← BitString.sampleList n
  return (encProd encBits encBits (keys.1, s), encProd encBits encBits (keys.2, s))

/-- Signing for Construction 13.3 ([KatzLindell2020], p. 468; locator not verified): decode
`(sk₀, s)` from `sk` and sign the digest `H s msg` under `sk₀`. -/
def sign (sk msg : List Bool) : ProbComp (List Bool) :=
  let (sk₀, s) := keyDecoder.decode sk
  S.sign sk₀ (H s msg)

/-- Verification for Construction 13.3 ([KatzLindell2020], p. 468; locator not verified): decode
`(pk₀, s)` from `pk` and verify `sig` on the digest `H s msg` under `pk₀`. -/
def verify (pk msg sig : List Bool) : Bool :=
  let (pk₀, s) := keyDecoder.decode pk
  S.verify pk₀ (H s msg) sig

theorem sign_encProd (sk₀ s msg : List Bool) :
    sign S H (encProd encBits encBits (sk₀, s)) msg = S.sign sk₀ (H s msg) := by
  simp only [sign, keyDecoder.decode_enc]

theorem verify_encProd (pk₀ s msg sig : List Bool) :
    verify S H (encProd encBits encBits (pk₀, s)) msg sig = S.verify pk₀ (H s msg) sig := by
  simp only [verify, keyDecoder.decode_enc]

/-- Support characterization for `HashAndSign.keyGen`: every generated key pair packs a valid
base key pair `keys₀ ∈ (ProbComp.eval (S.keyGen n)).support` with an `n`-bit hash key `s`. -/
theorem mem_support_keyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen S n)).support) :
    ∃ keys₀ ∈ (ProbComp.eval (S.keyGen n)).support,
      ∃ s : List Bool, s.length = n ∧
        keys = (encProd encBits encBits (keys₀.1, s), encProd encBits encBits (keys₀.2, s)) := by
  supp_cases hkeys [keyGen, BitString.eval_sampleList] with ⟨keys₀, hkeys₀, s, hs, rfl⟩
  exact ⟨keys₀, hkeys₀, s, BitString.length_of_mem_support_uniformList hs, rfl⟩

/-- Correctness of Construction 13.3 ([KatzLindell2020]; locator not verified): for any
length-preserving hash family (`|H s msg| = |s|`), every signature produced by `HashAndSign.sign`
under a honestly generated key pair verifies for any arbitrary-length message `msg : List Bool`. -/
theorem verify_sign (hlen : ∀ s msg, (H s msg).length = s.length) (n : ℕ)
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (keyGen S n)).support)
    (msg sig : List Bool) (hsig : sig ∈ (ProbComp.eval (sign S H sk msg)).support) :
    verify S H pk msg sig = true := by
  rcases mem_support_keyGen S hkeys with ⟨⟨pk₀, sk₀⟩, hkeys₀, s, hs, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  simpa only [verify_encProd] using S.verify_sign n (pk₀, sk₀) hkeys₀ (H s msg) (by rw [hlen, hs])
    sig (sign_encProd S H sk₀ s msg ▸ hsig)

@[program_certificate]
theorem isPPTOn_keyGen : IsPPTOn encUnary (encProd encBits encBits) (keyGen S) := by
  realize_ppt [keyGen]

@[program_certificate]
theorem isPPTOn_sign
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encBits encBits) encBits (fun ⟨sk, msg⟩ => sign S H sk msg) := by
  realize_ppt [sign]

@[fun_prop]
theorem computableInPolyTime_verify
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨pk, msg, sig⟩ => verify S H pk msg sig)
      (encProd encBits (encProd encBits encBits)) encBool := by
  realize_ppt [verify]

/-- **Construction 13.3** ([KatzLindell2020], Section 13.3, p. 468; locator not verified): the
single-public-key hash-and-sign `WordSignatureScheme` built from a fixed-length `SignatureScheme`
`S` and a length-preserving hash family `H`. -/
noncomputable def scheme
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) : WordSignatureScheme where
  keyGen := keyGen S
  sign := sign S H
  verify := verify S H
  verify_sign := verify_sign S H hlen
  keyGen_ppt := isPPTOn_keyGen S
  sign_ppt := isPPTOn_sign S H hH
  verify_polyTime := computableInPolyTime_verify S H hH

/-! ### Theorem 13.4 (locator not verified): Reductions to Collision Finding and Forgery -/

/-- Extract a colliding message pair `(m*, m)` from the output `((m*, σ*), queried)` of a
signing-oracle execution by selecting the first queried message `m ∈ queried` with
`H s m = H s m*`. -/
def collisionOf (s : List Bool) : (List Bool × List Bool) × List (List Bool) →
    List Bool × List Bool
  | ((mStar, _), queried) => (mStar, (queried.find? fun m => H s m == H s mStar).getD [])

@[fun_prop]
theorem computableInPolyTime_collisionOf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × ((List Bool × List Bool) × List (List Bool)) =>
        collisionOf H p.1 p.2)
      (encProd encBits (encProd (encProd encBits encBits) (encList encBits)))
      (encProd encBits encBits) := by
  realize_ppt [collisionOf]

/-- Whenever `m* ∉ queried` and `queried.find? (fun m => H s m == H s m*)` succeeds, `collisionOf`
produces a genuine collision for `H` under key `s`. -/
theorem isCollision_collisionOf_of_isSome {n : ℕ} {s mStar sig : List Bool}
    {queried : List (List Bool)} (hfresh : !queried.contains mStar = true)
    (hfind : (queried.find? fun m => H s m == H s mStar).isSome = true) :
    isCollision H (fun _ _ => true) n s (collisionOf H s ((mStar, sig), queried)).1
      (collisionOf H s ((mStar, sig), queried)).2 = true := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
  simp only [collisionOf, hm, Option.getD_some, isCollision_eq_true_iff, true_and]
  refine ⟨fun h => ?_, (beq_iff_eq.mp (List.find?_some (p := fun m => H s m == H s mStar) hm)).symm⟩
  have := List.mem_of_find?_eq_some hm
  simp_all

/-- **Collision-finding reduction** ([KatzLindell2020], Theorem 13.4, Case 1; locator not
verified): given challenge parameter `n` and hash key `s`, generate `(pk₀, sk₀) ← S.keyGen n`,
simulate the `HashAndSign` signing oracle directly using `sk₀` and `s`, and extract a colliding
message pair via `collisionOf`. -/
noncomputable def collisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    (adversary : Forger) : CollisionFinder := fun n s => do
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((scheme S H hH hlen).signingOracle (encProd encBits encBits (keys.2, s))))
    (adversary n (encProd encBits encBits (keys.1, s)))).run []
  return collisionOf H s out

@[program_certificate]
theorem isPPT_collisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (collisionFinder S H hH hlen adversary) := by
  have hrun := (scheme S H hH hlen).isPPTOn_run_signingOracle hadversary
  dsimp only [ProbOracleComp.runState] at hrun
  realize_ppt [collisionFinder]

/-- Stateless oracle handler that answers a `WordSignatureScheme` signing query `((), msg)` by
querying the external fixed-length signing oracle on `((), H s msg)` and truncating the response to
`bound` bits. -/
def hashSigningHandler (s : List Bool) (bound : ℕ)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let sig ← List.take bound <$> ProbOracleComp.query ((), H s request.2)
  return (sig, ())

/-- **Underlying signature reduction** ([KatzLindell2020], Theorem 13.4, Case 2; locator not
verified): given `n` and base public key `pk₀`, sample a uniform `n`-bit hash key `s`, run
`adversary n ⟨pk₀, s⟩` by forwarding hashed signing queries `H s msg` through `hashSigningHandler`,
and output the hashed forgery `(H s m*, σ*)`. -/
noncomputable def baseForger (bound : ℕ → ℕ) (adversary : Forger) : Forger := fun n pk₀ => do
  let s ← ProbOracleComp.sample (BitString.sampleList n)
  let ((mStar, sig), _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (hashSigningHandler H s (bound n)))
    (adversary n (encProd encBits encBits (pk₀, s)))).run ()
  return (H s mStar, sig)

theorem isOraclePPT_baseForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ} (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (baseForger H bound adversary) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd (encProd encUnary encBits) encBits)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
    (prepare := fun c : (ℕ × List Bool) × List Bool =>
      (c.1.1, encProd encBits encBits (c.1.2, c.2)))
    (handler := fun (c : (ℕ × List Bool) × List Bool) request state =>
      hashSigningHandler H c.2 (bound c.1.1) request state)
    (initial := fun _ => ())
    (by realize_ppt) (by realize_ppt [hashSigningHandler]) (.const ())
  realize_ppt [baseForger]

/-- **Exact factor-`1` query preservation of `baseForger`**: if `adversary n ⟨pk₀, s⟩` issues at
most `q` signing queries for every `n`-bit hash key `s`, then `baseForger H bound adversary n pk₀`
issues at most `q` signing queries to the base signature scheme. -/
theorem isQueryBounded_baseForger
    (bound : ℕ → ℕ) (adversary : Forger) {n q : ℕ} {pk₀ : List Bool}
    (hQ : ∀ s : List Bool, s.length = n →
      (adversary n (encProd encBits encBits (pk₀, s))).IsQueryBounded q) :
    (baseForger H bound adversary n pk₀).IsQueryBounded q := by
  simpa only [Nat.zero_add, Nat.add_zero, baseForger] using
    OracleComp.IsCostBounded.bind_on_support
      (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList n)) fun s hsMem =>
      (ProbOracleComp.IsCostBounded.run_interpret (handler := hashSigningHandler H s (bound n))
        (fun req _ =>
          ((OracleComp.isCostBounded_map_iff ..).mpr
            (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), H s req.2))).bind fun sig => OracleComp.IsCostBounded.pure (sig, ()) 0)
        (hQ s (BitString.length_of_mem_support_uniformList
          (by simpa [ProbOracleComp.support_sample, BitString.eval_sampleList]
            using hsMem))) ()).bind
        fun out => OracleComp.IsCostBounded.pure (H s out.1.1, out.1.2) 0

/-- When `bound` upper-bounds the bit-length of every signature in the support of
`S.sign sk₀ (H s msg)` and `|H s msg| = n`, interpreting `hashSigningHandler` against
`S.signingOracle n sk₀` matches running `(scheme S H hH hlen).signingOracle ⟨sk₀, s⟩` while mapping
the recorded query log `queried` to `queried.map (H s)`. -/
theorem eval_run_hashSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {n : ℕ} {sk₀ s : List Bool} (hs : s.length = n) {bound : ℕ}
    (hbound : ∀ msg : List Bool, msg.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign sk₀ msg)).support, sig.length ≤ bound)
    {α : Type} (program : FunctionOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (fun q state => ProbComp.eval (S.signingOracle n sk₀ q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (hashSigningHandler H s bound))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          ((scheme S H hH hlen).signingOracle (encProd encBits encBits (sk₀, s))))
        program).run [])).map (fun r => ((r.1, ()), r.2.map (H s))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  refine (congrArg (PMF.map fun x : α × Unit × List (List Bool) => ((x.1, x.2.1), x.2.2))
    (ProbOracleComp.run_interpret_map_state _ _ (fun q => ((), q.map (H s)))
      ?_ program [])).symm.trans (PMF.map_comp ..)
  rintro ⟨⟨⟩, msg⟩ queried
  have hmsg : (H s msg).length = n := by rw [hlen, hs]
  rw [show (hashSigningHandler H s bound ((), msg)).run () =
    (List.take bound <$> ProbOracleComp.query ((), H s msg) >>= fun sig => pure (sig, ())) from rfl]
  simp only [interp_norm]
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracle,
    SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, hmsg, beq_self_eq_true,
    ↓reduceIte, scheme, sign_encProd, List.map_cons, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun sig hsig => by
    rw [List.take_of_length_le (hbound (H s msg) hmsg sig hsig)]

/-- **Pointwise reduction inequality for Theorem 13.4** ([KatzLindell2020], p. 468; locator not
verified): whenever `bound n` upper-bounds the bit-length of valid `S`-signatures at parameter `n`,
the `EUFCMA` forging probability of `adversary` against `HashAndSign.scheme S H hH hlen` is at most
the sum of the `EUFCMA` forging probability of `baseForger H bound adversary` against `S` and the
collision-finding probability of `collisionFinder S H hH hlen adversary` against `H`. -/
theorem succProbability_eufCmaGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n) :
    Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame (baseForger H bound adversary) n)) +
        Game.succProbability
          (ProbComp.eval (collisionGame H (fun _ _ => true)
            (collisionFinder S H hH hlen adversary) n)) := by
  simp only [WordSignatureScheme.eufCmaGame, SignatureScheme.eufCmaGame, collisionGame,
    collisionFinder, baseForger, scheme, keyGen, verify_encProd,
    ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
    BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm (BitString.uniformList n)]
  refine Game.succProbability_bind_le_add_on_support _ fun keys hkeys =>
    Game.succProbability_bind_le_add_on_support _ fun s hs => ?_
  have hlen_s : s.length = n := BitString.length_of_mem_support_uniformList hs
  rw [eval_run_hashSigningHandler S H hH hlen hlen_s (hbound keys hkeys),
    ProbOracleComp.eval_run_interpret, PMF.bind_map]
  refine Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, queried⟩ _ => ?_
  cases hwin : (!queried.contains mStar && S.verify keys.1 (H s mStar) sig)
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    cases hfind : (queried.find? fun m => H s m == H s mStar).isSome
    · have hnotmem : (queried.map (H s)).contains (H s mStar) = false := by
        grind [List.find?_isSome]
      simp only [Function.comp_def, hlen, hlen_s, beq_self_eq_true, hnotmem, hver, Bool.not_false,
        Bool.and_self]
      exact le_add_right le_rfl
    · rw [isCollision_collisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-! ### Key-Independent Collisions Break the Scheme -/

/-- At parameter `n`, if `m₀ ≠ m₁` collide under every `n`-bit hash key `s`
(`∀ s, s.length = n → H s m₀ = H s m₁`) and `bound n` upper-bounds the length of valid
`S`-signatures on `n`-bit digests, `WordSignatureScheme.fixedPairForger bound m₀ m₁` wins
`(scheme S H hH hlen).eufCmaGame` at `n` with probability `1`. -/
theorem succProbability_eufCmaGame_fixedCollisionForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {n : ℕ} {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀)
    (hcoll : ∀ s : List Bool, s.length = n → H s m₀ = H s m₁) :
    Game.succProbability
      (ProbComp.eval
        ((scheme S H hH hlen).eufCmaGame (WordSignatureScheme.fixedPairForger bound m₀ m₁) n)) =
        1 := by
  suffices h : ProbComp.eval
      ((scheme S H hH hlen).eufCmaGame (WordSignatureScheme.fixedPairForger bound m₀ m₁) n) =
      PMF.pure true by
    simp [h, Game.succProbability]
  simp only [WordSignatureScheme.eufCmaGame, WordSignatureScheme.fixedPairForger, interp_norm]
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, ↓reduceIte, scheme, keyGen, sign_encProd, verify_encProd,
    BitString.eval_sampleList, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
    (PMF.bind_congr_on_support _ _ _ fun s hs =>
      (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hlen_s := BitString.length_of_mem_support_uniformList hs
  rw [List.take_of_length_le (hbound keys hkeys (H s m₀) (by rw [hlen, hlen_s]) sig hsig)]
  simp [hcoll s hlen_s ▸ S.verify_sign n keys hkeys (H s m₀) (by rw [hlen, hlen_s]) sig hsig, hne]

/-- **Key-independent collisions break Construction 13.3** ([KatzLindell2020]; locator not
verified): if two distinct messages `m₀ ≠ m₁` collide under every hash key `s`, then
`(scheme S H hH hlen)` is not `EUFCMA` secure for any underlying `SignatureScheme` `S`. -/
theorem not_eufCMA_scheme_of_collision
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀) (hcoll : ∀ s, H s m₀ = H s m₁) :
    ¬ (scheme S H hH hlen).EUFCMA := by
  intro heuf
  obtain ⟨bound, hboundPoly, hbound_le⟩ := S.exists_sign_length_bound_of_length_eq
  exact not_negligible_const one_ne_zero
    ((heuf.negligible _
        (WordSignatureScheme.isOraclePPT_fixedPairForger hboundPoly m₀ m₁)).congr fun n =>
      succProbability_eufCmaGame_fixedCollisionForger S H hH hlen (hbound_le n) hne fun s _ =>
        hcoll s)

end HashAndSign

open HashAndSign

/-! ### Main EUF-CMA Theorems ([KatzLindell2020], Theorem 13.4; locator not verified) -/

/-- **Theorem 13.4** ([KatzLindell2020], Section 13.3, p. 468; locator not verified): if `S` is an
`EUFCMA`-secure fixed-length `SignatureScheme` and `H` is a polynomial-time length-preserving
collision-resistant hash family, then the single-public-key hash-and-sign scheme
`HashAndSign.scheme S H hH hlen` is an `EUFCMA`-secure `WordSignatureScheme` on arbitrary-length
bit strings. -/
theorem SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign
    {S : SignatureScheme} (hS : S.EUFCMA) {H : List Bool → List Bool → List Bool}
    (hcr : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) :
    (scheme S H hH hlen).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound_le⟩ := S.exists_sign_length_bound_of_length_eq
  refine WordSignatureScheme.EUFCMA.of_negligible fun adversary hadversary => ?_
  have := hS.negligible _ (isOraclePPT_baseForger H hH hboundPoly hadversary)
  have := hcr.negligible _ (isPPT_collisionFinder S H hH hlen hadversary)
  negligible using fun n => succProbability_eufCmaGame_le S H hH hlen adversary n (hbound_le n)

/-- **Theorem 13.4** specialized to a bundled `HashFamily` ([KatzLindell2020], Section 13.3,
p. 468; locator not verified). -/
theorem SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily
    {S : SignatureScheme} (hS : S.EUFCMA) {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) :
    (scheme S H hH.polyTime hH.length_eq).EUFCMA :=
  hS.wordEUFCMA_hashAndSign hH.collisionResistant hH.polyTime hH.length_eq

/-- **Merkle–Damgård + Hash-and-Sign** ([KatzLindell2020], Sections 6.2 and 13.3; locator not
verified): an `EUFCMA`-secure fixed-length `SignatureScheme` together with a collision-resistant
`2 n → n` `CompressionFamily` yields an `EUFCMA`-secure `WordSignatureScheme` on arbitrary-length
messages via `merkleDamgard` and `HashAndSign.scheme`. `merkleDamgard` puts one message bit in each
block; it is not textbook length-strengthened Merkle–Damgård. -/
theorem SignatureScheme.EUFCMA.wordEUFCMA_merkleDamgard
    {S : SignatureScheme} (hS : S.EUFCMA) {h : List Bool → List Bool → List Bool}
    (hh : CompressionFamily h) :
    (scheme S (merkleDamgard h)
      hh.hashFamily_merkleDamgard.polyTime
      hh.hashFamily_merkleDamgard.length_eq).EUFCMA :=
  hS.wordEUFCMA_of_hashFamily hh.hashFamily_merkleDamgard

end Cslib.Crypto
