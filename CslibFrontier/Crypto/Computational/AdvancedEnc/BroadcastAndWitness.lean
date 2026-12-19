/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc
public import CslibFrontier.Crypto.Computational.TwoStage
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Broadcast Encryption and Witness Encryption

This module formalizes:
1. **Canonical Broadcast Encryption** (`BroadcastEnc`), its zero-error recipient correctness
   (`BroadcastEnc.Correct`), its collusion-resistant multi-user adaptive `IND-CPA` security game
   (`BroadcastEnc.indCpaExperiment`, asymptotic `BroadcastINDCPA`), a bridge to the algebraic
   Boneh–Gentry–Waters core (`Cslib.Crypto.BGWBroadcastEnc`) using a syntactically punctured
   public-key table, and checked negative attack and non-vacuity witnesses.
2. **Canonical Witness Encryption** (`WitnessEnc`), its NP-relation language (`LanguageOf`) and
   correctness (`WitnessEnc.Correct`), its soundness security game on NO instances
   (`weSoundnessExperiment`, asymptotic `WitnessEnc.Sound`), an extractable witness encryption
   predicate (`WitnessEnc.Extractable`, novel to this library) with the implication
   `WitnessEnc.Extractable.sound`, checked negative attack witnesses (both a broken plaintext scheme
   on a NO instance and a universal witness-holder attack showing the `x ∉ LanguageOf R` guard is
   essential), and a non-vacuity witness exhibiting a simultaneously correct, sound, and extractable
   ideal witness encryption scheme.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BroadcastEnc`, `Cslib.Crypto.AdvancedEnc.BroadcastEnc.Correct`:
  canonical broadcast encryption scheme record and recipient decryption correctness.
* `Cslib.Crypto.AdvancedEnc.BroadcastEnc.admissible`,
  `Cslib.Crypto.AdvancedEnc.BroadcastEnc.indCpaExperiment`,
  `Cslib.Crypto.AdvancedEnc.BroadcastINDCPA`: collusion-resistant adaptive broadcast IND-CPA where
  the corrupted coalition must be disjoint from the target recipient set.
* `Cslib.Crypto.AdvancedEnc.BGWBroadcastPk`, `Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc`: punctured
  public-key broadcast encryption scheme wrapping `Cslib.Crypto.BGWBroadcastEnc`.
* `Cslib.Crypto.AdvancedEnc.LanguageOf`, `Cslib.Crypto.AdvancedEnc.WitnessEnc`,
  `Cslib.Crypto.AdvancedEnc.WitnessEnc.Correct`: canonical witness encryption for a relation `R`.
* `Cslib.Crypto.AdvancedEnc.weSoundnessExperiment`, `Cslib.Crypto.AdvancedEnc.WitnessEnc.Sound`,
  `Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable`: soundness and extractability definitions for
  witness encryption.

## Main results

* `Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct`,
  `Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_decrypt_notMem`,
  `Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_body_uniform`: bridge from `BroadcastEnc` to
  `Cslib.Crypto.BGWBroadcastEnc` completeness, excluded-user collapse, and session-key uniformity.
* `Cslib.Crypto.AdvancedEnc.cleartextBroadcastEnc_advantage_eq_one`,
  `Cslib.Crypto.AdvancedEnc.constBroadcastEnc_advantage_eq_zero`: broadcast negative attack and
  non-vacuity witnesses.
* `Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable.sound`: extractable witness encryption implies
  sound witness encryption.
* `Cslib.Crypto.AdvancedEnc.cleartextWE_soundness_advantage_eq_one`,
  `Cslib.Crypto.AdvancedEnc.witnessHolder_advantage_eq_one`,
  `Cslib.Crypto.AdvancedEnc.evenWitness_yes_no_witness`,
  `Cslib.Crypto.AdvancedEnc.classicalIdealWE_correct`,
  `Cslib.Crypto.AdvancedEnc.classicalIdealWE_sound`: witness encryption negative attacks (including
  necessity of the NO-instance guard) and non-vacuity witnesses.

## References

* [S. Garg, C. Gentry, A. Sahai, B. Waters, *Witness Encryption and Its
  Applications*][GargGentrySahaiWaters2013] (STOC 2013; bibliographic background for witness
  encryption; exact section/page locators not verified in this formalization).
-/

public section

namespace Cslib.Crypto.AdvancedEnc

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Canonical Broadcast Encryption -/

/-- A Broadcast Encryption scheme over user universe `User`: `setup` produces `(pk, msk)`,
`keyGen` derives a per-user secret key `sk_u`, `encrypt pk S m` encrypts `m` to recipient set
`S : Finset User`, and `decrypt pk S u sk c` recovers `some m` when `u ∈ S`. -/
structure BroadcastEnc (PK MSK User SK M C : Type) where
  /-- Setup algorithm sampling public parameters `pk` and master secret key `msk`. -/
  setup : ProbComp (PK × MSK)
  /-- Key generation algorithm deriving a secret key for user `u`. -/
  keyGen : MSK → User → ProbComp SK
  /-- Broadcast encryption targeting recipient subset `S : Finset User`. -/
  encrypt : PK → Finset User → M → ProbComp C
  /-- Deterministic recipient decryption algorithm, returning `none` on rejection. -/
  decrypt : PK → Finset User → User → SK → C → Option M

namespace BroadcastEnc

variable {PK MSK User SK M C σ : Type}

/-- Zero-error recipient correctness of a broadcast encryption scheme: for every honest key pair
`(pk, msk)`, recipient set `S`, authorized recipient `u ∈ S`, message `m`, honest user key `sk`,
and honest broadcast ciphertext `c`, decryption returns `some m`. -/
@[expose] def Correct (E : BroadcastEnc PK MSK User SK M C) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.setup).support, ∀ (S : Finset User) (u : User) (m : M),
    u ∈ S →
    ∀ sk ∈ (ProbComp.eval (E.keyGen keys.2 u)).support,
      ∀ c ∈ (ProbComp.eval (E.encrypt keys.1 S m)).support,
        E.decrypt keys.1 S u sk c = some m

/-- Challenge output of a broadcast encryption adversary: target recipient set `target` and
challenge message pair `pair`. -/
structure Challenge (User M : Type) where
  /-- Target recipient set `S*` for the challenge broadcast ciphertext. -/
  target : Finset User
  /-- Challenge message pair `(msg₀, msg₁)`. -/
  pair : MessagePair M

/-- Adaptive collusion-resistant broadcast encryption adversary querying the user key-generation
oracle before and after receiving the challenge broadcast ciphertext. -/
structure Adversary (PK User SK M C σ : Type) where
  /-- Stage 1: given `pk`, adaptively corrupt users and output a challenge `(S*, m₀, m₁)` and
  saved state. -/
  choose : PK → ProbOracleComp (fun _ : User => SK) (Challenge User M × σ)
  /-- Stage 2: given saved state and challenge ciphertext, corrupt further users and output a
  guess bit. -/
  guess : σ → C → ProbOracleComp (fun _ : User => SK) Bool

/-- Collusion-resistant broadcast admissibility: every corrupted user `u ∈ corrupted` lies outside
the target recipient set `target` (`corrupted ∩ target = ∅`). -/
@[expose] def admissible [DecidableEq User] (corrupted : List User) (target : Finset User) : Bool :=
  corrupted.all fun u => decide (u ∉ target)

/-- An empty coalition is always admissible. -/
@[simp, scoped grind =]
theorem admissible_nil [DecidableEq User] (target : Finset User) :
    admissible ([] : List User) target = true := rfl

/-- Prepending a corrupted user preserves admissibility iff that user is outside `target`. -/
@[simp, scoped grind =]
theorem admissible_cons [DecidableEq User] (u : User) (cs : List User) (target : Finset User) :
    admissible (u :: cs) target = (decide (u ∉ target) && admissible cs target) := rfl

/-- Concatenating two coalitions is admissible iff both coalitions are admissible. -/
@[simp, scoped grind =]
theorem admissible_append [DecidableEq User] (c₁ c₂ : List User) (target : Finset User) :
    admissible (c₁ ++ c₂) target = (admissible c₁ target && admissible c₂ target) := by
  simp [admissible]

/-- Characterization of `BroadcastEnc.admissible`: every corrupted user is outside `target`. -/
@[scoped grind =]
theorem admissible_eq_true_iff [DecidableEq User] (corrupted : List User) (target : Finset User) :
    admissible corrupted target = true ↔ ∀ u ∈ corrupted, u ∉ target := by
  simp [admissible]

/-- Experiment `b` of collusion-resistant adaptive IND-CPA security for broadcast encryption:
flanks challenge broadcast encryption of `ch.pair.select b` to `ch.target` with logged user-key
corruption stages, gating the output on disjointness of the corrupted coalition from `ch.target`. -/
@[expose] def indCpaExperiment [DecidableEq User] (E : BroadcastEnc PK MSK User SK M C)
    (A : Adversary PK User SK M C σ) (b : Bool) : Experiment := do
  let (pk, msk) ← E.setup
  let ((ch, state), log₁) ← (A.choose pk).runLog (E.keyGen msk)
  let ct ← E.encrypt pk ch.target (ch.pair.select b)
  let (guess, log₂) ← (A.guess state ct).runLog (E.keyGen msk)
  return guess && admissible ((log₁ ++ log₂).map Prod.fst) ch.target

end BroadcastEnc

/-! ### Asymptotic word-level Broadcast Encryption IND-CPA -/

/-- Security-parameter family of word-level broadcast encryption schemes: public keys, master
secret keys, user identifiers, recipient-set encodings, user keys, and ciphertexts are bit words,
with membership predicate `inTarget n targetWord userWord`. -/
structure WordBroadcastEnc (Msg : Type) where
  /-- Setup algorithm on security parameter `n`. -/
  setup : ℕ → ProbComp (List Bool × List Bool)
  /-- Key generation deriving a secret key word for user word `u`. -/
  keyGen : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Encryption targeting encoded recipient set `targetWord`. -/
  encrypt : ℕ → List Bool → List Bool → Msg → ProbComp (List Bool)
  /-- Deterministic recipient decryption algorithm. -/
  decrypt : ℕ → List Bool → List Bool → List Bool → List Bool → List Bool → Option Msg

/-- Challenge record output by a word-level broadcast encryption adversary. -/
structure WordBroadcastChallenge (Msg : Type) where
  /-- Encoded target recipient set `S*`. -/
  target : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `WordBroadcastChallenge Msg`. -/
enc_structure encWordBroadcastChallenge (Msg : Type) (encMsg : Msg ↪ List Bool) :
    WordBroadcastChallenge Msg where
  target : encBits,
  pair : (encMessagePair encMsg)

/-- Uniform strict oracle-PPT adaptive adversary for word-level broadcast encryption. -/
structure WordBroadcastAdversaryOf (Msg : Type) where
  /-- Saved state type passed from `choose` to `guess`. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, pk)`, corrupt users and output a target set, message pair, and state. -/
  choose : ℕ → List Bool → FunctionOracleComp Unit (WordBroadcastChallenge Msg × State)
  /-- Stage 2: given `(n, state, ct)`, corrupt further users and output a guess bit. -/
  guess : ℕ → State → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility of a `WordBroadcastAdversaryOf`. -/
structure WordBroadcastAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : WordBroadcastAdversaryOf Msg) : Prop where
  /-- Stage 1 is uniform strict oracle PPT on `(n, pk)`. -/
  choose : IsOraclePPT (Operation := Unit)
    (encProd (encWordBroadcastChallenge Msg encMsg) A.encState) A.choose
  /-- Stage 2 is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State A.encState) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Experiment `bit` of asymptotic collusion-resistant broadcast encryption IND-CPA security. -/
@[expose] noncomputable def wordBroadcastIndCpaExperiment {Msg : Type}
    (inTarget : ℕ → List Bool → List Bool → Bool) (valid : ℕ → List Bool → Msg → Msg → Bool)
    (E : WordBroadcastEnc Msg) (A : WordBroadcastAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Experiment := do
  let (pk, msk) ← E.setup n
  let ((ch, st), log₁) ←
    ((A.choose n pk).runState (loggingWordOracle (E.keyGen n msk))).run []
  if valid n pk ch.pair.msg₀ ch.pair.msg₁ then
    let ct ← E.encrypt n pk ch.target (ch.pair.select bit)
    let (guess, log₂) ←
      ((A.guess n st ct).runState (loggingWordOracle (E.keyGen n msk))).run log₁
    return guess && log₂.all fun u => !inTarget n ch.target u
  else
    return false

/-- Asymptotic collusion-resistant adaptive IND-CPA security for word-level broadcast encryption
(`BroadcastINDCPA`): every uniform strict oracle-PPT adversary making only user-corruption queries
outside the challenge target set has negligible distinguishing advantage. -/
@[expose] def BroadcastINDCPA {Msg : Type}
    (inTarget : ℕ → List Bool → List Bool → Bool) (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (E : WordBroadcastEnc Msg) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (wordBroadcastIndCpaExperiment inTarget valid E A false n))
    (fun A n => ProbComp.eval (wordBroadcastIndCpaExperiment inTarget valid E A true n))
    (WordBroadcastAdversaryOf.IsPPT encMsg)

/-! ### Bridge to `Cslib.Crypto.BGWBroadcastEnc` -/

section BGWBridge

variable {q n : ℕ} {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Punctured public key of the asymmetric-pairing BGW broadcast encryption scheme: `pk₁` exposes
`α ^ k • g₁` only on the BGW05 punctured range `1 ≤ k ≤ 2 * n` with `k ≠ n + 1` (zeroing out `0`
and all `k > 2 * n` to prevent exposing `α ^ (n + q) • g₁ = α ^ (n + 1) • g₁`), `pk₂` exposes
`α ^ j • g₂` for `0 ≤ j ≤ n`, `v = γ • g₂`, and `sessionBase = α ^ (n + 1) • pair g₁ g₂`. -/
structure BGWBroadcastPk (n : ℕ) (G₁ G₂ GT : Type) where
  /-- Punctured `G₁`-power table restricted to `1 ≤ k ≤ 2 * n`, `k ≠ n + 1`. -/
  pk₁ : (k : ℕ) → k ≠ n + 1 → G₁
  /-- `G₂`-power table `j ↦ α ^ j • g₂` for `0 ≤ j ≤ n`. -/
  pk₂ : Fin (n + 1) → G₂
  /-- Master public commitment `γ • g₂`. -/
  v : G₂
  /-- Public pairing base `α ^ (n + 1) • pair g₁ g₂`. -/
  sessionBase : GT

/-- Punctured `G₁`-power table for BGW05 broadcast encryption: returns `α ^ k • g₁` on
`1 ≤ k ≤ 2 * n` (with `k ≠ n + 1`) and `0` outside that range. -/
@[expose] def bgwPuncturedPk₁ (g₁ : G₁) (α : ZMod q) (n : ℕ) (k : ℕ) (_ : k ≠ n + 1) : G₁ :=
  if 1 ≤ k ∧ k ≤ 2 * n then BGWBroadcastEnc.pkPow g₁ α k else 0

/-- Exponents strictly above `2 * n` (including `n + q` for `q > n`) are zeroed in
`bgwPuncturedPk₁`. -/
@[simp, scoped grind =]
theorem bgwPuncturedPk₁_eq_zero_of_gt (g₁ : G₁) (α : ZMod q) (n : ℕ) {k : ℕ}
    (hk : 2 * n < k) (hne : k ≠ n + 1) :
    bgwPuncturedPk₁ g₁ α n k hne = 0 := by
  simp [bgwPuncturedPk₁, Nat.not_le.mpr hk]

/-- Exponent `0` is zeroed in `bgwPuncturedPk₁`. -/
@[simp, scoped grind =]
theorem bgwPuncturedPk₁_zero (g₁ : G₁) (α : ZMod q) (n : ℕ) (hne : (0 : ℕ) ≠ n + 1) :
    bgwPuncturedPk₁ g₁ α n 0 hne = 0 := by
  simp [bgwPuncturedPk₁]

/-- Master secret key of the BGW broadcast encryption scheme: trapdoor exponents `(α, γ)`. -/
structure BGWBroadcastMsk (q : ℕ) where
  /-- Trapdoor exponent `α`. -/
  alpha : ZMod q
  /-- Trapdoor exponent `γ`. -/
  gamma : ZMod q

/-- Broadcast ciphertext of `bgwBroadcastEnc`: a `BGWBroadcastEnc.Header` paired with the
session-key-masked target-group payload `sessionKey + m`. -/
structure BGWBroadcastCt (G₂ GT : Type) where
  /-- Two-element BGW encapsulation header `(c₀, c₁)`. -/
  hdr : BGWBroadcastEnc.Header G₂
  /-- One-time-pad body `sessionKey + m` in `GT`. -/
  body : GT

/-- Punctured public-key broadcast encryption scheme wrapping `Cslib.Crypto.BGWBroadcastEnc`:
`encrypt` uses only `pk` (never `msk`), `pk₁` is clamped to `1 ≤ k ≤ 2 * n` with `k ≠ n + 1`, and
`decrypt` uses the syntactically punctured `BGWBroadcastEnc.decKeyWith`. -/
@[expose] noncomputable def bgwBroadcastEnc [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) :
    BroadcastEnc (BGWBroadcastPk n G₁ G₂ GT) (BGWBroadcastMsk q) (Fin n) G₁ GT
      (BGWBroadcastCt G₂ GT) where
  setup := do
    let α ← ProbComp.uniform (ZMod q)
    let γ ← ProbComp.uniform (ZMod q)
    let pk : BGWBroadcastPk n G₁ G₂ GT :=
      { pk₁ := bgwPuncturedPk₁ g₁ α n
        pk₂ := fun j => BGWBroadcastEnc.pkPow g₂ α j.val
        v := γ • g₂
        sessionBase := α ^ (n + 1) • pair g₁ g₂ }
    return (pk, ⟨α, γ⟩)
  keyGen msk i := pure (BGWBroadcastEnc.userKey g₁ msk.alpha msk.gamma i)
  encrypt pk S m := do
    let t ← ProbComp.uniform (ZMod q)
    let hdr : BGWBroadcastEnc.Header G₂ :=
      ⟨t • g₂, t • (pk.v + ∑ j ∈ S, pk.pk₂ ⟨n - j.val, by omega⟩)⟩
    return ⟨hdr, t • pk.sessionBase + m⟩
  decrypt pk S i sk ct :=
    some (ct.body - BGWBroadcastEnc.decKeyWith pair pk.pk₁ sk S i ct.hdr)

/-- **Bridge to `BGWBroadcastEnc.decKey_encHeader` (exact recipient correctness)**: for every
authorized recipient `i ∈ S`, decrypting an honest `bgwBroadcastEnc` ciphertext with `i`'s key
recovers `some m` with zero error. -/
theorem bgwBroadcastEnc_correct [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) :
    (bgwBroadcastEnc pair g₁ g₂ n).Correct := by
  intro keys hkeys S i m hi sk hsk ct hct
  supp_cases hkeys [bgwBroadcastEnc] with ⟨α, γ, rfl⟩
  supp_cases hsk [bgwBroadcastEnc] with rfl
  supp_cases hct [bgwBroadcastEnc] with ⟨t, rfl⟩
  dsimp only [bgwBroadcastEnc]
  have hhdr : (⟨t • g₂, t • (γ • g₂ + ∑ j ∈ S, BGWBroadcastEnc.pkPow g₂ α (n - j.val))⟩ :
      BGWBroadcastEnc.Header G₂) = BGWBroadcastEnc.encHeader g₂ α γ S t := rfl
  rw [hhdr, BGWBroadcastEnc.decKeyWith_eq_decKey_of_agree pair g₁ α _
      (fun _ _ h1 h2 => by simp [bgwPuncturedPk₁, h1, h2]),
    BGWBroadcastEnc.decKey_encHeader pair g₁ g₂ α γ hi t]
  simp only [BGWBroadcastEnc.sessionKey, smul_smul, add_sub_cancel_left]

/-- **Bridge to `BGWBroadcastEnc.decKey_encHeader_of_notMem` (excluded-user collapse)**: for any
excluded user `i ∉ S`, running `bgwBroadcastEnc.decrypt` with `i`'s key decapsulates `0` and
returns only the session-key-masked payload `some (sessionKey + m)`. -/
theorem bgwBroadcastEnc_decrypt_notMem [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ)
    (α γ t : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (m : GT) :
    let pk : BGWBroadcastPk n G₁ G₂ GT :=
      { pk₁ := bgwPuncturedPk₁ g₁ α n
        pk₂ := fun j => BGWBroadcastEnc.pkPow g₂ α j.val
        v := γ • g₂
        sessionBase := α ^ (n + 1) • pair g₁ g₂ }
    (bgwBroadcastEnc pair g₁ g₂ n).decrypt pk S i (BGWBroadcastEnc.userKey g₁ α γ i)
      ⟨BGWBroadcastEnc.encHeader g₂ α γ S t,
        BGWBroadcastEnc.sessionKey pair g₁ g₂ n α t + m⟩ =
      some (BGWBroadcastEnc.sessionKey pair g₁ g₂ n α t + m) := by
  dsimp only [bgwBroadcastEnc]
  rw [BGWBroadcastEnc.decKeyWith_eq_decKey_of_agree pair g₁ α _
      (fun _ _ h1 h2 => by simp [bgwPuncturedPk₁, h1, h2]),
    BGWBroadcastEnc.decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t, sub_zero]

/-- **Bridge to `BGWBroadcastEnc.eval_sampleSessionKey_uniform`**: for prime `q`, `α ≠ 0`, and
non-degenerate `pair g₁ g₂ ≠ 0`, the marginal distribution of the `bgwBroadcastEnc` body
`t • sessionBase + m` is exact uniform on `GT` (completely independent of `m`). -/
theorem bgwBroadcastEnc_body_uniform [Fact q.Prime] [Fintype GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ)
    (α γ : ZMod q) (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q)
    (S : Finset (Fin n)) (m : GT) :
    let pk : BGWBroadcastPk n G₁ G₂ GT :=
      { pk₁ := bgwPuncturedPk₁ g₁ α n
        pk₂ := fun j => BGWBroadcastEnc.pkPow g₂ α j.val
        v := γ • g₂
        sessionBase := α ^ (n + 1) • pair g₁ g₂ }
    (ProbComp.eval ((bgwBroadcastEnc pair g₁ g₂ n).encrypt pk S m)).map BGWBroadcastCt.body =
      PMF.uniformOfFintype GT := by
  dsimp only [bgwBroadcastEnc]
  have hmap : (ProbComp.eval (do
        let t ← ProbComp.uniform (ZMod q)
        return BGWBroadcastCt.mk
          ⟨t • g₂, t • (γ • g₂ + ∑ j ∈ S, BGWBroadcastEnc.pkPow g₂ α (n - j.val))⟩
          (t • (α ^ (n + 1) • pair g₁ g₂) + m))).map
      BGWBroadcastCt.body =
      (ProbComp.eval (BGWBroadcastEnc.sampleSessionKey pair g₁ g₂ n α)).map (· + m) := by
    simp only [BGWBroadcastEnc.sampleSessionKey, BGWBroadcastEnc.sessionKey, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, smul_smul]
  rw [hmap, BGWBroadcastEnc.eval_sampleSessionKey_uniform pair g₁ g₂ n hα hpair hcard]
  exact PMF.uniformOfFintype_map_equiv (Equiv.addRight m)

end BGWBridge

/-! ### Broadcast Encryption negative attack and non-vacuity witnesses -/

/-- Broken cleartext broadcast encryption scheme over `Fin 2` users and Boolean messages: encrypts
the plaintext in the clear alongside the recipient set. -/
@[expose] def cleartextBroadcastEnc :
    BroadcastEnc Unit Unit (Fin 2) (Fin 2) Bool (Finset (Fin 2) × Bool) where
  setup := pure ((), ())
  keyGen _ u := pure u
  encrypt _ S m := pure (S, m)
  decrypt _ _ u _ ct := if u ∈ ct.1 then some ct.2 else none

-- `cleartextBroadcastEnc` satisfies recipient correctness.
private example : cleartextBroadcastEnc.Correct := by
  intro _ _ S u m hu _ hsk c hc
  supp_cases hsk [cleartextBroadcastEnc] with rfl
  supp_cases hc [cleartextBroadcastEnc] with rfl
  simp [cleartextBroadcastEnc, hu]

/-- Admissible broadcast attacker corrupting coalition `{1}` (disjoint from target `{0}`) and
recovering the challenge bit from `cleartextBroadcastEnc`. -/
@[expose] def cleartextBroadcastAdversary :
    BroadcastEnc.Adversary Unit (Fin 2) (Fin 2) Bool (Finset (Fin 2) × Bool) Unit where
  choose _ := do
    let _ ← ProbOracleComp.query (1 : Fin 2)
    return (⟨{(0 : Fin 2)}, ⟨false, true⟩⟩, ())
  guess _ ct := pure ct.2

/-- **Negative attack witness for broadcast encryption**: `cleartextBroadcastAdversary` corrupts
only user `1 ∉ {0}` (admissible), yet achieves exact `Experiment.advantage = 1`. -/
theorem cleartextBroadcastEnc_advantage_eq_one :
    Experiment.advantage
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary false)
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary b) =
        PMF.pure b := by
    intro b
    simp only [BroadcastEnc.indCpaExperiment, cleartextBroadcastEnc, cleartextBroadcastAdversary,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [map_pure, pure_bind, ProbComp.eval_pure]
    cases b <;> rfl
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

/-- Trivial constant-ciphertext broadcast encryption scheme (non-vacuity witness achieving exact
advantage `0 < 1` against every adversary). -/
@[expose] def constBroadcastEnc {User M : Type} :
    BroadcastEnc Unit Unit User Unit M Unit where
  setup := pure ((), ())
  keyGen _ _ := pure ()
  encrypt _ _ _ := pure ()
  decrypt _ _ _ _ _ := none

/-- **Non-vacuity witness for broadcast encryption**: `constBroadcastEnc` achieves exact
`Experiment.advantage = 0` against every adversary `A`. -/
theorem constBroadcastEnc_advantage_eq_zero {User M σ : Type} [DecidableEq User]
    (A : BroadcastEnc.Adversary Unit User Unit M Unit σ) :
    Experiment.advantage (constBroadcastEnc.indCpaExperiment A false)
      (constBroadcastEnc.indCpaExperiment A true) = 0 := by
  simp [Experiment.advantage, BroadcastEnc.indCpaExperiment, constBroadcastEnc]

/-- Concrete broadcast coalition admissibility check on `Fin 3`: corrupting `[1, 2]` is admissible
for target `{0}`, whereas corrupting `[0, 2]` is inadmissible. -/
theorem broadcast_admissible_separation_witness :
    BroadcastEnc.admissible [(1 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = true ∧
      BroadcastEnc.admissible [(0 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = false := by
  decide

/-! ### Asymptotic `BroadcastINDCPA` PPT, negative attack, and non-vacuity witnesses -/

/-- Broken word-level broadcast encryption family outputting `[m]` in the clear. -/
@[expose] def cleartextWordBroadcastEnc : WordBroadcastEnc Bool where
  setup _ := pure ([], [])
  keyGen _ _ u := pure u
  encrypt _ _ _ m := pure [m]
  decrypt _ _ _ _ _ ct := match ct with | [b] => some b | _ => none

/-- Trivial constant-ciphertext word-level broadcast encryption family (positive witness). -/
@[expose] def constWordBroadcastEnc {Msg : Type} : WordBroadcastEnc Msg where
  setup _ := pure ([], [])
  keyGen _ _ _ := pure []
  encrypt _ _ _ _ := pure []
  decrypt _ _ _ _ _ _ := none

/-- Input-reading, corruption-querying word-level broadcast adversary: corrupts user `[false]`
(outside target `[true]` under equality membership), challenges on `(false, true)`, and reads
`ct`. -/
@[expose] def wordBroadcastCleartextAdversary : WordBroadcastAdversaryOf Bool where
  State := Unit
  encState := encUnit
  choose _ _ := do
    let _ ← ProbOracleComp.query ((), [false])
    return (⟨[true], ⟨false, true⟩⟩, ())
  guess _ _ ct := pure (ct == [true])

/-- Uniform strict oracle-PPT certificate for `wordBroadcastCleartextAdversary`. -/
theorem isPPT_wordBroadcastCleartextAdversary :
    wordBroadcastCleartextAdversary.IsPPT encBool where
  choose := isOraclePPTOn_constQuery_ignore [false]
    (.const ((⟨[true], ⟨false, true⟩⟩ : WordBroadcastChallenge Bool), ()))
  guess := by realize_ppt [wordBroadcastCleartextAdversary]

private theorem cleartextWordBroadcastEnc_advantage_eq_one (n : ℕ) :
    Experiment.advantage
      (wordBroadcastIndCpaExperiment (fun _ t u => t == u) (fun _ _ _ _ => true)
        cleartextWordBroadcastEnc wordBroadcastCleartextAdversary false n)
      (wordBroadcastIndCpaExperiment (fun _ t u => t == u) (fun _ _ _ _ => true)
        cleartextWordBroadcastEnc wordBroadcastCleartextAdversary true n) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval (wordBroadcastIndCpaExperiment (fun _ t u => t == u) (fun _ _ _ _ => true)
        cleartextWordBroadcastEnc wordBroadcastCleartextAdversary b n) = PMF.pure b := fun b => by
    simp only [wordBroadcastIndCpaExperiment, cleartextWordBroadcastEnc,
      wordBroadcastCleartextAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [pure_bind]
    cases b <;> rfl
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

/-- **Refutation witness for `BroadcastINDCPA`**: `cleartextWordBroadcastEnc` fails
`BroadcastINDCPA`. -/
theorem not_broadcastINDCPA_cleartext :
    ¬ BroadcastINDCPA (fun _ t u => t == u) (fun _ _ _ _ => true) encBool
        cleartextWordBroadcastEnc := fun h =>
  not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h wordBroadcastCleartextAdversary isPPT_wordBroadcastCleartextAdversary).congr
      cleartextWordBroadcastEnc_advantage_eq_one)

/-- **Positive non-vacuity witness for `BroadcastINDCPA`**: `constWordBroadcastEnc` satisfies
`BroadcastINDCPA` with exact advantage `0 < 1`. -/
theorem broadcastINDCPA_const {Msg : Type}
    (inTarget : ℕ → List Bool → List Bool → Bool) (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) :
    BroadcastINDCPA inTarget valid encMsg (constWordBroadcastEnc (Msg := Msg)) := fun A _ =>
  negligible_zero.congr fun n => by simp [wordBroadcastIndCpaExperiment, constWordBroadcastEnc]

/-! ### Canonical Witness Encryption -/

/-- The language decided by a binary witness relation `R : X → W → Prop`: the set of YES instances
`x` admitting at least one witness `w` with `R x w`. -/
@[expose] def LanguageOf {X W : Type} (R : X → W → Prop) : Set X :=
  {x | ∃ w, R x w}

/-- Membership characterization for `LanguageOf R`. -/
@[simp, scoped grind =]
theorem mem_languageOf_iff {X W : Type} (R : X → W → Prop) (x : X) :
    x ∈ LanguageOf R ↔ ∃ w, R x w := Iff.rfl

/-- A Witness Encryption (`WE`) scheme for instances `X`, witnesses `W`, messages `M`, and
ciphertexts `C`: encryption takes a statement `x : X` and message `m : M`, and decryption takes a
witness `w : W` and ciphertext `c : C`. -/
structure WitnessEnc (X W M C : Type) where
  /-- Encrypt message `m` to statement `x`. -/
  encrypt : X → M → ProbComp C
  /-- Deterministically decrypt ciphertext `c` using witness `w`. -/
  decrypt : W → C → Option M

namespace WitnessEnc

variable {X W M C σ : Type}

/-- Zero-error correctness of a witness encryption scheme with respect to relation `R`: whenever
`R x w` holds, decrypting any honest encryption of `m` under `x` with witness `w` returns
`some m`. -/
@[expose] def Correct (R : X → W → Prop) (E : WitnessEnc X W M C) : Prop :=
  ∀ x w m, R x w →
    ∀ c ∈ (ProbComp.eval (E.encrypt x m)).support, E.decrypt w c = some m

end WitnessEnc

/-- Soundness experiment `b` of witness encryption for a fixed statement `x` and challenge validity
predicate `valid`: reuses `lrExperiment` on the single-instance encryption oracle `E.encrypt x`. -/
@[expose] def weSoundnessExperiment {X W M C σ : Type}
    (E : WitnessEnc X W M C) (valid : M → M → Bool) (x : X)
    (A : TwoStage X (MessagePair M) C Bool σ) (b : Bool) : Experiment :=
  lrExperiment (fun _ => valid) E.encrypt A b x

/-- Asymptotic soundness security of a witness encryption family `E` for relation `R`: for every
sequence of NO instances `x` (`∀ n, x n ∉ LanguageOf R`), every state type `σ` with encoding
`encσ`, and every uniform strict-PPT two-stage adversary `A`, the distinguishing advantage in
`weSoundnessExperiment` is negligible. -/
@[expose] def WitnessEnc.Sound {X W M C : Type} (R : X → W → Prop)
    (encX : X ↪ List Bool) (encM : M ↪ List Bool) (encC : C ↪ List Bool)
    (valid : ℕ → M → M → Bool) (E : ℕ → WitnessEnc X W M C) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∉ LanguageOf R) →
    ∀ (σ : Type) (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A n => ProbComp.eval (weSoundnessExperiment (E n) (valid n) (x n) (A n) false))
        (fun A n => ProbComp.eval (weSoundnessExperiment (E n) (valid n) (x n) (A n) true))
        (TwoStage.IsPPT encX (encMessagePair encM) encC encBool encσ)

/-- Asymptotic extractable witness encryption (`WitnessEnc.Extractable`, novel to this library):
for every instance sequence `x` and every uniform strict-PPT two-stage adversary `A` achieving
non-negligible distinguishing advantage in `weSoundnessExperiment`, there exists a **uniform
strict-PPT** witness extractor `Ext : ℕ → X → ProbComp W` (running on `(1^n, x)` without auxiliary
input or black-box access to `A`) outputting a valid witness `R (x n) w` with non-negligible
probability. Implies `WitnessEnc.Sound` (`WitnessEnc.Extractable.sound`). -/
@[expose] def WitnessEnc.Extractable {X W M C : Type} (R : X → W → Prop)
    [∀ x w, Decidable (R x w)]
    (encX : X ↪ List Bool) (encW : W ↪ List Bool)
    (encM : M ↪ List Bool) (encC : C ↪ List Bool)
    (valid : ℕ → M → M → Bool) (E : ℕ → WitnessEnc X W M C) : Prop :=
  ∀ (x : ℕ → X) (σ : Type) (encσ : σ ↪ List Bool)
    (A : ℕ → TwoStage X (MessagePair M) C Bool σ),
    TwoStage.IsPPT encX (encMessagePair encM) encC encBool encσ A →
    ¬ Negligible (fun n =>
      Experiment.advantage
        (weSoundnessExperiment (E n) (valid n) (x n) (A n) false)
        (weSoundnessExperiment (E n) (valid n) (x n) (A n) true)) →
    ∃ Ext : ℕ → X → ProbComp W,
      IsPPTOn (encProd encUnary encX) encW (fun p => Ext p.1 p.2) ∧
      ¬ Negligible (fun n =>
        Game.succProbability ((ProbComp.eval (Ext n (x n))).map fun w => decide (R (x n) w)))

/-- Original implication step: extractable witness encryption (`WitnessEnc.Extractable`) implies
sound witness encryption (`WitnessEnc.Sound`), because no extractor can produce valid witnesses on
NO instances `x n ∉ LanguageOf R`. -/
theorem WitnessEnc.Extractable.sound {X W M C : Type} {R : X → W → Prop}
    [∀ x w, Decidable (R x w)]
    {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    {encM : M ↪ List Bool} {encC : C ↪ List Bool}
    {valid : ℕ → M → M → Bool} {E : ℕ → WitnessEnc X W M C}
    (hext : WitnessEnc.Extractable R encX encW encM encC valid E) :
    WitnessEnc.Sound R encX encM encC valid E := by
  intro x hno σ encσ A hA
  by_contra hnotNeg
  obtain ⟨Ext, _, hExt⟩ := hext x σ encσ A hA hnotNeg
  refine hExt (negligible_zero.congr fun n => ?_)
  have hfalse : ∀ w : W, decide (R (x n) w) = false := fun w =>
    decide_eq_false fun hr => hno n ⟨w, hr⟩
  have hmap : ((ProbComp.eval (Ext n (x n))).map fun w => decide (R (x n) w)) = PMF.pure false := by
    simp only [PMF.map, Function.comp_def, hfalse, PMF.bind_const]
  rw [hmap]
  simp [Game.succProbability]

/-! ### Witness Encryption negative attacks and non-vacuity witnesses -/

/-- Concrete NP witness relation for evenness: `EvenWitness x w ↔ x = 2 * w`. -/
@[expose] def EvenWitness (x w : ℕ) : Prop := x = 2 * w

instance (x w : ℕ) : Decidable (EvenWitness x w) :=
  inferInstanceAs (Decidable (x = 2 * w))

/-- **Non-vacuity of `EvenWitness`**: `4` is a YES instance (`w = 2`) and `3` is a NO instance. -/
theorem evenWitness_yes_no_witness :
    (4 : ℕ) ∈ LanguageOf EvenWitness ∧ (3 : ℕ) ∉ LanguageOf EvenWitness := by
  refine ⟨⟨2, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  change 3 = 2 * w at hw
  omega

/-- Broken plaintext witness encryption scheme: outputs `m` in the clear regardless of `x`. -/
@[expose] def cleartextWE {X W M : Type} : WitnessEnc X W M M where
  encrypt _ m := pure m
  decrypt _ c := some c

-- `cleartextWE` is trivially correct for every relation `R`.
private example {X W M : Type} (R : X → W → Prop) :
    (cleartextWE (X := X) (W := W) (M := M)).Correct R := by
  intro x w m _ c hc
  supp_cases hc [cleartextWE] with rfl
  rfl

/-- Two-stage attacker breaking `cleartextWE` over Boolean messages with exact advantage `1`. -/
@[expose] def cleartextWEAdversary {X : Type} : TwoStage X (MessagePair Bool) Bool Bool Unit where
  choose _ := pure (⟨false, true⟩, ())
  guess _ ct := pure ct

/-- **Negative attack witness for broken plaintext WE**: on the concrete NO instance
`3 ∉ LanguageOf EvenWitness`, `cleartextWEAdversary` breaks `cleartextWE` with exact advantage
`1`. -/
theorem cleartextWE_soundness_advantage_eq_one :
    Experiment.advantage
      (weSoundnessExperiment (cleartextWE (X := ℕ) (W := ℕ) (M := Bool))
        (fun _ _ => true) 3 cleartextWEAdversary false)
      (weSoundnessExperiment (cleartextWE (X := ℕ) (W := ℕ) (M := Bool))
        (fun _ _ => true) 3 cleartextWEAdversary true) = 1 := by
  simp [Experiment.advantage, weSoundnessExperiment, lrExperiment, cleartextWE,
    cleartextWEAdversary, Game.advantage, Game.succProbability]

/-- `cleartextWE` is NOT sound for `EvenWitness`. -/
theorem not_sound_cleartextWE :
    ¬ WitnessEnc.Sound EvenWitness encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) := by
  intro hsound
  have hno : ∀ _ : ℕ, (3 : ℕ) ∉ LanguageOf EvenWitness := fun _ => evenWitness_yes_no_witness.2
  have hppt : TwoStage.IsPPT encNat (encMessagePair encBool) encBool encBool encUnit
      (fun _ => cleartextWEAdversary) :=
    { choose := by realize_ppt [cleartextWEAdversary]
      guess := by realize_ppt [cleartextWEAdversary] }
  have hneg := hsound (fun _ => 3) hno Unit encUnit (fun _ => cleartextWEAdversary) hppt
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    (hneg.congr fun _ => cleartextWE_soundness_advantage_eq_one)

/-- `cleartextWE` is NOT extractable for `EvenWitness`. -/
theorem not_extractable_cleartextWE :
    ¬ WitnessEnc.Extractable EvenWitness encNat encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) :=
  fun hext => not_sound_cleartextWE hext.sound

/-- Universal witness-holder adversary for ANY witness encryption scheme `E`: given a witness `w`
and two distinct messages `(m₀, m₁)`, challenges on `(m₀, m₁)` and decrypts using `w`. -/
@[expose] def witnessHolderAdversary {X W M C : Type} [DecidableEq M]
    (E : WitnessEnc X W M C) (w : W) (m₀ m₁ : M) : TwoStage X (MessagePair M) C Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ ct := pure (decide (E.decrypt w ct = some m₁))

/-- **Essentiality of the NO-instance guard (`x ∉ LanguageOf R`)**: for ANY correct witness
encryption scheme `E`, ANY YES instance `x ∈ LanguageOf R` with witness `w` (`R x w`), and ANY
valid distinct challenge pair `m₀ ≠ m₁`, the witness-holder adversary achieves exact
`Experiment.advantage = 1`. -/
theorem witnessHolder_advantage_eq_one {X W M C : Type} [DecidableEq M]
    {R : X → W → Prop} {E : WitnessEnc X W M C} (hcorr : E.Correct R)
    {valid : M → M → Bool} {x : X} {w : W} (hr : R x w)
    {m₀ m₁ : M} (hv : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) :
    Experiment.advantage
      (weSoundnessExperiment E valid x (witnessHolderAdversary E w m₀ m₁) false)
      (weSoundnessExperiment E valid x (witnessHolderAdversary E w m₀ m₁) true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval (weSoundnessExperiment E valid x (witnessHolderAdversary E w m₀ m₁) b) =
        PMF.pure b := by
    intro b
    simp only [weSoundnessExperiment, lrExperiment, witnessHolderAdversary, hv, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun c hc => ?_).trans (PMF.bind_const _ _)
    rw [hcorr x w ((⟨m₀, m₁⟩ : MessagePair M).select b) hr c hc]
    cases b <;> simp [hne]
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

/-- Ideal classical witness encryption scheme for any relation `R`: outputs `some m` iff
`x ∈ LanguageOf R` and `none` when `x ∉ LanguageOf R`. Demonstrates simultaneous non-vacuity of
`WitnessEnc.Correct`, `WitnessEnc.Sound`, and `WitnessEnc.Extractable` (all strictly `< 1` on
NO instances with exact advantage `0`). -/
@[expose] noncomputable def classicalIdealWE {X W M : Type} (R : X → W → Prop) :
    WitnessEnc X W M (Option M) where
  encrypt x m :=
    letI := Classical.dec (x ∈ LanguageOf R)
    pure (if x ∈ LanguageOf R then some m else none)
  decrypt _ c := c

/-- `classicalIdealWE R` is zero-error correct for `R`. -/
theorem classicalIdealWE_correct {X W M : Type} (R : X → W → Prop) :
    (classicalIdealWE (M := M) R).Correct R := by
  intro x w m hr c hc
  have hmem : x ∈ LanguageOf R := ⟨w, hr⟩
  simp only [classicalIdealWE, hmem, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hc
  subst hc
  rfl

/-- **Non-vacuity witness for witness encryption soundness**: on every NO instance
`x ∉ LanguageOf R`, `classicalIdealWE R` achieves exact `Experiment.advantage = 0 < 1` against
every adversary `A`. -/
theorem classicalIdealWE_soundness_advantage_eq_zero {X W M σ : Type} (R : X → W → Prop)
    (valid : M → M → Bool) {x : X} (hno : x ∉ LanguageOf R)
    (A : TwoStage X (MessagePair M) (Option M) Bool σ) :
    Experiment.advantage
      (weSoundnessExperiment (classicalIdealWE R) valid x A false)
      (weSoundnessExperiment (classicalIdealWE R) valid x A true) = 0 := by
  simp [Experiment.advantage, weSoundnessExperiment, lrExperiment, classicalIdealWE, hno]

/-- `classicalIdealWE R` satisfies asymptotic `WitnessEnc.Sound`. -/
theorem classicalIdealWE_sound {X W M : Type} (R : X → W → Prop)
    (encX : X ↪ List Bool) (encM : M ↪ List Bool) (valid : ℕ → M → M → Bool) :
    WitnessEnc.Sound R encX encM (encOption encM) valid (fun _ => classicalIdealWE R) := by
  intro x hno σ encσ A _
  exact negligible_zero.congr fun n =>
    (classicalIdealWE_soundness_advantage_eq_zero R (valid n) (hno n) (A n)).symm

/-- `classicalIdealWE R` satisfies `WitnessEnc.Extractable` with a genuine uniform strict-PPT
extractor whenever `R` admits a polynomial-time witness finder `findWit` on YES instances. -/
theorem classicalIdealWE_extractable {X W M : Type} (R : X → W → Prop)
    [∀ x w, Decidable (R x w)]
    (encX : X ↪ List Bool) (encW : W ↪ List Bool)
    (encM : M ↪ List Bool) (valid : ℕ → M → M → Bool)
    (findWit : X → W) (hfind : ComputableInPolyTime findWit encX encW)
    (hvalidWit : ∀ x, x ∈ LanguageOf R → R x (findWit x)) :
    WitnessEnc.Extractable R encX encW encM (encOption encM) valid
      (fun _ => classicalIdealWE R) := by
  intro x σ encσ A _ hnotNeg
  refine ⟨fun _ x' => pure (findWit x'),
    (hfind.comp (ComputableInPolyTime.snd encUnary encX)).isPPTOn, ?_⟩
  intro hExtNeg
  have hle : ∀ n,
      Experiment.advantage
          (weSoundnessExperiment (classicalIdealWE R) (valid n) (x n) (A n) false)
          (weSoundnessExperiment (classicalIdealWE R) (valid n) (x n) (A n) true) ≤
        Game.succProbability ((ProbComp.eval (pure (findWit (x n)))).map
          fun w => decide (R (x n) w)) := by
    intro n
    by_cases hmem : x n ∈ LanguageOf R
    · simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def,
        decide_eq_true (hvalidWit (x n) hmem), Game.succProbability, PMF.pure_apply_self,
        ENNReal.toNNReal_one]
      exact Game.advantage_le_one _ _
    · rw [classicalIdealWE_soundness_advantage_eq_zero R (valid n) hmem (A n)]
      exact zero_le
  exact hnotNeg (by negligible using hle)

/-- **Concrete simultaneous `Correct ∧ Sound ∧ Extractable` non-vacuity witness**:
`classicalIdealWE EvenWitness` satisfies `WitnessEnc.Extractable` with the uniform strict-PPT
extractor `fun _ x => pure (x / 2)`. -/
theorem classicalIdealWE_evenWitness_extractable {M : Type}
    (encM : M ↪ List Bool) (valid : ℕ → M → M → Bool) :
    WitnessEnc.Extractable EvenWitness encNat encNat encM (encOption encM) valid
      (fun _ => classicalIdealWE EvenWitness) :=
  classicalIdealWE_extractable EvenWitness encNat encNat encM valid (fun x => x / 2)
    (ComputableInPolyTime.binary_div' .id' (.const 2))
    (fun _ ⟨w, hw⟩ => by
      change _ = 2 * (_ / 2)
      change _ = 2 * w at hw
      omega)

end Cslib.Crypto.AdvancedEnc
