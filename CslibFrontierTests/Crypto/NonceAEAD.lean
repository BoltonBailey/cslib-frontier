/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.NonceBased
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for the canonical `NonceCipher` AEAD spine

Concrete codec round-trips, non-vacuity refutations linked from
`manual/programs-crypto-and-probability/assumptions.md`, a legitimate-word forgery regression,
a `CMT1 ⇏ CMT4` strict separation (`keyTagOnlyCipher`), a nonce-reuse boundary check separating
nonce-respecting `AE` from misuse-resistant `MRAE`, a direct verification-channel `INT-CTXT` attack
on `verifyIntCtxtGame` (`not_intCtxt_trivialTagCipher`), and a direct nonce-reuse `MRAE` attack on a
single-query-uniform pad cipher (`not_mrae_noncePadCipher`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NonceAEAD

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete codec and encoding round-trips -/

example :
    let q : MessagePair (List Bool) × List Bool × List Bool :=
      (⟨[true, false], [false, true]⟩, [true, true, false], [false, true])
    adCPACodec.decodeQuery (adCPACodec.encodeQuery q) = some q :=
  rfl

example : adCPACodec.decodeQuery ((), []) = none := rfl

example :
    let q : EncQuery (List Bool) (List Bool) (List Bool) :=
      ⟨[true, false], [false, true], [true, true]⟩
    encQueryCodec.decodeQuery (encQueryCodec.encodeQuery q) = some q :=
  rfl

example :
    let q : EncQuery (List Bool) (List Bool) (List Bool) :=
      ⟨[true, false], [false], [true]⟩
    intCtxtTwoChannelCodec.decodeQuery (intCtxtTwoChannelCodec.encodeQuery (Sum.inl q)) =
      some (Sum.inl q) :=
  rfl

example :
    let q : DecQuery (List Bool) (List Bool) (List Bool) :=
      ⟨[true, false], [false], [true]⟩
    intCtxtTwoChannelCodec.decodeQuery (intCtxtTwoChannelCodec.encodeQuery (Sum.inr q)) =
      some (Sum.inr q) :=
  rfl

example :
    let q : DecQuery (List Bool) (List Bool) (List Bool) :=
      ⟨[false, true], [true], [false]⟩
    aeadTwoChannelCodec.decodeQuery (aeadTwoChannelCodec.encodeQuery (Sum.inr q)) =
      some (Sum.inr q) :=
  rfl

example :
    let col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨[true], ⟨[false], [true], [false]⟩, ⟨[true], [false], [true]⟩⟩
    encCMTCollision col =
      delimit [true] ++
        delimit (delimit [false] ++ delimit [true] ++ [false]) ++
        (delimit [true] ++ delimit [false] ++ [true]) :=
  rfl

/-! ### 2. Toy echo cipher and non-vacuity refutations -/

/-- Trivially insecure `Correct` and `Tidy` echo cipher: returns the plaintext unchanged and
accepts every ciphertext on decryption. -/
def echoCipher : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt _ m _ _ := m
  decrypt _ c _ _ := some c

theorem correct_echoCipher : echoCipher.Correct := fun _ _ _ _ => rfl

theorem tidy_echoCipher : echoCipher.Tidy := fun _ _ _ _ _ h => (Option.some.inj h).symm

/-- Uniform 1-query CPA distinguisher querying `([false], [true])` with empty AD and empty nonce,
returning `true` iff the encrypted bit is `[true]`. -/
noncomputable def echoCPADistinguisher : ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun _ _ => do
    let reply ← List.take 2 <$> ProbOracleComp.query
      (adCPACodec.encodeQuery (⟨[false], [true]⟩, [], []))
    return reply == [true, true]

theorem isOraclePPT_echoCPADistinguisher : IsOraclePPT encBool echoCPADistinguisher := by
  realize_ppt [echoCPADistinguisher, adCPACodec]

/-- Non-vacuity of `NonceCipher.INDCPAAD`: `echoCipher` has CPA advantage `1` at every `n`. -/
theorem not_indcpaAD_echo :
    ¬ INDCPAAD (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true) := by
  intro h
  have hneg := h echoCPADistinguisher isOraclePPT_echoCPADistinguisher
  have hadv : ∀ n, Game.advantage
      (ProbComp.eval (echoCipher.cpaExperiment (BitString.sampleList n)
        (fun m₀ m₁ => m₀.length == m₁.length) (fun _ => true)
        (adCPACodec.adapt (echoCPADistinguisher n [])) false))
      (ProbComp.eval (echoCipher.cpaExperiment (BitString.sampleList n)
        (fun m₀ m₁ => m₀.length == m₁.length) (fun _ => true)
        (adCPACodec.adapt (echoCPADistinguisher n [])) true)) = 1 := by
    intro n
    have hq : adCPACodec.decodeQuery (adCPACodec.encodeQuery (⟨[false], [true]⟩, [], [])) =
        some (⟨[false], [true]⟩, [], []) := (adCPACodec.decodeQuery_eq_some_iff _ _).mpr rfl
    simp only [eval_cpaExperiment, adCPACodec.runWith_adapt, echoCPADistinguisher,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
    simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq]
    simp [cpaOracle, adCPACodec, echoCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.bind_const, Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hadv)

/-- Zero-query uniform strict oracle-PPT forger outputting the concrete legitimate word forgery
`some ⟨[true], [false], []⟩`. -/
noncomputable def echoForger :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun _ _ => pure (some ⟨[true], [false], []⟩)

theorem isOraclePPT_echoForger :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) echoForger := by
  realize_ppt [echoForger]

/-- Non-vacuity and legitimate-word forgery regression for `NonceCipher.CiphertextIntegrity`:
`echoForger` wins `ciGame` against `echoCipher` with probability `1` at every `n`. -/
theorem not_ciphertextIntegrity_echo :
    ¬ CiphertextIntegrity (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible echoForger isOraclePPT_echoForger
  have hsucc : ∀ n, Game.succProbability
      (ProbComp.eval (echoCipher.ciGame (BitString.sampleList n)
        (fun _ => true) (fun _ => true) (echoForger n []))) = 1 := by
    intro n
    simp [ciGame, eval_intCtxtExperiment, echoForger, echoCipher,
      runWith_norm, pmf_norm, Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hsucc)

/-- Non-vacuity of `NonceCipher.INTCTXT`: follows from `not_ciphertextIntegrity_echo` via
`INTCTXT.ciphertextIntegrity`. -/
theorem not_intCtxt_echo :
    ¬ INTCTXT (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) := by
  intro h
  exact not_ciphertextIntegrity_echo
    (h.ciphertextIntegrity (ctBound := fun _ mLen => mLen) (by realize_ppt)
      (fun _ _ _ _ _ _ _ _ => le_rfl))

/-- Non-vacuity of `NonceCipher.AEAD`: follows from `not_indcpaAD_echo`. -/
theorem not_aead_echo :
    ¬ AEAD (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true) (fun _ _ => true) :=
  fun h => not_indcpaAD_echo h.1

/-- Non-vacuity of `NonceCipher.AE`: follows from `not_intCtxt_echo` via `AE.intCtxt`. -/
theorem not_ae_echo :
    ¬ AE (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) (fun _ mLen => mLen) := by
  intro h
  exact not_intCtxt_echo
    (h.intCtxt (by realize_ppt) (fun _ _ _ _ _ _ _ _ => le_rfl))

/-- Non-vacuity of `NonceCipher.MRAE`: follows from `not_ae_echo` via `MRAE.ae`. -/
theorem not_mrae_echo :
    ¬ MRAE (fun _ => echoCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) (fun _ mLen => mLen) := by
  intro h
  exact not_ae_echo
    (h.ae (decBound := fun _ cLen => cLen) (by realize_ppt) (by realize_ppt)
      (fun _ _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ hdec => (Option.some.inj hdec).symm ▸ le_rfl))

/-- Uniform strict-PPT committing adversary breaking `CMT1` (and `CMT4`) on `echoCipher` for every
`n ≥ 1` using two distinct `n`-bit keys `false :: 0^{n-1}` and `true :: 0^{n-1}`. -/
def echoCMTAdversary : CMTAdversary :=
  fun n _ =>
    pure ⟨[], ⟨List.replicate n false, [], []⟩,
      ⟨true :: List.replicate (n - 1) false, [], []⟩⟩

theorem isPPT_echoCMTAdversary : IsPPT encCMTCollision echoCMTAdversary := by
  realize_ppt [echoCMTAdversary]

/-- Non-vacuity of `NonceCipher.CMT1`: `echoCMTAdversary` wins `cmt1Experiment` on `echoCipher`
with probability `1` for every `n ≥ 1`. -/
theorem not_cmt1_echo :
    ¬ CMT1 (fun _ => echoCipher) (fun n k => k.length == n) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible echoCMTAdversary isPPT_echoCMTAdversary
  have hge : ∀ n ≥ 1, Game.succProbability
      (ProbComp.eval (echoCipher.cmt1Experiment (fun k => k.length == n) (fun _ => true)
        (echoCMTAdversary n []))) = 1 := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      simp [cmt1Experiment, echoCMTAdversary, isCMT1CollisionBool, echoCipher,
        List.replicate_succ, ProbComp.eval_pure, Game.succProbability]
  exact not_negligible_of_eventually_eq_one (Filter.eventually_atTop.mpr ⟨1, hge⟩) hneg

/-- Non-vacuity of `NonceCipher.CMT4`: follows from `not_cmt1_echo` via `CMT4.cmt1`. -/
theorem not_cmt4_echo :
    ¬ CMT4 (fun _ => echoCipher) (fun n k => k.length == n) (fun _ _ => true) :=
  fun h => not_cmt1_echo h.cmt1

/-! ### 3. Strict separation `CMT1 ⇏ CMT4` -/

/-- A `Correct` cipher committing strictly to the key `k` (prefixing `k` verbatim to the
ciphertext and checking it on decryption) while ignoring `ad` and `nonce`. It satisfies `CMT1`
unconditionally (winning probability `0` for every adversary) yet fails `CMT4` with probability
`1`. -/
def keyTagOnlyCipher : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ _ := k ++ m
  decrypt k c _ _ := if c.take k.length == k then some (c.drop k.length) else none

theorem correct_keyTagOnlyCipher : keyTagOnlyCipher.Correct := by
  intro k m d nonce
  simp [keyTagOnlyCipher]

/-- No two distinct `n`-bit keys can both decrypt the same ciphertext under `keyTagOnlyCipher`, so
`keyTagOnlyCipher` satisfies `CMT1` unconditionally. -/
theorem cmt1_keyTagOnlyCipher :
    CMT1 (fun _ => keyTagOnlyCipher) (fun n k => k.length == n) (fun _ _ => true) := by
  apply CMT1.of_negligible
  intro A _
  refine negligible_zero.congr fun n => ?_
  have hfalse : ProbComp.eval (keyTagOnlyCipher.cmt1Experiment (fun k => k.length == n)
      (fun _ => true) (A n [])) = PMF.pure false := by
    simp only [cmt1Experiment, ProbComp.eval_map, PMF.map]
    refine (PMF.bind_congr_on_support _ _ _ fun col _ => ?_).trans (PMF.bind_const _ _)
    have hbot : keyTagOnlyCipher.isCMT1CollisionBool (fun k => k.length == n)
        (fun _ => true) col = false := by
      rw [Bool.eq_false_iff, ne_eq, isCMT1CollisionBool_eq_true_iff]
      rintro ⟨hk₁, hk₂, -, -, hne, hd₁, hd₂⟩
      simp only [beq_iff_eq] at hk₁ hk₂
      simp only [keyTagOnlyCipher, Option.isSome_iff_exists] at hd₁ hd₂
      split_ifs at hd₁ with h₁
      · split_ifs at hd₂ with h₂
        · simp only [beq_iff_eq] at h₁ h₂
          rw [hk₁] at h₁
          rw [hk₂] at h₂
          exact hne (h₁.symm.trans h₂)
        · simp at hd₂
      · simp at hd₁
    simp [hbot]
  rw [hfalse]
  simp [Game.succProbability]

/-- Uniform strict-PPT adversary breaking `CMT4` on `keyTagOnlyCipher` with probability `1` by
fixing `k₁ = k₂ = 0^n` and varying the associated data (`[]` vs `[true]`). -/
def keyTagCMT4Adversary : CMTAdversary :=
  fun n _ =>
    let k := List.replicate n false
    pure ⟨k, ⟨k, [], []⟩, ⟨k, [true], []⟩⟩

theorem isPPT_keyTagCMT4Adversary : IsPPT encCMTCollision keyTagCMT4Adversary := by
  realize_ppt [keyTagCMT4Adversary]

/-- `keyTagOnlyCipher` fails `CMT4` with winning probability `1` at every `n`. Together with
`cmt1_keyTagOnlyCipher`, this strictly separates `CMT1` from `CMT4`. -/
theorem not_cmt4_keyTagOnlyCipher :
    ¬ CMT4 (fun _ => keyTagOnlyCipher) (fun n k => k.length == n) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible keyTagCMT4Adversary isPPT_keyTagCMT4Adversary
  have hsucc : ∀ n, Game.succProbability
      (ProbComp.eval (keyTagOnlyCipher.cmt4Experiment (fun k => k.length == n) (fun _ => true)
        (keyTagCMT4Adversary n []))) = 1 := by
    intro n
    simp [cmt4Experiment, keyTagCMT4Adversary, isCMT4CollisionBool, keyTagOnlyCipher,
      ProbComp.eval_pure, Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hsucc)

/-! ### 4. Nonce-reuse boundary: `AE` rejects repeated nonces while `MRAE` admits them -/

/-- Two-query word-level adversary repeating nonce `[]` on distinct messages `[false]` and `[true]`,
returning `true` iff both encryption queries returned `some [false]` and `some [true]`. -/
noncomputable def nonceReuseAdversary : FunctionOracleComp Bool Bool := do
  let r₁ ← List.take 2 <$>
    ProbOracleComp.query (false, encEncQuery encBits encBits encBits ⟨[false], [], []⟩)
  let r₂ ← List.take 2 <$>
    ProbOracleComp.query (false, encEncQuery encBits encBits encBits ⟨[true], [], []⟩)
  return (r₁ == [true, false]) && (r₂ == [true, true])

/-- Repeating a nonce in nonce-respecting `aeRealGame` sets `ok := false` and forces output
`false`, even on the trivially insecure `echoCipher`. -/
example :
    ProbComp.eval (echoCipher.aeRealGame (pure []) (fun _ => true) (fun _ => true)
      nonceReuseAdversary) = PMF.pure false := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (false, encEncQuery encBits encBits encBits ⟨[false], [], []⟩) =
      some (Sum.inl ⟨[false], [], []⟩) := by simp [aeadTwoChannelCodec]
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (false, encEncQuery encBits encBits encBits ⟨[true], [], []⟩) =
      some (Sum.inl ⟨[true], [], []⟩) := by simp [aeadTwoChannelCodec]
  simp only [aeRealGame, eval_aeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
    OracleCodec.functionOracle_stateT_of_some _ _ hq₂]
  simp [aeRealOracle, echoCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

/-- The same nonce-reusing adversary stays admissible (`ok = true`) in `mraeRealGame` on
`echoCipher` because the two queried triples `([false], [], [])` and `([true], [], [])` are
distinct, outputting `true` with probability `1`. -/
example :
    ProbComp.eval (echoCipher.mraeRealGame (pure []) (fun _ => true) (fun _ => true)
      nonceReuseAdversary) = PMF.pure true := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (false, encEncQuery encBits encBits encBits ⟨[false], [], []⟩) =
      some (Sum.inl ⟨[false], [], []⟩) := by simp [aeadTwoChannelCodec]
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (false, encEncQuery encBits encBits encBits ⟨[true], [], []⟩) =
      some (Sum.inl ⟨[true], [], []⟩) := by simp [aeadTwoChannelCodec]
  simp only [mraeRealGame, eval_mraeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  have h1 : decide (({ msg := [false], ad := [], nonce := [] } :
      EncQuery (List Bool) (List Bool) (List Bool)) ∉ []) = true := rfl
  have h2 : decide (({ msg := [true], ad := [], nonce := [] } :
      EncQuery (List Bool) (List Bool) (List Bool)) ∉
        [{ msg := [false], ad := [], nonce := [] }]) = true := decide_eq_true (by simp)
  simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
    OracleCodec.functionOracle_stateT_of_some _ _ hq₂]
  simp only [mraeRealOracle, echoCipher, Bool.true_and, h1, h2, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
  rfl

/-! ### 5. Direct `INT-CTXT` verification-channel forgery and nonce-reuse `MRAE` break -/

/-- Length-preserving bitwise XOR of `msg` with `pad` (right-padded with `false` bits). -/
private def xorPad (pad msg : List Bool) : List Bool :=
  msg.zipWith Bool.xor (pad ++ List.replicate msg.length false)

@[local simp] private theorem xorPad_xorPad (pad msg : List Bool) :
    xorPad pad (xorPad pad msg) = msg := by
  apply List.ext_getElem (by simp [xorPad])
  intro i hi _
  simp only [xorPad, List.getElem_zipWith, List.length_zipWith, List.length_append,
    List.length_replicate, Nat.min_eq_left (Nat.le_add_left _ _)]
  by_cases hp : i < pad.length
  · simp [List.getElem_append_left hp]
  · simp [List.getElem_append_right (Nat.le_of_not_lt hp)]

@[local simp] private theorem xorPad_singleton (pad : List Bool) (b : Bool) :
    xorPad pad [b] = [xor b (pad.headD false)] := by
  cases pad <;> rfl

/-- A `Correct` and `Tidy` nonce-based cipher that encrypts with a `(k, nonce)`-derived XOR pad and
prepends a constant unkeyed tag bit `true`, rejecting ciphertexts without leading `true` yet
providing zero authenticity. -/
def trivialTagCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ nonce := true :: xorPad (k ++ nonce) m
  decrypt k c _ nonce :=
    match c with
    | true :: body => some (xorPad (k ++ nonce) body)
    | _ => none

theorem correct_trivialTagCipher : trivialTagCipher.Correct := by
  intro k m d nonce
  simp [trivialTagCipher]

theorem tidy_trivialTagCipher : trivialTagCipher.Tidy := by
  intro k c d nonce m hdec
  cases c with
  | nil => simp [trivialTagCipher] at hdec
  | cons b body =>
    cases b with
    | false => simp [trivialTagCipher] at hdec
    | true =>
      simp only [trivialTagCipher, Option.some.injEq] at hdec
      subst hdec
      simp [trivialTagCipher]

/-- Uniform 1-query two-channel oracle-PPT forger attacking `NonceCipher.verifyIntCtxtGame` directly
via the verification channel (`true`) with the unqueried valid-tag triple `⟨[true], [], []⟩`. -/
noncomputable def trivialTagIntCtxtForger :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun _ _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query
      (intCtxtTwoChannelCodec.encodeQuery (Sum.inr ⟨[true], [], []⟩))
    return reply == [true]

theorem isOraclePPT_trivialTagIntCtxtForger : IsOraclePPT encBool trivialTagIntCtxtForger := by
  realize_ppt [trivialTagIntCtxtForger, intCtxtTwoChannelCodec]

/-- `trivialTagIntCtxtForger` achieves exact forgery probability `1` directly in
`verifyIntCtxtGame` against `trivialTagCipher` at every `n`. -/
theorem succProbability_verifyIntCtxtGame_trivialTagCipher (n : ℕ) :
    Game.succProbability (ProbComp.eval (trivialTagCipher.verifyIntCtxtGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (trivialTagIntCtxtForger n []))) = 1 := by
  have hq : intCtxtTwoChannelCodec.decodeQuery
      (intCtxtTwoChannelCodec.encodeQuery (Sum.inr ⟨[true], [], []⟩)) =
      some (Sum.inr ⟨[true], [], []⟩) :=
    (intCtxtTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [verifyIntCtxtGame, eval_verifyIntCtxtExperiment, intCtxtTwoChannelCodec.runWith_adapt,
    trivialTagIntCtxtForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq]
  simp [verifyIntCtxtOracle, trivialTagCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    PMF.bind_const, Game.succProbability]

/-- Direct verification-channel `INT-CTXT` refutation: `trivialTagCipher` fails canonical
`NonceCipher.INTCTXT` with exact forgery probability `1`. -/
theorem not_intCtxt_trivialTagCipher :
    ¬ NonceCipher.INTCTXT (fun _ => trivialTagCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible trivialTagIntCtxtForger isOraclePPT_trivialTagIntCtxtForger
  exact not_negligible_const one_ne_zero
    (hneg.congr succProbability_verifyIntCtxtGame_trivialTagCipher)

/-- A `Correct` and `Tidy` nonce-based cipher encrypting with a `(k, nonce)`-derived XOR pad. On a
single fresh-nonce 1-bit query at `n ≥ 1`, the ciphertext is uniformly random (`uniformList 1`),
yet repeating the same nonce across two distinct messages deterministically leaks their XOR. -/
def noncePadCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ nonce := xorPad (k ++ nonce) m
  decrypt k c _ nonce := some (xorPad (k ++ nonce) c)

theorem correct_noncePadCipher : noncePadCipher.Correct := by
  intro k m d nonce
  simp [noncePadCipher]

theorem tidy_noncePadCipher : noncePadCipher.Tidy := by
  intro k c d nonce m hdec
  simp only [noncePadCipher, Option.some.injEq] at hdec
  subst hdec
  simp [noncePadCipher]

/-- Single-query fresh-nonce hiding sanity check: for any `n ≥ 1`, encrypting any 1-bit message
`[b]` under a uniform `n`-bit key yields the exact uniform 1-bit distribution `uniformList 1`. -/
theorem eval_single_encrypt_noncePadCipher {n : ℕ} (hn : 1 ≤ n) (b : Bool) (d nonce : List Bool) :
    (BitString.uniformList n).map (fun k => noncePadCipher.encrypt k [b] d nonce) =
      BitString.uniformList 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [BitString.uniformList_succ m, BitString.uniformList_succ 0, BitString.uniformList_zero]
  simp only [noncePadCipher, PMF.map_bind, PMF.map_comp, Function.comp_def, List.cons_append,
    xorPad_singleton, List.headD_cons, PMF.pure_map]
  simp only [PMF.map, Function.comp_def, PMF.bind_const]
  have hbij : (PMF.uniformOfFintype Bool).map (fun bit : Bool => xor b bit) =
      PMF.uniformOfFintype Bool :=
    PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (fun bit : Bool => xor b bit)
      ⟨fun x y h => by cases b <;> cases x <;> cases y <;> simp_all,
       fun y => ⟨xor b y, by cases b <;> cases y <;> rfl⟩⟩)
  calc
    (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure [xor b bit])
        = ((PMF.uniformOfFintype Bool).map (fun bit => xor b bit)).map (fun bit => [bit]) := by
          simp [PMF.map, Function.comp_def]
    _ = (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure [bit]) := by
          rw [hbij]; rfl

/-- Uniform two-query repeated-nonce oracle-PPT distinguisher against `MRAE`: encrypts distinct
messages `[false]` and `[true]` under the same nonce `[]` and checks that both replies are valid
1-bit ciphertexts (`length == 2`) and distinct (`r₁ != r₂`). -/
noncomputable def nonceReuseMRAEDistinguisher :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun _ _ => do
    let r₁ ← List.take 2 <$> ProbOracleComp.query
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩))
    let r₂ ← List.take 2 <$> ProbOracleComp.query
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩))
    return (r₁.length == 2) && (r₂.length == 2) && (r₁ != r₂)

theorem isOraclePPT_nonceReuseMRAEDistinguisher :
    IsOraclePPT encBool nonceReuseMRAEDistinguisher := by
  realize_ppt [nonceReuseMRAEDistinguisher, aeadTwoChannelCodec]

/-- Boundary check: under nonce-respecting `aeRealGame`, `nonceReuseMRAEDistinguisher` triggers
`ok := false` on its second query and outputs `false` with probability `1`. -/
theorem eval_aeRealGame_nonceReuseMRAEDistinguisher (n : ℕ) :
    ProbComp.eval (noncePadCipher.aeRealGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])) = PMF.pure false := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [aeRealGame, eval_aeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
    OracleCodec.functionOracle_stateT_of_some _ _ hq₂]
  simp [aeRealOracle, noncePadCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    PMF.bind_const]

private theorem eval_mraeRealGame_noncePadCipher (n : ℕ) :
    ProbComp.eval (noncePadCipher.mraeRealGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])) = PMF.pure true := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [mraeRealGame, eval_mraeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
    OracleCodec.functionOracle_stateT_of_some _ _ hq₂]
  simp only [mraeRealOracle, aeadTwoChannelCodec, noncePadCipher, Bool.true_and,
    List.not_mem_nil]
  refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
  have hne : (EncQuery.mk [true] ([] : List Bool) ([] : List Bool)) ≠ ⟨[false], [], []⟩ := by
    intro h; cases h
  simp only [decide_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    Prod.map_apply, id_eq, List.mem_singleton, hne, not_false_eq_true, List.append_nil,
    xorPad_singleton, Bool.false_xor, Bool.true_xor, Bool.true_and]
  cases k.headD false <;> rfl

private theorem succProbability_mraeIdealGame_nonceReuse :
    Game.succProbability (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher 0 []))) = 1 / 2 := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hne : (EncQuery.mk [true] ([] : List Bool) ([] : List Bool)) ≠ ⟨[false], [], []⟩ := by
    intro h; cases h
  have heval : ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher 0 [])) =
      (PMF.uniformOfFintype Bool).bind fun b₁ =>
        (PMF.uniformOfFintype Bool).map fun b₂ => b₁ != b₂ := by
    simp only [mraeIdealGame, eval_mraeIdealExperiment, aeadTwoChannelCodec.runWith_adapt,
      nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    simp_rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
      OracleCodec.functionOracle_stateT_of_some _ _ hq₂]
    simp only [mraeIdealOracle, aeadTwoChannelCodec, List.length_singleton, Bool.true_and,
      List.not_mem_nil, decide_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList_succ 0, BitString.uniformList_zero,
      PMF.pure_map, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply,
      id_eq, Function.comp_def, List.mem_singleton, hne, not_false_eq_true]
    refine PMF.bind_congr_on_support _ _ _ fun b₁ _ => ?_
    simp only [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun b₂ _ => ?_
    cases b₁ <;> cases b₂ <;> rfl
  ext
  rw [Game.coe_succProbability, heval]
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, bne_self_eq_false,
    Bool.true_bne, Bool.false_bne, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- `nonceReuseMRAEDistinguisher` achieves exact MRAE distinguishing advantage `1 / 2` against
`noncePadCipher` at every `n`. -/
theorem advantage_mrae_noncePadCipher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (noncePadCipher.mraeRealGame (BitString.sampleList n)
        (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])))
      (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
        (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n []))) = 1 / 2 := by
  have hideal : Game.succProbability (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n []))) = 1 / 2 :=
    succProbability_mraeIdealGame_nonceReuse
  rw [eval_mraeRealGame_noncePadCipher n, ← NNReal.coe_inj, Game.coe_advantage, hideal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  norm_num

/-- Direct nonce-reuse `MRAE` refutation: `noncePadCipher` fails canonical `NonceCipher.MRAE` with
exact advantage `1 / 2` despite hiding single fresh-nonce 1-bit queries uniformly. -/
theorem not_mrae_noncePadCipher :
    ¬ NonceCipher.MRAE (fun _ => noncePadCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) (fun _ mLen => mLen) := by
  intro h
  have hneg := h nonceReuseMRAEDistinguisher isOraclePPT_nonceReuseMRAEDistinguisher
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (hneg.congr advantage_mrae_noncePadCipher)

end CslibFrontierTests.Crypto.NonceAEAD
