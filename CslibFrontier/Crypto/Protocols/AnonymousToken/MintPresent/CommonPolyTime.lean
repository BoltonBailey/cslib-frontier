/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time blind-commitment opening-inversion reduction witnesses

This module provides uniform strict-PPT word-level realizations of
`Cslib.Crypto.AnonymousToken.MintPresent.blindComInvHidingAdv` and
`Cslib.Crypto.AnonymousToken.MintPresent.blindComInvBindingAdv`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/Common.lean`) over
`Unlinkability.WordOpeningCommitment`, reusing its `CommitmentScheme` adapter
(`WordOpeningCommitment.toCommitmentScheme`) and setup distribution
(`WordOpeningCommitment.keyDist`). Keyless blind commitments are the special case
`Com.keyGen = fun _ => pure []`.

At each security parameter `n`, a word-level opening inverter
`I : ℕ → List Bool → ProbComp (List Bool)` receives `encProd encBits encBits (ck, c)` for
`ck ← Com.keyGen n` and `c = Com.eval n ck (m₀ n) r` (`r ← Com.openSample n`), and tries to output
an opening `r'` with `Com.eval n ck (m₀ n) r' = c`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.blindComOfWord`: typed `BlindCom` slice of a
  `WordOpeningCommitment` at `(n, ck)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindComInvHidingAdvWord`: uniform strict-PPT
  `Encryption.WordAdversary` realizing `blindComInvHidingAdv`.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindComInvBindingAdvWord`: uniform strict-PPT
  commitment-binding adversary realizing `blindComInvBindingAdv`.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindComInversionWordGame`: word-level opening-inversion
  experiment averaged over `ck ← Com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.encSecWordPair`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encSecWordQuad`: framed input encodings for CRS-model
  presentation systems and extraction-failure adversaries.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordPresentationSystem`: CRS-model word-level
  presentation proof system with independent PPT honest (`setup`, returning `(crs, tdExt)`) and
  simulated (`simSetup`, returning `(crsSim, tdSim)`) reference-string generators, prover,
  deterministic verifier, and trapdoored simulator (aligned with
  `Cslib.Crypto.Protocols.WordCRSNIZK`, decoupled from trapdoorless
  `Unlinkability.WordProverSystem`).

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_filterMapWithInput`: polynomial-time
  framed `List.filterMap` combinator.
* `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_blindComInvHidingAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_blindComInvBindingAdvWord`: uniform strict-PPT
  efficiency certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_hidingGame_blindComInvHidingAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_bindingGame_blindComInvBindingAdvWord_eq`: exact
  `PMF` law equalities against `blindComInvHidingAdv` (both worlds `b : Bool`) and
  `blindComInvBindingAdv` averaged over `Com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindComInversionWordGame_succProbability_le`: concrete
  word-level opening-inversion bound for any `m₀ n ≠ m₁ n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_blindComInversionWordGame_of_hiding_binding`:
  asymptotic opening-inversion hardness from `CommitmentScheme.ComputationalHiding` and
  `CommitmentScheme.Binding`.

## References

Original word-level strict-PPT certification of `blindComInvHidingAdv` and `blindComInvBindingAdv`
over `CommitmentScheme.ComputationalHiding` and `CommitmentScheme.Binding` ([BonehShoup2023],
Section 8.12, Definition 8.8, p. 344).
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment)
open scoped NNReal Encryption

/-- Typed keyless `BlindCom` slice of a `WordOpeningCommitment` at fixed `(n, ck)`. -/
@[expose] def blindComOfWord (Com : WordOpeningCommitment) (n : ℕ) (ck : List Bool) :
    BlindCom (List Bool) (List Bool) (List Bool) where
  openSample := Com.openSample n
  eval := Com.eval n ck

/-- Word-level `Encryption.WordAdversary` realizing `blindComInvHidingAdv` against
`Com.toCommitmentScheme`. Stage 1 extracts `ck` from `encProd encUnary encBits (n, ck)` via
`dropDelimited` and delegates both stages to `blindComInvHidingAdv` at `blindComOfWord Com n ck`. -/
@[expose] def blindComInvHidingAdvWord (Com : WordOpeningCommitment)
    (m₀ m₁ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool)) :
    Encryption.WordAdversary where
  choose n ckWord :=
    let ck := dropDelimited ckWord
    (fun p => ⟨p.1, ck⟩) <$>
      (blindComInvHidingAdv (blindComOfWord Com n ck) (m₀ n) (m₁ n)
        (fun c => I n (encProd encBits encBits (ck, c)))).choose ()
  guess n ck cStar :=
    (blindComInvHidingAdv (blindComOfWord Com n ck) (m₀ n) (m₁ n)
      (fun c => I n (encProd encBits encBits (ck, c)))).guess () cStar

/-- Word-level commitment-binding adversary realizing `blindComInvBindingAdv` against
`Com.toCommitmentScheme`. Extracts `ck` via `dropDelimited`, invokes `blindComInvBindingAdv` at
`blindComOfWord Com n ck`, and projects the resulting `Commitment.BindingCollision` to word
tuples `(c, (m₀ n, r₀), (m₁ n, r₁))`. -/
@[expose] def blindComInvBindingAdvWord (Com : WordOpeningCommitment)
    (m₀ m₁ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool))
    (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) :=
  let ck := dropDelimited ckWord
  (fun col => (col.commitment, (col.msg₀, col.opening₀), (col.msg₁, col.opening₁))) <$>
    blindComInvBindingAdv (blindComOfWord Com n ck) (m₀ n) (m₁ n)
      (fun c => I n (encProd encBits encBits (ck, c))) ()

/-- Word-level blind-commitment opening-inversion experiment at security parameter `n`: sample
`ck ← Com.keyGen n` and run `inversionExperiment` on `r ↦ Com.eval n ck (m₀ n) r` with `I`
receiving `encProd encBits encBits (ck, c)`. -/
@[expose] def blindComInversionWordGame (Com : WordOpeningCommitment)
    (m₀ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : ProbComp Bool := do
  let ck ← Com.keyGen n
  inversionExperiment (Com.openSample n) (Com.eval n ck (m₀ n))
    (fun c => I n (encProd encBits encBits (ck, c)))

/-- `blindComInvHidingAdvWord` is a uniform strict-PPT `Encryption.WordAdversary` whenever `m₀`,
`m₁` are polynomial-time computable in unary `n` and `I` is uniform strict PPT. -/
theorem isPPT_blindComInvHidingAdvWord (Com : WordOpeningCommitment)
    {m₀ m₁ : ℕ → List Bool} {I : ℕ → List Bool → ProbComp (List Bool)}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hI : IsPPT encBits I) :
    Encryption.WordAdversary.IsPPT (blindComInvHidingAdvWord Com m₀ m₁ I) := by
  refine ⟨?_, ?_⟩
  · simp only [blindComInvHidingAdvWord, blindComInvHidingAdv, map_pure]
    realize_ppt
  · dsimp only [blindComInvHidingAdvWord, blindComInvHidingAdv, blindComOfWord,
      Encryption.encGuessInput]
    realize_ppt

/-- `blindComInvBindingAdvWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`)
whenever `m₀`, `m₁` are polynomial-time computable in unary `n` and `I` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_blindComInvBindingAdvWord (Com : WordOpeningCommitment)
    {m₀ m₁ : ℕ → List Bool} {I : ℕ → List Bool → ProbComp (List Bool)}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hI : IsPPT encBits I) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => blindComInvBindingAdvWord Com m₀ m₁ I input.1 input.2) := by
  have _ := Com.openSample_ppt
  refine (by realize_ppt : IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => do
        let ck := dropDelimited input.2
        let r₁ ← Com.openSample input.1
        let c := Com.eval input.1 ck (m₁ input.1) r₁
        let r₀ ← I input.1 (encProd encBits encBits (ck, c))
        return (c, (m₀ input.1, r₀), (m₁ input.1, r₁)))).congr fun ⟨n, ckWord⟩ => by
    simp only [blindComInvBindingAdvWord, blindComInvBindingAdv, blindComOfWord, pmf_norm]

/-- Exact `PMF` law equality between `Com.toCommitmentScheme.hidingGame` on
`blindComInvHidingAdvWord` and the `Com.keyGen n`-averaged typed `hidingExperiment` of
`blindComInvHidingAdv`, for both hidden bits `b : Bool`. -/
theorem eval_hidingGame_blindComInvHidingAdvWord_eq (Com : WordOpeningCommitment)
    (m₀ m₁ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool)) (b : Bool) (n : ℕ) :
    Com.toCommitmentScheme.hidingGame Com.keyDist
        (blindComInvHidingAdvWord Com m₀ m₁ I) b n =
      (ProbComp.eval (Com.keyGen n)).bind fun ck =>
        ProbComp.eval ((blindComOfWord Com n ck).toCommitmentScheme.hidingExperiment
          (blindComInvHidingAdv (blindComOfWord Com n ck) (m₀ n) (m₁ n)
            (fun c => I n (encProd encBits encBits (ck, c)))) b) := by
  cases b <;>
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
      blindComInvHidingAdvWord, blindComOfWord, BlindCom.toCommitmentScheme,
      Commitment.Scheme.hidingExperiment, Commitment.Scheme.commitment, lrExperiment,
      MessagePair.select_false, MessagePair.select_true, dropDelimited_encProd_encBits,
      Bool.false_eq_true, and_true, ↓reduceIte, pmf_norm]

/-- Exact `PMF` law equality between `Com.toCommitmentScheme.bindingGame` on
`blindComInvBindingAdvWord` and the `Com.keyGen n`-averaged typed `bindingExperiment` of
`blindComInvBindingAdv`. -/
theorem eval_bindingGame_blindComInvBindingAdvWord_eq (Com : WordOpeningCommitment)
    (m₀ m₁ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Com.toCommitmentScheme.bindingGame Com.keyDist
        (blindComInvBindingAdvWord Com m₀ m₁ I) n =
      (ProbComp.eval (Com.keyGen n)).bind fun ck =>
        ProbComp.eval ((blindComOfWord Com n ck).toCommitmentScheme.bindingExperiment
          (blindComInvBindingAdv (blindComOfWord Com n ck) (m₀ n) (m₁ n)
            (fun c => I n (encProd encBits encBits (ck, c))))) := by
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
    blindComInvBindingAdvWord, blindComOfWord, BlindCom.toCommitmentScheme,
    Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
    dropDelimited_encProd_encBits, pmf_norm]
  congr!

/-- Concrete word-level opening-inversion bound: whenever `m₀ n ≠ m₁ n`, inverting
`r ↦ Com.eval n ck (m₀ n) r` over `ck ← Com.keyGen n` is bounded by the hiding advantage of
`blindComInvHidingAdvWord` plus the binding success probability of `blindComInvBindingAdvWord`. -/
theorem blindComInversionWordGame_succProbability_le (Com : WordOpeningCommitment)
    (m₀ m₁ : ℕ → List Bool) (I : ℕ → List Bool → ProbComp (List Bool))
    (n : ℕ) (hne : m₀ n ≠ m₁ n) :
    Game.succProbability (ProbComp.eval (blindComInversionWordGame Com m₀ I n)) ≤
      Game.advantage
        (Com.toCommitmentScheme.hidingGame Com.keyDist
          (blindComInvHidingAdvWord Com m₀ m₁ I) false n)
        (Com.toCommitmentScheme.hidingGame Com.keyDist
          (blindComInvHidingAdvWord Com m₀ m₁ I) true n) +
      Game.succProbability
        (Com.toCommitmentScheme.bindingGame Com.keyDist
          (blindComInvBindingAdvWord Com m₀ m₁ I) n) := by
  have hfalse :
      Com.toCommitmentScheme.hidingGame Com.keyDist
          (blindComInvHidingAdvWord Com m₀ m₁ I) false n =
        ProbComp.eval (blindComInversionWordGame Com m₀ I n) := by
    rw [eval_hidingGame_blindComInvHidingAdvWord_eq]
    simp only [blindComInversionWordGame, inversionExperiment, blindComOfWord,
      BlindCom.toCommitmentScheme, Commitment.Scheme.hidingExperiment,
      Commitment.Scheme.commitment, lrExperiment, blindComInvHidingAdv,
      MessagePair.select_false, ↓reduceIte, pmf_norm, beq_eq_decide]
    congr!
  have htrue :
      Com.toCommitmentScheme.hidingGame Com.keyDist
          (blindComInvHidingAdvWord Com m₀ m₁ I) true n =
        Com.toCommitmentScheme.bindingGame Com.keyDist
          (blindComInvBindingAdvWord Com m₀ m₁ I) n := by
    rw [eval_hidingGame_blindComInvHidingAdvWord_eq, eval_bindingGame_blindComInvBindingAdvWord_eq]
    simp only [blindComOfWord, BlindCom.toCommitmentScheme, Commitment.Scheme.hidingExperiment,
      Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
      Commitment.Scheme.commitment, lrExperiment, blindComInvHidingAdv, blindComInvBindingAdv,
      MessagePair.select_true, hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
      Bool.and_true, ↓reduceIte, pmf_norm]
  have htri := Game.advantage_triangle
    (Com.toCommitmentScheme.hidingGame Com.keyDist (blindComInvHidingAdvWord Com m₀ m₁ I) false n)
    (Com.toCommitmentScheme.hidingGame Com.keyDist (blindComInvHidingAdvWord Com m₀ m₁ I) true n)
    (PMF.pure false)
  simpa only [Game.advantage_pure_false, hfalse, htrue] using htri

/-- Asymptotic blind-commitment opening-inversion hardness step: if `Com.toCommitmentScheme` is
computationally hiding and computationally binding under `Com.keyDist` ([BonehShoup2023],
Section 8.12, Definition 8.8, p. 344), and `m₀` is a polynomial-time message schedule, then every
uniform strict-PPT opening inverter `I` has negligible success probability in
`blindComInversionWordGame Com m₀ I`. -/
theorem negligible_blindComInversionWordGame_of_hiding_binding
    (Com : WordOpeningCommitment)
    (hhide : Com.toCommitmentScheme.ComputationalHiding Com.keyDist)
    (hbind : Com.toCommitmentScheme.Binding Com.keyDist)
    {m₀ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (I : ℕ → List Bool → ProbComp (List Bool)) (hI : IsPPT encBits I) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (blindComInversionWordGame Com m₀ I n)) := by
  let m₁ : ℕ → List Bool := fun n => true :: m₀ n
  have hm₁ : ComputableInPolyTime m₁ encUnary encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hm₀
  have hne : ∀ n, m₀ n ≠ m₁ n := fun n h =>
    Nat.ne_of_lt (Nat.lt_succ_self (m₀ n).length)
      (by simpa only [m₁, List.length_cons] using congrArg List.length h)
  have hHide := hhide (blindComInvHidingAdvWord Com m₀ m₁ I)
    (isPPT_blindComInvHidingAdvWord Com hm₀ hm₁ hI)
  have hBind := hbind (blindComInvBindingAdvWord Com m₀ m₁ I)
    (isPPTOn_blindComInvBindingAdvWord Com hm₀ hm₁ hI)
  have hle := fun n => blindComInversionWordGame_succProbability_le Com m₀ m₁ I n (hne n)
  negligible using hle

/-! ### Shared word-level CRS presentation system and list combinator -/

/-- Framed encoding of `(n, ck, crs)` with unary security parameter `n`, commitment key `ck`,
and public proof-system reference string `crs`. -/
abbrev encSecWordPair : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Framed encoding of `(n, w₁, w₂, w₃, w₄)` with unary security parameter `n` and four bit-string
words (used for CRS-model presentation system calls `(n, ck, crs, stmt, wit/pf)` and
`(n, ck, crsSim, tdSim, stmt)`). -/
abbrev encSecWordQuad : ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- CRS-model word-level presentation proof system, decoupled from trapdoorless plain-model
simulators and aligned with `Cslib.Crypto.Protocols.WordCRSNIZK`. Honest setup `setup n` samples
`(crs, tdExt)` where `crs` is public and `tdExt` is a secret extraction trapdoor withheld from
adversaries and distinguishers; simulated setup `simSetup n` samples `(crsSim, tdSim)` where
`tdSim` is a secret simulation trapdoor passed only to `simulate` inside simulated worlds. -/
structure WordPresentationSystem where
  /-- Honest CRS setup sampling `(crs, tdExt)` (public reference string and secret extraction
  trapdoor). -/
  setup : ℕ → ProbComp (List Bool × List Bool)
  /-- Honest prover algorithm taking `(n, ck, crs, stmtWord, witWord)`. -/
  prove : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic verifier taking `(n, ck, crs, stmtWord, pf)`. -/
  verify : ℕ → List Bool → List Bool → List Bool → List Bool → Bool
  /-- Simulated CRS setup sampling `(crsSim, tdSim)` (simulated reference string and secret
  simulation trapdoor). -/
  simSetup : ℕ → ProbComp (List Bool × List Bool)
  /-- Trapdoored zero-knowledge simulator taking `(n, ck, crsSim, tdSim, stmtWord)`. -/
  simulate : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Honest CRS setup is uniform strict PPT. -/
  setup_ppt : IsPPTOn encUnary (encProd encBits encBits) setup
  /-- Honest proving is uniform strict PPT. -/
  prove_ppt : IsPPTOn encSecWordQuad encBits
    (fun ⟨n, ck, crs, stmtWord, witWord⟩ => prove n ck crs stmtWord witWord)
  /-- Verification is computable in plain polynomial time. -/
  verify_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, crs, stmtWord, pf⟩ => verify n ck crs stmtWord pf)
    encSecWordQuad encBool
  /-- Simulated CRS setup is uniform strict PPT. -/
  simSetup_ppt : IsPPTOn encUnary (encProd encBits encBits) simSetup
  /-- Trapdoored simulation is uniform strict PPT. -/
  simulate_ppt : IsPPTOn encSecWordQuad encBits
    (fun ⟨n, ck, crsSim, tdSim, stmtWord⟩ => simulate n ck crsSim tdSim stmtWord)

namespace WordPresentationSystem

attribute [program_certificate] setup_ppt prove_ppt verify_polyTime simSetup_ppt simulate_ppt

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.setup`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_setup_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn (encProd encBits encBits) (fun a => sys.setup (n a)) :=
  sys.setup_ppt.preprocess hn

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.simSetup`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_simSetup_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn (encProd encBits encBits) (fun a => sys.simSetup (n a)) :=
  sys.simSetup_ppt.preprocess hn

/-- Curried polynomial-time composition certificate for `WordPresentationSystem.verify`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_verify_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck crs stmtWord pf : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits)
    (hpf : ComputableInPolyTime pf encIn encBits) :
    ComputableInPolyTime (fun a => sys.verify (n a) (ck a) (crs a) (stmtWord a) (pf a))
      encIn encBool :=
  sys.verify_polyTime.comp (hn.prod (hck.prod (hcrs.prod (hstmt.prod hpf))))

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.prove`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_prove_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck crs stmtWord witWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits)
    (hwit : ComputableInPolyTime witWord encIn encBits) :
    IsPPTOn encIn encBits (fun a => sys.prove (n a) (ck a) (crs a) (stmtWord a) (witWord a)) :=
  sys.prove_ppt.preprocess (hn.prod (hck.prod (hcrs.prod (hstmt.prod hwit))))

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.simulate`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_simulate_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck crsSim tdSim stmtWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hcrs : ComputableInPolyTime crsSim encIn encBits)
    (htd : ComputableInPolyTime tdSim encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits) :
    IsPPTOn encIn encBits
      (fun a => sys.simulate (n a) (ck a) (crsSim a) (tdSim a) (stmtWord a)) :=
  sys.simulate_ppt.preprocess (hn.prod (hck.prod (hcrs.prod (htd.prod hstmt))))

/-- Public honest typed `PresentationSystem` view at `(n, ck, crs)` without any trapdoor.
`simProve` is a dummy placeholder (`fun _ => pure []`) so the simulation trapdoor `tdSim` never
enters public protocol slices; use `toSimPresentationSystem` for simulated worlds. -/
@[expose] def toPresentationSystem {Stmt Wit : Type} (sys : WordPresentationSystem)
    (encStmt : Stmt → List Bool) (encWit : Wit → List Bool)
    (rel : Stmt → Wit → Prop) (n : ℕ) (ck crs : List Bool) :
    PresentationSystem Stmt Wit (List Bool) where
  rel := rel
  prove stmt wit := sys.prove n ck crs (encStmt stmt) (encWit wit)
  verify stmt pf := sys.verify n ck crs (encStmt stmt) pf
  simProve _ := pure []

/-- Trapdoored typed `PresentationSystem` view at `(n, ck, crsSim, tdSim)` for simulated worlds
and simulation-extractability games, encapsulating `tdSim` inside `simProve` while adversaries
observe only `(n, ck, crsSim)`. -/
@[expose] def toSimPresentationSystem {Stmt Wit : Type} (sys : WordPresentationSystem)
    (encStmt : Stmt → List Bool) (encWit : Wit → List Bool)
    (rel : Stmt → Wit → Prop) (n : ℕ) (ck crsSim tdSim : List Bool) :
    PresentationSystem Stmt Wit (List Bool) where
  rel := rel
  prove stmt wit := sys.prove n ck crsSim (encStmt stmt) (encWit wit)
  verify stmt pf := sys.verify n ck crsSim (encStmt stmt) pf
  simProve stmt := sys.simulate n ck crsSim tdSim (encStmt stmt)

end WordPresentationSystem

private theorem filterMap_eq_flatMap {α β : Type} (f : α → Option β) (xs : List α) :
    xs.filterMap f = xs.flatMap fun a => (f a).elim [] (fun b => [b]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hfa : f a <;> simp [List.flatMap_cons, hfa, ih]

/-- `List.filterMap` with an input-dependent partial map is polynomial-time computable on framed
lists. -/
theorem computableInPolyTime_filterMapWithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encSilentOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  have hflat : ComputableInPolyTime
      (fun x => (list x).flatMap fun a => (f x a).elim [] (fun b => [b])) encIn (encList encB) :=
    ComputableInPolyTime.flatMapWithInput hlist (by realize_ppt)
  exact hflat.of_enc_eq fun x => congrArg (encList encB) (filterMap_eq_flatMap (f x) (list x))

/-! ### Positive and negative witnesses for CRS `WordPresentationSystem` -/

private noncomputable def toyTrapdoorCRSSys : WordPresentationSystem where
  setup _ := (fun b => ([b], [true])) <$> ProbComp.uniform Bool
  prove _ _ crs stmt wit := pure (if stmt == [true] && wit == [true] then true :: crs else [])
  verify _ _ crs stmt pf := (stmt == [true]) && (pf == true :: crs)
  simSetup _ := (fun b => ([b], [true])) <$> ProbComp.uniform Bool
  simulate _ _ crsSim tdSim stmt := pure (if stmt == [true] then tdSim ++ crsSim else [])
  setup_ppt := by realize_ppt
  prove_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  simSetup_ppt := by realize_ppt
  simulate_ppt := by realize_ppt

private example (n : ℕ) (ck : List Bool) :
    let rel : List Bool → List Bool → Prop := fun s w => s = [true] ∧ w = [true]
    let ext (crs tdExt stmt pf : List Bool) : Option (List Bool) :=
      if stmt == [true] && pf == tdExt ++ crs then some [true] else none
    (Prod.fst <$> toyTrapdoorCRSSys.setup n).eval =
      (Prod.fst <$> toyTrapdoorCRSSys.simSetup n).eval ∧
    (∀ crs tdExt, (crs, tdExt) ∈ (toyTrapdoorCRSSys.setup n).eval.support →
      (toyTrapdoorCRSSys.toPresentationSystem id id rel n ck crs).Complete ∧
      (∀ B, (multiExtractFailExperiment
        (toyTrapdoorCRSSys.toPresentationSystem id id rel n ck crs)
        (ext crs tdExt) B).succProbability = 0) ∧
      (multiExtractFailExperiment
        (toyTrapdoorCRSSys.toPresentationSystem id id rel n ck crs)
        (ext crs []) (pure [([true], true :: crs)])).succProbability = 1) := by
  intro rel ext
  refine ⟨rfl, fun crs tdExt hmem => ?_⟩
  simp only [toyTrapdoorCRSSys, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨b, -, rfl, rfl⟩
  refine ⟨fun s w ⟨hs, hw⟩ pf hpf => ?_, fun B =>
    multiExtractFailExperiment_succProbability_eq_zero_of_sound _ _ (fun s p hv => ?_) B,
    NNReal.eq ?_⟩
  · simp only [WordPresentationSystem.toPresentationSystem, toyTrapdoorCRSSys, id_eq, hs, hw,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hpf
    subst hpf
    simp only [WordPresentationSystem.toPresentationSystem, toyTrapdoorCRSSys, id_eq, hs,
      beq_self_eq_true, Bool.and_self]
  · simp only [WordPresentationSystem.toPresentationSystem, toyTrapdoorCRSSys, id_eq,
      Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨[true], by simp only [ext, hv.1, hv.2, List.singleton_append, beq_self_eq_true,
      Bool.and_self, ↓reduceIte], hv.1, rfl⟩
  · simp only [multiExtractFailExperiment, WordPresentationSystem.toPresentationSystem,
      toyTrapdoorCRSSys, ext, id_eq, Experiment.succProbability, Game.succProbability, pmf_norm,
      List.any_cons, List.any_nil, List.nil_append, beq_self_eq_true,
      show ([true, b] == [b]) = false from by cases b <;> rfl, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Bool.and_true, Bool.or_false, PMF.pure_apply_self, ENNReal.toNNReal_one,
      NNReal.coe_one]

private example (n : ℕ) (ck : List Bool) (b : Bool) :
    let rel : List Bool → List Bool → Prop := fun s w => s = [true] ∧ w = [true]
    let PSim := toyTrapdoorCRSSys.toSimPresentationSystem id id rel n ck [b] [true]
    let com : BlindCom (List Bool) (List Bool) (List Bool) := ⟨pure [], fun m _ => m⟩
    let mkWit : List (List Bool × List Bool) → Unit → Option (List Bool) :=
      fun l _ => l.head?.map Prod.fst
    let extBad : List Bool → List Bool → Option (List Bool) := fun _ _ => none
    let BReplay :
        ProbOracleComp (fun _ : List Bool => List Bool) (Option (List Bool × List Bool)) := do
      let pf ← ProbOracleComp.query [true]
      return some ([true], pf)
    let BFalse :
        ProbOracleComp (fun _ : List Bool => List Bool) (Option (List Bool × List Bool)) :=
      pure (some ([false], [true, b]))
    let BFresh :
        ProbOracleComp (fun _ : List Bool => List Bool) (Option (List Bool × List Bool)) :=
      pure (some ([true], [true, b]))
    (∀ D, secretOpeningZKAdvantage com PSim mkWit D = 0) ∧
    (simExtractFailExperiment PSim extBad BReplay).succProbability = 0 ∧
    (simExtractFailExperiment PSim extBad BFalse).succProbability = 0 ∧
    (simExtractFailExperiment PSim extBad BFresh).succProbability = 1 := by
  intro rel PSim com mkWit extBad BReplay BFalse BFresh
  refine ⟨fun D => secretOpeningZKAdvantage_eq_zero_of_eval_eq com PSim mkWit
    (fun s w ⟨hs, hw⟩ => by
      simp only [PSim, WordPresentationSystem.toSimPresentationSystem, toyTrapdoorCRSSys, id_eq, hs,
        hw, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.singleton_append]) D,
    NNReal.eq ?_, NNReal.eq ?_, NNReal.eq ?_⟩
  · simp only [simExtractFailExperiment, PSim, WordPresentationSystem.toSimPresentationSystem,
      toyTrapdoorCRSSys, id_eq, extBad, BReplay, Experiment.succProbability, Game.succProbability,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, pmf_norm, List.nil_append, List.map_cons, List.map_nil,
      List.mem_singleton, not_true_eq_false, decide_false, Bool.false_and, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero]
  · simp only [simExtractFailExperiment, PSim, WordPresentationSystem.toSimPresentationSystem,
      toyTrapdoorCRSSys, id_eq, extBad, BFalse, Experiment.succProbability, Game.succProbability,
      ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure]
    simp only [pmf_norm, show ([false] == [true]) = false from rfl, Bool.false_and,
      Bool.and_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero,
      NNReal.coe_zero]
  · simp only [simExtractFailExperiment, PSim, WordPresentationSystem.toSimPresentationSystem,
      toyTrapdoorCRSSys, id_eq, extBad, BFresh, Experiment.succProbability, Game.succProbability,
      ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure]
    simp only [pmf_norm, List.map_nil, List.not_mem_nil, not_false_eq_true,
      decide_true, beq_self_eq_true, Bool.and_self, Bool.and_true, PMF.pure_apply_self,
      ENNReal.toNNReal_one, NNReal.coe_one]

end Cslib.Crypto.AnonymousToken.MintPresent
