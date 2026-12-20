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
* `Cslib.Crypto.AnonymousToken.MintPresent.WordPresentationSystem`: word-level presentation proof
  system extending `Unlinkability.WordProverSystem` with a polynomial-time verifier.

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
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment WordProverSystem
  encSecWordTriple)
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

/-! ### Shared word-level presentation system and list combinator -/

/-- Word-level presentation proof system extending `Unlinkability.WordProverSystem` with a
deterministic polynomial-time verifier `verify n ck stmtWord pf`. -/
structure WordPresentationSystem extends WordProverSystem where
  /-- Deterministic verifier taking `(n, ck, stmtWord, pf)`. -/
  verify : ℕ → List Bool → List Bool → List Bool → Bool
  /-- Verification is computable in plain polynomial time. -/
  verify_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, stmtWord, pf⟩ => verify n ck stmtWord pf)
    encSecWordTriple encBool

namespace WordPresentationSystem

attribute [program_certificate] verify_polyTime

/-- Curried polynomial-time composition certificate for `WordPresentationSystem.verify`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_verify_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck stmtWord pf : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits)
    (hpf : ComputableInPolyTime pf encIn encBits) :
    ComputableInPolyTime (fun a => sys.verify (n a) (ck a) (stmtWord a) (pf a)) encIn encBool :=
  sys.verify_polyTime.comp (hn.prod (hck.prod (hstmt.prod hpf)))

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.prove`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_prove_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck stmtWord witWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits)
    (hwit : ComputableInPolyTime witWord encIn encBits) :
    IsPPTOn encIn encBits (fun a => sys.prove (n a) (ck a) (stmtWord a) (witWord a)) :=
  sys.prove_ppt.preprocess (hn.prod (hck.prod (hstmt.prod hwit)))

/-- Curried uniform strict-PPT certificate for `WordPresentationSystem.simulate`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_simulate_comp (sys : WordPresentationSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck stmtWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmtWord encIn encBits) :
    IsPPTOn encIn encBits (fun a => sys.simulate (n a) (ck a) (stmtWord a)) :=
  sys.simulate_ppt.preprocess (hn.prod (hck.prod hstmt))

/-- Typed `PresentationSystem` view at `(n, ck)` using explicit statement/witness encoders and
target relation `rel`. -/
@[expose] def toPresentationSystem {Stmt Wit : Type} (sys : WordPresentationSystem)
    (encStmt : Stmt → List Bool) (encWit : Wit → List Bool)
    (rel : Stmt → Wit → Prop) (n : ℕ) (ck : List Bool) :
    PresentationSystem Stmt Wit (List Bool) where
  rel := rel
  prove stmt wit := sys.prove n ck (encStmt stmt) (encWit wit)
  verify stmt pf := sys.verify n ck (encStmt stmt) pf
  simProve stmt := sys.simulate n ck (encStmt stmt)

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

end Cslib.Crypto.AnonymousToken.MintPresent
