/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word-Level Helpers for Secure Messaging Protocols

Domain-separation tag embeddings (`threeTwoBitTags`), PRF-to-PRG slicing
(`prgFromPRF_threeTwoBitTags_split`), single-query and iterated 2-bit-labeled PRF
indistinguishability (`indistinguishable_singleQueryPRF`, `indistinguishable_twoBitPRF`,
`indistinguishable_iterate_twoBitPRF`), and shared concrete word-level KEM witnesses
(`idealWordKeyGen`, `idealWordEncaps`, `brokenStaticKeyGen`, `brokenStaticEncaps`) reused across
`DoubleRatchet`, `TreeKEM`, and `MLS`.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.threeTwoBitTags`: three pairwise distinct 2-bit domain tags
  (`[false, false]`, `[false, true]`, `[true, false]`).
* `Cslib.Crypto.Protocols.Messaging.idealWordKeyGen`,
  `Cslib.Crypto.Protocols.Messaging.idealWordEncaps`: idealized word-level KEM samplers for
  non-vacuity witnesses.
* `Cslib.Crypto.Protocols.Messaging.brokenStaticKeyGen`,
  `Cslib.Crypto.Protocols.Messaging.brokenStaticEncaps`: static zero-entropy word-level KEM
  samplers for negative attack witnesses.

## Main results

* `Cslib.Crypto.Protocols.Messaging.prgFromPRF_threeTwoBitTags_split`: slicing the 3-block output
  of `prgFromPRF` on `threeTwoBitTags`.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_singleQueryPRF`: evaluating a PRF at any
  polynomial-time family of `ctxLen n`-bit queries on a uniform `n`-bit seed is indistinguishable
  from uniform.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_twoBitPRF`: specialization of
  `indistinguishable_singleQueryPRF` to a fixed 2-bit domain tag.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_iterate_twoBitPRF`: iterating a fixed
  2-bit-labeled PRF `d` times on a uniform `n`-bit seed is indistinguishable from uniform.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Three pairwise distinct 2-bit domain-separation tags
(`[false, false]`, `[false, true]`, `[true, false]`). -/
@[expose] def threeTwoBitTags : Fin 3 ↪ BitString 2 where
  toFun
    | ⟨0, _⟩ => BitString.ofList 2 [false, false]
    | ⟨1, _⟩ => BitString.ofList 2 [false, true]
    | ⟨2, _⟩ => BitString.ofList 2 [true, false]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Slicing `prgFromPRF` on `threeTwoBitTags` recovers the three length-`n` tagged PRF outputs. -/
theorem prgFromPRF_threeTwoBitTags_split {kdf : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (kdf key query).length = key.length)
    {n : ℕ} {seed : List Bool} (hseed : seed.length = n) :
    let w := prgFromPRF kdf (fun _ => 3) (fun _ => 2) (fun _ => threeTwoBitTags) seed
    w.take n = kdf seed [false, false] ∧
    (w.drop n).take n = kdf seed [false, true] ∧
    (w.drop n).drop n = kdf seed [true, false] := by
  have h0 : (kdf seed [false, false]).length = n := by
    simpa [hseed] using hlen seed [false, false] rfl
  have h1 : (kdf seed [false, true]).length = n := by
    simpa [hseed] using hlen seed [false, true] rfl
  have hw : prgFromPRF kdf (fun _ => 3) (fun _ => 2) (fun _ => threeTwoBitTags) seed =
      kdf seed [false, false] ++ (kdf seed [false, true] ++ kdf seed [true, false]) := by
    simp [prgFromPRF, threeTwoBitTags, List.ofFn_succ, BitString.ofList]
  exact ⟨by rw [hw, List.take_left' h0], by rw [hw, List.drop_left' h0, List.take_left' h1],
    by rw [hw, List.drop_left' h0, List.drop_left' h1]⟩

private def singleQueryTag {ctxLen : ℕ} (q : List Bool) : Fin 1 ↪ BitString ctxLen where
  toFun _ := BitString.ofList ctxLen q
  inj' := fun a b _ => Subsingleton.elim a b

/-- Evaluating a PRF at any polynomial-time family of `ctxLen n`-bit queries `q n` on a uniform
`n`-bit seed produces an output indistinguishable from `BitString.uniformList n` against all
`IsPPT encBool` distinguishers. -/
theorem indistinguishable_singleQueryPRF {kdf : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {q : ℕ → List Bool}
    (hkdf : PseudorandomFunctionOver ctxLen id kdf)
    (hqPoly : ComputableInPolyTime q encUnary encBits)
    (hqLen : ∀ n, (q n).length = ctxLen n) :
    Game.Indistinguishable
      (fun A n => distinguishingGame (generatorEnsemble (fun s => kdf s (q n)) n) (A n))
      (fun A n => distinguishingGame (BitString.uniformList n) (A n))
      (IsPPT encBool) := by
  have hxPoly : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 1 =>
        List.ofFn (singleQueryTag (ctxLen := ctxLen n) (q n) i))
      encUnary (encList encBits) := by
    have heq : (fun n => List.ofFn fun i : Fin 1 =>
        List.ofFn (singleQueryTag (ctxLen := ctxLen n) (q n) i)) = fun n => [q n] := by
      funext n
      rw [List.ofFn_succ, List.ofFn_zero]
      exact congrArg (· :: []) (BitString.ofFn_ofList (hqLen n))
    rw [heq]
    realize_ppt
  have hprg := indistinguishable_prgFromPRF hkdf (fun n => singleQueryTag (q n))
    hxPoly ComputableInPolyTime.id'
  intro A hA
  refine (hprg A hA).congr fun n => ?_
  have hgen : generatorEnsemble (prgFromPRF kdf (fun _ => 1) ctxLen
      (fun k => singleQueryTag (q k))) n = generatorEnsemble (fun s => kdf s (q n)) n := by
    simp only [generatorEnsemble, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
    have hval : prgFromPRF kdf (fun _ => 1) ctxLen (fun k => singleQueryTag (q k)) s =
        kdf s (q n) := by
      rw [prgFromPRF, hlen, List.ofFn_succ, List.ofFn_zero]
      have htag : List.ofFn (singleQueryTag (ctxLen := ctxLen n) (q n) 0) = q n :=
        BitString.ofFn_ofList (hqLen n)
      simp [htag]
    simp [hval]
  simp only [id_eq, one_mul, hgen]

/-- Evaluating a single 2-bit-labeled PRF `kdf · [b₀, b₁]` on a uniform `n`-bit seed produces an
output indistinguishable from `BitString.uniformList n` against all `IsPPT encBool`
distinguishers. -/
theorem indistinguishable_twoBitPRF {kdf : List Bool → List Bool → List Bool}
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf) (b₀ b₁ : Bool) :
    Game.Indistinguishable
      (fun A n => distinguishingGame
        (generatorEnsemble (fun s => kdf s [b₀, b₁]) n) (A n))
      (fun A n => distinguishingGame (BitString.uniformList n) (A n))
      (IsPPT encBool) :=
  indistinguishable_singleQueryPRF hkdf (ComputableInPolyTime.const _) (fun _ => rfl)

private def stepTwoBitPost (kdf : List Bool → List Bool → List Bool) (b₀ b₁ : Bool)
    (A : Distinguisher) : Distinguisher := fun n y => A n (kdf y [b₀, b₁])

private theorem isPPT_stepTwoBitPost {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits) (b₀ b₁ : Bool) {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (stepTwoBitPost kdf b₀ b₁ A) := by
  realize_ppt [stepTwoBitPost]

/-- Iterating a fixed 2-bit-labeled PRF step `x ↦ kdf x [b₀, b₁]` `d` times from a uniform `n`-bit
seed produces a distribution indistinguishable from `BitString.uniformList n` against all
`IsPPT encBool` distinguishers. -/
theorem indistinguishable_iterate_twoBitPRF {kdf : List Bool → List Bool → List Bool}
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf) (b₀ b₁ : Bool) (d : ℕ) :
    Game.Indistinguishable
      (fun A n => distinguishingGame
        (generatorEnsemble (fun s => (fun x => kdf x [b₀, b₁])^[d] s) n) (A n))
      (fun A n => distinguishingGame (BitString.uniformList n) (A n))
      (IsPPT encBool) := by
  induction d with
  | zero =>
    intro A _
    refine negligible_zero.congr fun n => ?_
    have hgen : generatorEnsemble (fun s => (fun x => kdf x [b₀, b₁])^[0] s) n =
        BitString.uniformList n := by
      simp only [Function.iterate_zero, id_eq, generatorEnsemble]
      exact PMF.map_id _
    dsimp only
    rw [hgen, Game.advantage_self]
  | succ d ih =>
    have hhop : Game.Indistinguishable
        (fun A n => distinguishingGame
          (generatorEnsemble (fun s => (fun x => kdf x [b₀, b₁])^[d + 1] s) n) (A n))
        (fun A n => distinguishingGame
          (generatorEnsemble (fun s => kdf s [b₀, b₁]) n) (A n))
        (IsPPT encBool) := fun A hA =>
      (ih (stepTwoBitPost kdf b₀ b₁ A)
        (isPPT_stepTwoBitPost hkdf.polyTime b₀ b₁ hA)).congr fun n => by
        have hL : distinguishingGame
            (generatorEnsemble (fun s => (fun x => kdf x [b₀, b₁])^[d] s) n)
            (stepTwoBitPost kdf b₀ b₁ A n) =
            distinguishingGame
              (generatorEnsemble (fun s => (fun x => kdf x [b₀, b₁])^[d + 1] s) n) (A n) := by
          simp only [distinguishingGame_eq_bind, generatorEnsemble, stepTwoBitPost,
            PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, Function.iterate_succ_apply']
        have hR : distinguishingGame (BitString.uniformList n) (stepTwoBitPost kdf b₀ b₁ A n) =
            distinguishingGame (generatorEnsemble (fun s => kdf s [b₀, b₁]) n) (A n) := by
          simp only [distinguishingGame_eq_bind, generatorEnsemble, stepTwoBitPost,
            PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
        dsimp only
        rw [hL, hR]
    exact hhop.trans (indistinguishable_twoBitPRF hkdf b₀ b₁)

/-- Idealized word-level KEM key generation sampling two independent uniform `n`-bit words. -/
@[expose] noncomputable def idealWordKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) :=
  do return (← BitString.sampleList n, ← BitString.sampleList n)

/-- Idealized word-level KEM encapsulation sampling an independent uniform `n`-bit key and
ciphertext. -/
@[expose] noncomputable def idealWordEncaps (n : ℕ) (_pk : List Bool) :
    ProbComp (List Bool × List Bool) :=
  do return (← BitString.sampleList n, ← BitString.sampleList n)

/-- Broken static word-level KEM key generation outputting empty keys. -/
@[expose] def brokenStaticKeyGen (_n : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

/-- Broken static word-level KEM encapsulation outputting the all-zero `n`-bit shared key. -/
@[expose] def brokenStaticEncaps (n : ℕ) (_pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure (List.replicate n false, [])

end Cslib.Crypto.Protocols.Messaging
