/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word-Level Helpers for Secure Messaging Protocols

Domain-separation tag embeddings (`pairCtxTags`, `threeTwoBitTags`), PRF-to-PRG slicing
(`prgFromPRF_pairCtxTags_split`, `prgFromPRF_threeTwoBitTags_split`), single-query and iterated
2-bit-labeled PRF indistinguishability (`indistinguishable_singleQueryPRF`,
`indistinguishable_twoBitPRF`, `indistinguishable_iterate_twoBitPRF`), randomized-input
single-query PRF extraction reductions (`singleQueryPRFOracleDistinguisher`,
`isOraclePPT_singleQueryPRFOracleDistinguisher`, `negligible_singleQueryExtractPRF_of_badLen`,
`negligible_singleQueryExtractPRF`), and shared concrete word-level KEM witnesses
(`idealWordKeyGen`, `idealWordEncaps`, `brokenStaticKeyGen`, `brokenStaticEncaps`) reused across
`DoubleRatchet`, `TreeKEM`, and `MLS`.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.pairCtxTags`,
  `Cslib.Crypto.Protocols.Messaging.threeTwoBitTags`: pairwise distinct 2-context and three-tag
  2-bit domain-separation embeddings.
* `Cslib.Crypto.Protocols.Messaging.encSingleQueryPostInput`,
  `Cslib.Crypto.Protocols.Messaging.singleQueryPRFOracleDistinguisher`: postprocessor input
  encoding and generic single-query oracle-PPT PRF reduction for randomized `n`-bit queries.
* `Cslib.Crypto.Protocols.Messaging.idealWordKeyGen`,
  `Cslib.Crypto.Protocols.Messaging.idealWordEncaps`: idealized word-level KEM samplers for
  non-vacuity witnesses.
* `Cslib.Crypto.Protocols.Messaging.brokenStaticKeyGen`,
  `Cslib.Crypto.Protocols.Messaging.brokenStaticEncaps`: static zero-entropy word-level KEM
  samplers for negative attack witnesses.

## Main results

* `Cslib.Crypto.Protocols.Messaging.pairCtxTags_zero`,
  `Cslib.Crypto.Protocols.Messaging.pairCtxTags_one`,
  `Cslib.Crypto.Protocols.Messaging.prgFromPRF_pairCtxTags_split`,
  `Cslib.Crypto.Protocols.Messaging.prgFromPRF_threeTwoBitTags_split`: projection and slicing
  lemmas for 2-block and 3-block `prgFromPRF` outputs.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_singleQueryPRF`: evaluating a PRF at any
  polynomial-time family of `ctxLen n`-bit queries on a uniform `n`-bit seed is indistinguishable
  from uniform.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_twoBitPRF`: specialization of
  `indistinguishable_singleQueryPRF` to a fixed 2-bit domain tag.
* `Cslib.Crypto.Protocols.Messaging.indistinguishable_iterate_twoBitPRF`: iterating a fixed
  2-bit-labeled PRF `d` times on a uniform `n`-bit seed is indistinguishable from uniform.
* `Cslib.Crypto.Protocols.Messaging.polyTime_of_swapPRF`,
  `Cslib.Crypto.Protocols.Messaging.isOraclePPT_singleQueryPRFOracleDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.negligible_singleQueryExtractPRF_of_badLen`,
  `Cslib.Crypto.Protocols.Messaging.negligible_singleQueryExtractPRF`: certified oracle-PPT
  single-query randomized-input extraction PRF hops reused across `DoubleRatchet` and `MLS`.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Two pairwise distinct `ctxLen`-bit domain-separation tags `ctx₁ ≠ ctx₂`. -/
@[expose] def pairCtxTags {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    Fin 2 ↪ BitString ctxLen where
  toFun
    | ⟨0, _⟩ => BitString.ofList ctxLen ctx₁
    | ⟨1, _⟩ => BitString.ofList ctxLen ctx₂
  inj' := by
    intro a b h
    have hneBit : BitString.ofList ctxLen ctx₁ ≠ BitString.ofList ctxLen ctx₂ := fun heq =>
      hne (by rw [← BitString.ofFn_ofList h1, ← BitString.ofFn_ofList h2, heq])
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hneBit
    · exact absurd h.symm hneBit
    · rfl

/-- Index `0` of `pairCtxTags` is `BitString.ofList ctxLen ctx₁`. -/
@[simp]
theorem pairCtxTags_zero {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    pairCtxTags ctx₁ ctx₂ h1 h2 hne 0 = BitString.ofList ctxLen ctx₁ := rfl

/-- Index `1` of `pairCtxTags` is `BitString.ofList ctxLen ctx₂`. -/
@[simp]
theorem pairCtxTags_one {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    pairCtxTags ctx₁ ctx₂ h1 h2 hne 1 = BitString.ofList ctxLen ctx₂ := rfl

/-- Slicing `prgFromPRF` on a 2-tag `pairCtxTags` family recovers the two length-`n` tagged PRF
outputs. -/
theorem prgFromPRF_pairCtxTags_split {kdf : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctx₁ ctx₂ : ℕ → List Bool}
    (hlen : ∀ key query, query.length = ctxLen key.length → (kdf key query).length = key.length)
    (h1 : ∀ k, (ctx₁ k).length = ctxLen k) (h2 : ∀ k, (ctx₂ k).length = ctxLen k)
    (hne : ∀ k, ctx₁ k ≠ ctx₂ k) {n : ℕ} {seed : List Bool} (hseed : seed.length = n) :
    let w := prgFromPRF kdf (fun _ => 2) ctxLen
      (fun k => pairCtxTags (ctx₁ k) (ctx₂ k) (h1 k) (h2 k) (hne k)) seed
    w.take n = kdf seed (ctx₁ n) ∧ w.drop n = kdf seed (ctx₂ n) := by
  have h0 : (kdf seed (ctx₁ n)).length = n := by
    simpa only [hseed] using hlen seed (ctx₁ n) (hseed ▸ h1 n)
  have hw : prgFromPRF kdf (fun _ => 2) ctxLen
      (fun k => pairCtxTags (ctx₁ k) (ctx₂ k) (h1 k) (h2 k) (hne k)) seed =
      kdf seed (ctx₁ n) ++ kdf seed (ctx₂ n) := by
    rw [prgFromPRF, hseed, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
      pairCtxTags_zero, pairCtxTags_one, BitString.ofFn_ofList (h1 n), BitString.ofFn_ofList (h2 n)]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact ⟨by rw [hw, List.take_left' h0], by rw [hw, List.drop_left' h0]⟩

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

/-- Single-query oracle reduction for a length-preserving PRF: samples `(aux, q) ← sampleQ n`,
queries the PRF oracle once at `q` (capping the reply to `n` bits), and evaluates `post n aux y`. -/
@[expose] def singleQueryPRFOracleDistinguisher {Aux : Type}
    (sampleQ : ℕ → ProbComp (Aux × List Bool))
    (post : ℕ → Aux → List Bool → ProbComp Bool) : OracleDistinguisher :=
  fun n _ => do
    let p ← ProbOracleComp.sample (sampleQ n)
    let y ← List.take n <$> ProbOracleComp.query ((), p.2)
    ProbOracleComp.sample (post n p.1 y)

/-- Encoding of a single-query extraction postprocessor's input `(1ⁿ, (aux, y))`. -/
abbrev encSingleQueryPostInput {Aux : Type} (encAux : Aux ↪ List Bool) :
    ℕ × Aux × List Bool ↪ List Bool :=
  encProd encUnary (encProd encAux encBits)

/-- `singleQueryPRFOracleDistinguisher` is uniform strict oracle PPT whenever `sampleQ` and `post`
are uniform strict PPT over `encAux`. -/
theorem isOraclePPT_singleQueryPRFOracleDistinguisher {Aux : Type} (encAux : Aux ↪ List Bool)
    {sampleQ : ℕ → ProbComp (Aux × List Bool)} {post : ℕ → Aux → List Bool → ProbComp Bool}
    (hSample : IsPPTOn encUnary (encProd encAux encBits) sampleQ)
    (hPost : IsPPTOn (encSingleQueryPostInput encAux) encBool
      (fun p => post p.1 p.2.1 p.2.2)) :
    IsOraclePPT encBool (singleQueryPRFOracleDistinguisher sampleQ post) := by
  realize_ppt [singleQueryPRFOracleDistinguisher]

/-- Replacing a length-preserving PRF `F` evaluated on a fresh uniform `n`-bit key and a sampled
query `q` whose probability of having length `≠ n` is negligible with an independent uniform
`n`-bit string has negligible distinguishing advantage against any uniform strict PPT
postprocessor. -/
theorem negligible_singleQueryExtractPRF_of_badLen {Aux : Type} (encAux : Aux ↪ List Bool)
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F)
    {sampleQ : ℕ → ProbComp (Aux × List Bool)} {post : ℕ → Aux → List Bool → ProbComp Bool}
    (hSample : IsPPTOn encUnary (encProd encAux encBits) sampleQ)
    (hPost : IsPPTOn (encSingleQueryPostInput encAux) encBool
      (fun p => post p.1 p.2.1 p.2.2))
    (hBadLen : Negligible fun n =>
      Game.succProbability ((ProbComp.eval (sampleQ n)).bind fun p =>
        PMF.pure (decide (p.2.length ≠ n)))) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (do
          let p ← sampleQ n
          let k ← BitString.sampleList n
          post n p.1 (F k p.2)))
        (ProbComp.eval (do
          let p ← sampleQ n
          let y ← BitString.sampleList n
          post n p.1 y)) := by
  have hprf := hF.secure (singleQueryPRFOracleDistinguisher sampleQ post)
    (isOraclePPT_singleQueryPRFOracleDistinguisher encAux hSample hPost)
  refine negligible_of_le ((hBadLen.add hprf).add hBadLen) fun n => ?_
  have hReal : Game.advantage
      (ProbComp.eval (do let p ← sampleQ n; let k ← BitString.sampleList n; post n p.1 (F k p.2)))
      (ProbComp.eval (prfRealGame id F (singleQueryPRFOracleDistinguisher sampleQ post) n)) ≤
      Game.succProbability ((ProbComp.eval (sampleQ n)).bind fun p =>
        PMF.pure (decide (p.2.length ≠ n))) := by
    simp only [prfRealGame, singleQueryPRFOracleDistinguisher, id_eq, runWith_norm, pmf_norm,
      BitString.eval_sampleList]
    rw [PMF.bind_comm (BitString.uniformList n)]
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun p => ?_
    by_cases hq : p.2.length = n
    · have heq : ((BitString.uniformList n).bind fun k => ProbComp.eval (post n p.1 (F k p.2))) =
          ((BitString.uniformList n).bind fun k =>
            ProbComp.eval (post n p.1 ((prfOracle F n k p.2).take n))) :=
        Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by
          have hkLen := BitString.length_of_mem_support_uniformList hk
          have hout : (F k p.2).length = n := by
            simpa only [hkLen, id_eq] using hF.length_eq k p.2 (hq.trans hkLen.symm)
          simp only [prfOracle, hq, ↓reduceIte, List.take_of_length_le hout.le]
      rw [heq]
      exact ⟨le_self_add, le_self_add⟩
    · simp only [ne_eq, hq, not_false_eq_true, decide_true, PMF.pure_apply_self]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  have hIdeal : Game.advantage
      (ProbComp.eval (prfIdealGame id id (singleQueryPRFOracleDistinguisher sampleQ post) n))
      (ProbComp.eval (do let p ← sampleQ n; let y ← BitString.sampleList n; post n p.1 y)) ≤
      Game.succProbability ((ProbComp.eval (sampleQ n)).bind fun p =>
        PMF.pure (decide (p.2.length ≠ n))) := by
    simp only [prfIdealGame, singleQueryPRFOracleDistinguisher, id_eq, ProbComp.eval_uniform,
      runWith_norm, pmf_norm, BitString.eval_sampleList]
    rw [PMF.bind_comm (PMF.uniformOfFintype _)]
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun p => ?_
    by_cases hq : p.2.length = n
    · have htake (t : BitString n → BitString n) :
          (randomFunctionOracle n t p.2).take n = randomFunctionOracle n t p.2 := by
        simp only [randomFunctionOracle, hq, ↓reduceIte,
          List.take_of_length_le (by simp only [List.length_ofFn, le_rfl] :
            (List.ofFn (_ : BitString n)).length ≤ n)]
      have heq :
          ((PMF.uniformOfFintype (BitString n → BitString n)).bind fun t =>
            ProbComp.eval (post n p.1 ((randomFunctionOracle n t p.2).take n))) =
          ((BitString.uniformList n).bind fun y => ProbComp.eval (post n p.1 y)) := by
        simp_rw [htake]
        simp only [randomFunctionOracle, hq, ↓reduceIte, BitString.uniformList, PMF.bind_map]
        exact PRF.eval_ideal_one (BitString.ofList n p.2) (fun v => post n p.1 (List.ofFn v))
      rw [heq]
      exact ⟨le_self_add, le_self_add⟩
    · simp only [ne_eq, hq, not_false_eq_true, decide_true, PMF.pure_apply_self]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  exact (Game.advantage_triangle _ _ _).trans <|
    add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add hReal le_rfl)) hIdeal

/-- Replacing a length-preserving PRF `F` evaluated on a fresh uniform `n`-bit key and a sampled
`n`-bit query `q` with an independent uniform `n`-bit string has negligible distinguishing
advantage against any uniform strict PPT postprocessor. -/
theorem negligible_singleQueryExtractPRF {Aux : Type} (encAux : Aux ↪ List Bool)
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F)
    {sampleQ : ℕ → ProbComp (Aux × List Bool)} {post : ℕ → Aux → List Bool → ProbComp Bool}
    (hSample : IsPPTOn encUnary (encProd encAux encBits) sampleQ)
    (hPost : IsPPTOn (encSingleQueryPostInput encAux) encBool
      (fun p => post p.1 p.2.1 p.2.2))
    (hQLen : ∀ n, ∀ p ∈ (ProbComp.eval (sampleQ n)).support, p.2.length = n) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (do
          let p ← sampleQ n
          let k ← BitString.sampleList n
          post n p.1 (F k p.2)))
        (ProbComp.eval (do
          let p ← sampleQ n
          let y ← BitString.sampleList n
          post n p.1 y)) :=
  negligible_singleQueryExtractPRF_of_badLen encAux hF hSample hPost <|
    negligible_zero.congr fun n => by
      have hfalse : ((ProbComp.eval (sampleQ n)).bind fun p =>
          PMF.pure (decide (p.2.length ≠ n))) = PMF.pure false :=
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun p hp => by
          simp [hQLen n p hp]).trans (PMF.bind_const _ _)
      rw [hfalse]
      simp [Game.succProbability]

/-- Polynomial-time computability of `Function.swap F` transfers to the unswapped argument
order. -/
theorem polyTime_of_swapPRF {F : List Bool → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => Function.swap F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits :=
  hF.comp
    (show ComputableInPolyTime (fun p : List Bool × List Bool => (p.2, p.1))
      (encProd encBits encBits) (encProd encBits encBits) by realize_ppt)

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
