/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.PRF.ToPRG
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Pseudorandom generator from a word-level pseudorandom function

Evaluating a word-level keyed family `family` at `ℓ n` distinct `inLen n`-bit points
`x n : Fin (ℓ n) ↪ BitString (inLen n)` and concatenating the resulting `outLen n`-bit outputs
gives `prgFromPRF family ℓ inLen x` of length `ℓ n * outLen n` ([BonehShoup2023], §4.4.4,
Theorem 4.8, p. 138).

The word reduction `prgFromPRFReduction ℓ inLen outLen x A` wraps `PRF.prgReduction`, so
certifying it via `isOraclePPT_prgFromPRFReduction` also certifies `PRF.prgReduction`. Theorem
`PseudorandomFunctionOver.toPRG` uses `PseudorandomFunctionOver` rather than the fixed-width
`PseudorandomFunction` (`inLen = outLen = id`), because `ℓ 0 * outLen 0 = 0` cannot strictly expand
at seed length `0`.

For a fixed-width `PseudorandomFunction` (`inLen = outLen = id`), `prfTwoBlockPRG` handles the
`n = 0` boundary by returning the single-bit pad `[false]` on the empty seed `[]` and concatenating
`family k 0ⁿ ++ family k 1ⁿ` on every nonempty seed `k` of length `n ≥ 1`, achieving exact output
length `max 1 (2 * n)` (both strict expansion `n < max 1 (2 * n)` and length doubling
`2 * n ≤ max 1 (2 * n)` at every `n`). Its explicit two-query reduction `prfTwoBlockReduction` is
uniformly strict oracle PPT (`isOraclePPT_prfTwoBlockReduction`) and matches the PRG and PRF games
exactly at every `n ≥ 1` (`advantage_prfTwoBlockPRG_eq`), yielding
`PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG` and
`PseudorandomFunction.exists_pseudorandomGenerator`.

## Main definitions

* `Cslib.Crypto.prgFromPRF`: word generator obtained by evaluating `family` at `x`.
* `Cslib.Crypto.prgFromPRFReduction`: word PRF distinguisher wrapping `PRF.prgReduction`.
* `Cslib.Crypto.prgFromPRFReductionPrefix`: word-level oracle prefix querying `x n` and
  concatenating padded `outLen n`-bit replies.
* `Cslib.Crypto.prfTwoBlockPRG`: two-block length-doubling generator built from a fixed-width
  keyed family, padding `n = 0` to `[false]` for output length `max 1 (2 * n)`.
* `Cslib.Crypto.prfTwoBlockReduction`: explicit two-query oracle reduction from a PRG distinguisher
  to a fixed-width PRF distinguisher.

## Main results

* `Cslib.Crypto.computableInPolyTime_prgFromPRF`: `prgFromPRF` is deterministic polynomial time.
* `Cslib.Crypto.prgFromPRFReduction_eq_bind`: word-level bind unfolding of `prgFromPRFReduction`
  through `prgFromPRFReductionPrefix`.
* `Cslib.Crypto.isOraclePPTOn_prgFromPRFReductionPrefix`,
  `Cslib.Crypto.length_mem_runWith_prgFromPRFReductionPrefix`: polynomial-time oracle
  realization and exact reply-length invariant of `prgFromPRFReductionPrefix`.
* `Cslib.Crypto.isOraclePPT_prgFromPRFReduction`: `prgFromPRFReduction` is uniform strict
  oracle PPT.
* `Cslib.Crypto.advantage_prgFromPRF_eq`: PRG advantage of `A` equals PRF advantage of
  `prgFromPRFReduction`.
* `Cslib.Crypto.indistinguishable_prgFromPRF`: computational indistinguishability without
  strict expansion.
* `Cslib.Crypto.PseudorandomFunctionOver.toPRG`: Boneh–Shoup Theorem 4.8 as a
  `PseudorandomGenerator`.
* `Cslib.Crypto.length_prfTwoBlockPRG`, `Cslib.Crypto.computableInPolyTime_prfTwoBlockPRG`:
  output-length and polynomial-time evaluation certificates for `prfTwoBlockPRG`.
* `Cslib.Crypto.isOraclePPT_prfTwoBlockReduction`, `Cslib.Crypto.advantage_prfTwoBlockPRG_eq`:
  uniform strict oracle-PPT certificate and exact advantage identity (`n ≥ 1`) for
  `prfTwoBlockReduction`.
* `Cslib.Crypto.PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG`,
  `Cslib.Crypto.PseudorandomFunction.exists_pseudorandomGenerator`: every fixed-width uniform
  `PseudorandomFunction` yields a length-doubling `PseudorandomGenerator` (`n ↦ max 1 (2 * n)`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §4.4.4 (Theorem 4.8, p. 138).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

section Construction

/-- Evaluate `family` on a `seed` at the `ℓ seed.length` distinct `inLen seed.length`-bit domain
points `x seed.length 0, ..., x seed.length (ℓ seed.length - 1)` and concatenate the replies
([BonehShoup2023], §4.4.4, p. 138). -/
@[expose] def prgFromPRF (family : List Bool → List Bool → List Bool)
    (ℓ inLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    List Bool :=
  ((List.ofFn fun i : Fin (ℓ seed.length) => List.ofFn (x seed.length i)).map
    (family seed)).flatten

/-- On a seed of length `n`, `prgFromPRF` outputs `ℓ n * outLen n` bits whenever `family`
produces `outLen n`-bit replies on valid `inLen n`-bit queries. -/
theorem length_prgFromPRF {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    (prgFromPRF family ℓ inLen x seed).length = ℓ seed.length * outLen seed.length := by
  simp [prgFromPRF, Function.comp_def, List.map_ofFn, hlength seed _ List.length_ofFn]

/-- `prgFromPRF` is deterministic polynomial time when `family` and the point list are. -/
theorem computableInPolyTime_prgFromPRF
    {family : List Bool → List Bool → List Bool} {ℓ inLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits)) :
    ComputableInPolyTime (prgFromPRF family ℓ inLen x) encBits encBits :=
  ComputableInPolyTime.bitsFlatten
    (ComputableInPolyTime.mapWithInput (hx.comp ComputableInPolyTime.length_bits) hfamily)

end Construction

section Reduction

/-- Word-level PRF reduction wrapping the finite reduction `PRF.prgReduction`: queries the function
oracle at `x n 0, ..., x n (ℓ n - 1)`, truncating/padding each reply to `outLen n` bits via
`BitString.ofList (outLen n)`, concatenates the replies, and passes them to `A n`. -/
@[expose] def prgFromPRFReduction (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) : OracleDistinguisher :=
  fun n _ =>
    ProbOracleComp.simulate
      (fun q : BitString (inLen n) =>
        BitString.ofList (outLen n) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), List.ofFn q))
      (PRF.prgReduction (x n) fun y =>
        A n (List.ofFn fun i => List.ofFn (y i)).flatten)

/-- Word-level oracle prefix of `prgFromPRFReduction`: queries the function oracle at
`x p.1 0, ..., x p.1 (ℓ p.1 - 1)`, truncates/pads each reply to `outLen p.1` bits, and pairs `p.1`
with their concatenation. -/
def prgFromPRFReductionPrefix (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) :
    ℕ × List Bool → FunctionOracleComp Unit (ℕ × List Bool) := fun p => do
  let replies ← (List.ofFn fun i : Fin (ℓ p.1) => List.ofFn (x p.1 i)).mapM fun q =>
    List.take (outLen p.1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  pure (p.1, replies.flatMap fun r => (r ++ List.replicate (outLen p.1) false).take (outLen p.1))

/-- Word-level unfolding of `prgFromPRFReduction` as `prgFromPRFReductionPrefix` followed by
sampling `A`. -/
theorem prgFromPRFReduction_eq_bind (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) (aux : List Bool) :
    prgFromPRFReduction ℓ inLen outLen x A n aux =
      (do
        let p ← prgFromPRFReductionPrefix ℓ inLen outLen x (n, aux)
        ProbOracleComp.sample (A p.1 p.2)) := by
  have hflat (y : Fin (ℓ n) → BitString (outLen n)) :
      (List.ofFn fun i => List.ofFn (y i)).flatten = (List.ofFn y).flatMap List.ofFn := by
    rw [List.flatMap, List.map_ofFn]; rfl
  have hreplies : ((List.finRange (ℓ n)).mapM fun i => BitString.ofList (outLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.ofFn (x n i))) =
      List.map (BitString.ofList (outLen n)) <$> (List.finRange (ℓ n)).mapM fun i =>
        List.take (outLen n) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.ofFn (x n i)) := by
    rw [List.map_mapM]
    congr 1 with i
    simp only [Functor.map_map, BitString.ofList_take]
  simp only [prgFromPRFReductionPrefix, prgFromPRFReduction, PRF.prgReduction, PRF.queryPoints,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pi, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_sample, hflat, bind_assoc, pure_bind]
  rw [← bind_map_left List.ofFn _ fun ys => ProbOracleComp.sample (A n (ys.flatMap List.ofFn)),
    OracleComp.map_ofFn_pi, hreplies, bind_map_left, List.ofFn_eq_map, List.mapM_map]
  simp only [List.flatMap_map, BitString.ofFn_ofList_eq_take, Function.comp_def]

private theorem length_mem_runWith_mapM_queryTake {α State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (xs : List α) (f : α → FunctionOracleComp Unit (List Bool))
    (s s' : State) (ys : List (List Bool))
    (h : (ys, s') ∈ (ProbOracleComp.runWith oracle (xs.mapM f) s).support) :
    ys.length = xs.length := by
  induction xs generalizing s s' ys with
  | nil =>
    supp_cases h [List.mapM_nil, ProbOracleComp.runWith_pure]
    rfl
  | cons a xs ih =>
    supp_cases h [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
      ⟨⟨r, s₁⟩, _, ⟨rs, s₂⟩, hrs, rfl, _⟩
    simp [ih s₁ s₂ rs hrs]

/-- Every supported execution of `prgFromPRFReductionPrefix` on `(n, aux)` returns `(n, out)` with
`out.length = ℓ n * outLen n`. -/
theorem length_mem_runWith_prgFromPRFReductionPrefix {ℓ inLen outLen : ℕ → ℕ}
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) {n : ℕ} {aux : List Bool}
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
    {out : ℕ × List Bool}
    (hout : (out, s') ∈ (ProbOracleComp.runWith oracle
      (prgFromPRFReductionPrefix ℓ inLen outLen x (n, aux)) s).support) :
    out.1 = n ∧ out.2.length = ℓ n * outLen n := by
  supp_cases hout [prgFromPRFReductionPrefix, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure] with ⟨⟨replies, s₁⟩, hrep, rfl, _⟩
  have hlen := length_mem_runWith_mapM_queryTake oracle _ _ s s₁ replies hrep
  simp only [List.length_ofFn] at hlen
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [List.length_flatMap]
  have hconst :
      replies.map (fun r => ((r ++ List.replicate (outLen n) false).take (outLen n)).length) =
        List.replicate replies.length (outLen n) := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < replies.length
    · simp [hi, List.length_take, List.length_append, List.length_replicate]
    · simp [hi]
  rw [hconst, List.sum_replicate, smul_eq_mul, hlen]

/-- Uniform strict oracle PPT realization for `prgFromPRFReductionPrefix`. -/
theorem isOraclePPTOn_prgFromPRFReductionPrefix {ℓ inLen outLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)}
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encUnary encBits)
      (prgFromPRFReductionPrefix ℓ inLen outLen x) := by
  have _ := IsOraclePPTOn.mapM_query_take ()
    (show ComputableInPolyTime
      (fun a : ℕ × List Bool => List.ofFn fun i : Fin (ℓ a.1) => List.ofFn (x a.1 i))
      (encProd encUnary encBits) (encList encBits) by realize_ppt)
    (show ComputableInPolyTime (fun a : ℕ × List Bool => outLen a.1)
      (encProd encUnary encBits) encUnary by realize_ppt)
  realize_ppt [prgFromPRFReductionPrefix]

/-- **Efficiency of the word PRF-to-PRG reduction.** For every uniform strict PPT distinguisher `A`,
`prgFromPRFReduction` is uniform strict oracle PPT whenever the query list and output widths are
deterministic polynomial time. -/
theorem isOraclePPT_prgFromPRFReduction {ℓ inLen outLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)} {A : Distinguisher}
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool (prgFromPRFReduction ℓ inLen outLen x A) := by
  have _ := isOraclePPTOn_prgFromPRFReductionPrefix hx hout
  have heq : (fun p : ℕ × List Bool => do
      let q ← prgFromPRFReductionPrefix ℓ inLen outLen x p
      ProbOracleComp.sample (A q.1 q.2)) =
      fun p => prgFromPRFReduction ℓ inLen outLen x A p.1 p.2 :=
    funext fun p => (prgFromPRFReduction_eq_bind ℓ inLen outLen x A p.1 p.2).symm
  exact IsOraclePPTOn.isOraclePPT (heq ▸ by realize_ppt)

end Reduction

section Security

/-- Against a keyed family whose answers to `inLen n`-bit queries under `n`-bit keys have
`outLen n` bits, the word PRG real experiment equals the word PRF real experiment of
`prgFromPRFReduction`. -/
theorem eval_prgRealGame_prgFromPRF
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (prgRealGame (prgFromPRF family ℓ inLen x) A n) =
      ProbComp.eval (prfRealGame inLen family (prgFromPRFReduction ℓ inLen outLen x A) n) := by
  simp only [prgRealGame, prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map, Function.comp_def]
  congr 1 with k : 1
  simp only [prgFromPRFReduction, PRF.prgReduction, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    prfOracle, List.length_ofFn, ite_true, PRF.run_queryPoints, pure_bind,
    ProbOracleComp.run_sample]
  rw [prgFromPRF, List.length_ofFn, List.map_ofFn]
  refine congrArg (fun w => ProbComp.eval (A n w.flatten))
    (congrArg List.ofFn (funext fun i => ?_))
  dsimp only [Function.comp_apply]
  exact (BitString.ofFn_ofList (by
    simpa only [List.length_ofFn] using
      hlength (List.ofFn k) (List.ofFn (x n i)) (by simp only [List.length_ofFn]))).symm

/-- The uniform-word PRG ideal experiment equals the word PRF ideal experiment of
`prgFromPRFReduction`. -/
theorem eval_prgIdealGame_prgFromPRFReduction
    (ℓ inLen outLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (prgIdealGame (fun n => ℓ n * outLen n) A n) =
      ProbComp.eval (prfIdealGame inLen outLen (prgFromPRFReduction ℓ inLen outLen x A) n) := by
  have hprf :
      prfIdealGame inLen outLen (prgFromPRFReduction ℓ inLen outLen x A) n =
        PRF.idealExperiment (PRF.prgReduction (x n)
          fun y : Fin (ℓ n) → BitString (outLen n) =>
            A n (List.ofFn fun i => List.ofFn (y i)).flatten) := by
    simp only [prfIdealGame, PRF.idealExperiment, prgFromPRFReduction, ProbOracleComp.run_simulate,
      ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, randomFunctionOracle,
      List.length_ofFn, ite_true, BitString.ofList_ofFn]
  rw [hprf, PRF.eval_idealExperiment_prgReduction, PRG.Generator.idealExperiment,
    eval_prgIdealGame, distinguishingGame_eq_bind]
  have hmap :
      (PMF.uniformOfFintype (Fin (ℓ n) → BitString (outLen n))).map
          (fun y => (List.ofFn fun i => List.ofFn (y i)).flatten) =
        BitString.uniformList (ℓ n * outLen n) := by
    simpa only [List.take_of_length_le (List.length_ofFn.le), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      BitString.uniformOfFintype_map_flatten_take (m := ℓ n) (w := outLen n)
        (fun _ => outLen n) (fun _ => le_rfl)
  change (BitString.uniformList (ℓ n * outLen n)).bind (fun word => ProbComp.eval (A n word)) = _
  rw [← hmap, PMF.bind_map]
  rfl

/-- **Concrete word-level advantage identity** ([BonehShoup2023], Theorem 4.8, p. 138): for any
keyed family whose answers to `inLen n`-bit queries under `n`-bit keys have `outLen n` bits and any
word distinguisher `A`, the PRG distinguishing advantage against `prgFromPRF family ℓ inLen x`
equals the PRF distinguishing advantage of `prgFromPRFReduction ℓ inLen outLen x A`. -/
theorem advantage_prgFromPRF_eq
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (prgFromPRF family ℓ inLen x) A n))
        (ProbComp.eval (prgIdealGame (fun n => ℓ n * outLen n) A n)) =
      Game.advantage
        (ProbComp.eval (prfRealGame inLen family (prgFromPRFReduction ℓ inLen outLen x A) n))
        (ProbComp.eval (prfIdealGame inLen outLen (prgFromPRFReduction ℓ inLen outLen x A) n)) := by
  rw [eval_prgRealGame_prgFromPRF hlength x A n,
    eval_prgIdealGame_prgFromPRFReduction ℓ inLen outLen x A n]

/-- The generated distribution `prgFromPRF` is computationally indistinguishable from uniform words
of length `ℓ n * outLen n` whenever `family` is a `PseudorandomFunctionOver inLen outLen` and
both the distinct query list and output width are deterministic polynomial time. -/
theorem indistinguishable_prgFromPRF
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hfamily : PseudorandomFunctionOver inLen outLen family)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputationallyIndistinguishable (generatorEnsemble (prgFromPRF family ℓ inLen x))
      (fun n => BitString.uniformList (ℓ n * outLen n)) := by
  intro A hA
  have hsec := hfamily.secure _ (isOraclePPT_prgFromPRFReduction hx hout hA)
  simpa only [← advantage_prgFromPRF_eq hfamily.length_eq x A, eval_prgRealGame,
    eval_prgIdealGame] using hsec

private theorem computableInPolyTime_outLen_of_pos
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hfamily : PseudorandomFunctionOver inLen outLen family)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hpos : ∀ n, 0 < ℓ n) :
    ComputableInPolyTime outLen encUnary encUnary := by
  refine prfOutLen_polyTime_of_query hfamily.polyTime
    ((ComputableInPolyTime.headD []).comp hx) fun n => ?_
  simp only [Function.comp_apply, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_ofFn, hpos n, ↓reduceDIte, Option.getD_some]
  simpa only [List.length_replicate] using
    hfamily.length_eq (List.replicate n false) (List.ofFn (x n ⟨0, hpos n⟩))
      (by simp only [List.length_ofFn, List.length_replicate])

/-- **Pseudorandom generator from a pseudorandom function** ([BonehShoup2023], §4.4.4,
Theorem 4.8, p. 138): evaluating a `PseudorandomFunctionOver inLen outLen` at `ℓ n` efficiently
computable distinct `inLen n`-bit inputs yields a `PseudorandomGenerator` of output length
`ℓ n * outLen n`, whenever `∀ n, n < ℓ n * outLen n`. -/
theorem PseudorandomFunctionOver.toPRG
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hfamily : PseudorandomFunctionOver inLen outLen family)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < ℓ n * outLen n) :
    PseudorandomGenerator (prgFromPRF family ℓ inLen x) (fun n => ℓ n * outLen n) :=
  PseudorandomGenerator.of_indistinguishable
    (computableInPolyTime_prgFromPRF hfamily.polyTime hx)
    (length_prgFromPRF hfamily.length_eq x)
    hstretch
    (indistinguishable_prgFromPRF hfamily x hx
      (computableInPolyTime_outLen_of_pos hfamily x hx fun n =>
        Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hstretch n))

end Security

section FixedWidth

/-! ### Two-block PRG from a fixed-width (`inLen = outLen = id`) PRF -/

/-- Two-block length-doubling generator built from a length-preserving keyed family `family`:
on the empty seed (`k.length = 0`), outputs the single-bit pad `[false]` so strict expansion
`n < max 1 (2 * n)` holds at every seed length; on any nonempty seed `k` of length `n ≥ 1`,
evaluates `family` at the two distinct `n`-bit queries `0ⁿ` and `1ⁿ` and concatenates the
outputs. -/
@[expose] def prfTwoBlockPRG (family : List Bool → List Bool → List Bool) (k : List Bool) :
    List Bool :=
  if k.length = 0 then [false]
  else family k (List.replicate k.length false) ++ family k (List.replicate k.length true)

/-- Concrete boundary witness: `prfTwoBlockPRG` maps `[]` to `[false]` (length `1`) and a
single-bit seed `[b]` to `family [b] [false] ++ family [b] [true]`. -/
private example (family : List Bool → List Bool → List Bool) (b : Bool) :
    prfTwoBlockPRG family [] = [false] ∧
      prfTwoBlockPRG family [b] = family [b] [false] ++ family [b] [true] :=
  ⟨rfl, rfl⟩

/-- On every seed `k`, `prfTwoBlockPRG family k` has exact length `max 1 (2 * k.length)` whenever
`family` is length-preserving on valid `|k|`-bit queries. -/
theorem length_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (k : List Bool) :
    (prfTwoBlockPRG family k).length = max 1 (2 * k.length) := by
  unfold prfTwoBlockPRG
  split_ifs with h0
  · simp [h0]
  · rw [List.length_append, hlength k _ (List.length_replicate),
      hlength k _ (List.length_replicate)]
    omega

/-- `prfTwoBlockPRG family` is computable in deterministic polynomial time whenever `family` is. -/
theorem computableInPolyTime_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (prfTwoBlockPRG family) encBits encBits := by
  realize_ppt [prfTwoBlockPRG]

/-- Explicit two-query PRF distinguisher built from a PRG distinguisher `D`: at parameter `n`,
queries the external function oracle at `0ⁿ` and `1ⁿ` (capping each reply at `n` bits so the
concatenated challenge length is uniformly bounded), and runs `D n` on the concatenation. -/
@[expose] def prfTwoBlockReduction (D : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false)
    let y₁ ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n true)
    ProbOracleComp.sample (D n (y₀ ++ y₁))

/-- **Efficiency certificate for `prfTwoBlockReduction`**: for every uniform strict PPT PRG
distinguisher `D`, `prfTwoBlockReduction D` is uniformly strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_prfTwoBlockReduction {D : Distinguisher} (hD : IsPPT encBool D) :
    IsOraclePPT encBool (prfTwoBlockReduction D) := by
  unfold prfTwoBlockReduction
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt)

private theorem ofList_replicate (n : ℕ) (b : Bool) :
    BitString.ofList n (List.replicate n b) = fun _ => b := by
  funext i
  simp [BitString.ofList]

private theorem eval_prgRealGame_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (prgRealGame (prfTwoBlockPRG family) D n) =
      ProbComp.eval (prfRealGame id family (prfTwoBlockReduction D) n) := by
  simp only [prgRealGame, prfRealGame, prfTwoBlockReduction, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_sample, map_pure, pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hk : key.length = n := BitString.length_of_mem_support_uniformList hkey
  have hlen (b : Bool) : (family key (List.replicate n b)).length = n := by
    simpa only [hk] using hlength key (List.replicate n b) (by simp [hk])
  have hne : n ≠ 0 := by omega
  simp only [prfTwoBlockPRG, hk, ite_eq_right hne, prfOracle, List.length_replicate, ↓reduceIte,
    List.take_of_length_le (hlen false).le, List.take_of_length_le (hlen true).le]

private theorem eval_prgIdealGame_prfTwoBlockReduction (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (prgIdealGame (fun n => max 1 (2 * n)) D n) =
      ProbComp.eval (prfIdealGame id id (prfTwoBlockReduction D) n) := by
  let pts : Fin 2 ↪ BitString n :=
    ⟨fun i => if i = 0 then fun _ => false else fun _ => true, fun a b h => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (congrFun h ⟨0, hn⟩) Bool.false_ne_true
      · exact absurd (congrFun h ⟨0, hn⟩).symm Bool.false_ne_true
      · rfl⟩
  have hmap :
      (PMF.uniformOfFintype (BitString n → BitString n)).map
          (fun table =>
            List.ofFn (table (fun _ => false)) ++ List.ofFn (table (fun _ => true))) =
        BitString.uniformList (max 1 (2 * n)) := by
    have hread := BitString.uniformOfFintype_map_readPrefixes pts (fun _ => n) (fun _ => le_rfl)
    have hsum : (∑ _ : Fin 2, n) = max 1 (2 * n) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rw [hsum] at hread
    refine Eq.trans ?_ hread
    congr 1
    funext table
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.take_of_length_le List.length_ofFn.le]
    rfl
  simp only [prgIdealGame, prfIdealGame, prfTwoBlockReduction, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_uniform, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_sample, map_pure,
    pure_bind, randomFunctionOracle, List.length_replicate, ↓reduceIte, ofList_replicate,
    List.take_of_length_le List.length_ofFn.le]
  rw [← hmap, PMF.bind_map]
  rfl

/-- **Exact two-block advantage identity**: for every `n ≥ 1`, any PRG distinguisher `D`'s
advantage against `prfTwoBlockPRG family` equals the PRF distinguishing advantage of the
explicit two-query reduction `prfTwoBlockReduction D`. -/
theorem advantage_prfTwoBlockPRG_eq {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (prgRealGame (prfTwoBlockPRG family) D n))
        (ProbComp.eval (prgIdealGame (fun n => max 1 (2 * n)) D n)) =
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfTwoBlockReduction D) n))
        (ProbComp.eval (prfIdealGame id id (prfTwoBlockReduction D) n)) := by
  rw [eval_prgRealGame_prfTwoBlockPRG hlength D hn, eval_prgIdealGame_prfTwoBlockReduction D hn]

/-- **Length-doubling PRG from any length-preserving PRF**: evaluating a uniform
`PseudorandomFunction` at `0ⁿ` and `1ⁿ` (with single-bit padding `[false]` at `n = 0`) yields a
uniform `PseudorandomGenerator` with output length `n ↦ max 1 (2 * n)`. -/
theorem PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    PseudorandomGenerator (prfTwoBlockPRG family) (fun n => max 1 (2 * n)) := by
  refine PseudorandomGenerator.of_indistinguishable
    (computableInPolyTime_prfTwoBlockPRG hfamily.polyTime)
    (length_prfTwoBlockPRG hfamily.length_eq)
    (fun n => by omega)
    fun D hD => ?_
  have hsec := hfamily.secure (prfTwoBlockReduction D) (isOraclePPT_prfTwoBlockReduction hD)
  refine negligible_of_eventually_le hsec ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [← eval_prgRealGame, ← eval_prgIdealGame (fun n => max 1 (2 * n)),
    advantage_prfTwoBlockPRG_eq hfamily.length_eq D hn]

/-- Every uniform `PseudorandomFunction` implies the existence of a uniform
`PseudorandomGenerator`. -/
theorem PseudorandomFunction.exists_pseudorandomGenerator
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    ∃ (generator : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator generator ℓ :=
  ⟨prfTwoBlockPRG family, fun n => max 1 (2 * n), hfamily.pseudorandomGenerator_prfTwoBlockPRG⟩

end FixedWidth

end Cslib.Crypto
