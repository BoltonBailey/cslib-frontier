/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Concrete
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.ReplaceRow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# PRF-instantiated Piano PIR: tables, correctness transport, and a word-channel privacy step

This module instantiates the Piano client-preprocessing PIR scheme of
[Zhou, Park, Zheng and Shi][ZhouParkZhengShi2024] (ePrint 2023/452, 12 November 2023 revision)
with a uniform computational pseudorandom function `PseudorandomFunctionOver inLen ℓ family`
(`CslibFrontier.Crypto.Computational.PseudorandomFunction`), addressing the PRF instantiation,
`pianoWithTables` correctness transport, and an honest-answer word-channel computational privacy
step toward Theorems 3.2 and C.1 (which remain open under #6041):

1. **PRF-keyed hint tables and correctness transport (`pianoPRFScheme`):** evaluating `family`
   at `pianoTableBlocks (c n) (M₁ n) (M₂ n)` distinct `inLen n`-bit domain points via
   `prgFromPRF` and decoding fixed-width `ℓ n`-bit rows via `decodePianoWord` defines
   `pianoPRFTable` and `pianoPRFScheme` as an instance of `pianoWithTables`. Every
   preprocessed table is `HintTable.Valid` (`valid_of_mem_support_preprocess_pianoWithTables`)
   and satisfies availability-conditioned deterministic correctness
   (`isCorrectFrom_pianoWithTables_of_canAnswerSeq`,
   `isCorrectFrom_pianoPRFScheme_of_canAnswerSeq`). Decoding `BitString.uniformList` recovers
   `uniformPianoTable` identically (`eval_decodePianoWord_uniformList`).
2. **Word-channel computational privacy step toward Theorems 3.2 and C.1 (pp. 8–9 & 24–26):**
   against any uniform strict oracle-PPT adaptive server (`IsOraclePPT encBool`) interacting
   through the honest-answer word channel `pianoSchemeOracle`, the real stateful `pianoPRFScheme`
   adaptive query game (`pianoPRFAdaptiveGame`) is computationally indistinguishable from the
   stateless uniform-reply simulator (`pianoSimAdaptiveGame`) for every database family `db`
   (`pianoPRF_adaptivePrivate`, `pianoPRF_adaptivePrivate_canonical`), proved via
   `PseudorandomFunctionOver.secure` on `prgFromPRFReduction`, the explicit `IsPPT` word
   distinguisher `pianoPrivacyDistinguisher` (`isPPT_pianoPrivacyDistinguisher`), and stateful
   simulation (`ProbOracleComp.runWith_map_fst_of_invariant`). This is a step toward Theorems 3.2
   and C.1, not those theorems: see `## Scope` for the model boundaries.

## Main definitions

In namespace `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano`:

* `pianoTableBlocks`, `decodePianoWord`, `pianoCoordPoints`, `pianoPRFTable`, `pianoPRFScheme`
* `encodePianoQuery`, `decodePianoQuery`, `encodePianoServerQuery`, `pianoSchemeOracle`,
  `pianoPRFAdaptiveGame`, `pianoSimOracle`, `pianoSimAdaptiveGame`, `pianoPrivacyDistinguisher`

## Main results

In namespace `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano`:

* `eval_decodePianoWord_uniformList`, `computableInPolyTime_pianoCoordPoints`
* `valid_of_mem_support_preprocess_pianoWithTables`,
  `isCorrectFrom_pianoWithTables_of_canAnswerSeq`, `isCorrectFrom_pianoPRFScheme_of_canAnswerSeq`
* `decodePianoQuery_encodePianoQuery`
* `isPPT_pianoPrivacyDistinguisher`, `eval_pianoPRFAdaptiveGame_eq_distinguishingGame`,
  `eval_pianoUniformAdaptiveGame_eq_sim`, `pianoPRF_adaptivePrivate`,
  `pianoPRF_adaptivePrivate_canonical`

## Scope

* **Step framing:** `pianoPRF_adaptivePrivate` and `pianoPRF_adaptivePrivate_canonical` are a
  word-channel step toward Theorems 3.2 and C.1, not those theorems; Theorems 3.2 and C.1 (with a
  malicious-answer channel and a source-checked registration) remain open under #6041.
* **Hardness assumption and length bounds:** all hardness results assume only the standard
  `PseudorandomFunctionOver inLen ℓ family` predicate
  (`manual/programs-crypto-and-probability/assumptions.md`). Its lengths are bounded by the
  theorem hypotheses: `hpts` computes the query points from unary `n` in polynomial time, which
  bounds `inLen n` polynomially whenever `0 < pianoTableBlocks (c n) (M₁ n) (M₂ n)` (and
  `hinLen` bounds `inLen` on `pianoPRF_adaptivePrivate_canonical`); `ℓ` is then computed from
  the first query point (`prfOutLen_polyTime_of_query`), and at indices with
  `pianoTableBlocks (c n) (M₁ n) (M₂ n) = 0` the real and simulated games coincide, so no
  separate bound on `ℓ` is assumed.
* **Honest-answer oracle channel:** `pianoSchemeOracle` models a single-round-per-query oracle
  channel (`FunctionOracleComp Unit Bool`) that feeds the honest server answer `P.answer db q`
  into `P.refresh` rather than taking an adversary-chosen answer bit after observing `q` (as
  `Scheme.realAdaptiveStep` in `Basic.lean` does), and does not place `db` on `adv`'s input tape.
  For `pianoPRFScheme`, `query` never reads `primaryParities` and `refresh` updates only
  `primaryParities` from the reconstructed bit `β`, leaving `primarySets`, `replOffsets`,
  `backupSets`, and `used` unchanged for every `β : Bool`, so malicious server replies should
  induce the same distribution of server queries. This equivalence is argued here in prose only:
  no malicious-answer oracle or formal equivalence theorem is stated.
* **Post-exhaustion dummy queries:** once `used x.1 ≥ M₂`, `pianoPRFScheme` inherits
  `pianoIdealScheme`'s fresh truly uniform dummy query `ProbComp.uniform (Fin (c n) →
  BitString (ℓ n))` (matched by `BitString.sampleList (c * ℓ)` in the word distinguisher)
  rather than drawing PRF-derived bits or aborting.
* **Encodings and table materialization:** `encodePianoQuery` encodes the chunk index
  `j : Fin c` in unary (so `c` is a unary polynomial-time schedule), and `pianoPRFTable`
  materializes the whole flat table via `prgFromPRF` during preprocessing rather than storing
  compressed per-hint PRF keys and re-evaluating them on demand.
* PRF-instantiated correctness failure transfer (Theorem 3.3), the Appendix A compacted-query
  `O(√n)` Word-RAM server algorithm, and Theorem 3.4 compressed client storage remain open in the
  subsequent layers under #6041.

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], ePrint 2023/452 (12 November 2023 revision),
  Section 3.1–3.2 (Definition 3.1, Theorem 3.2, pp. 7–9) and Appendix C (Theorem C.1, pp. 24–26).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

section PRFTable

/-- Total number of `ℓ`-bit offset blocks needed to populate a `PianoTable M₁ M₂ (Fin c)
(BitString ℓ)`: `M₁ * c` primary, `c * M₂` replacement, and `c * M₂ * c` backup offsets. -/
@[expose] def pianoTableBlocks (c M₁ M₂ : ℕ) : ℕ :=
  M₁ * c + c * M₂ + c * M₂ * c

/-- Decode a flat bitstring `w` into `PianoTable M₁ M₂ (Fin c) (BitString ℓ)` by slicing fixed
`ℓ`-bit rows with `BitString.listRow`. -/
@[expose] def decodePianoWord (c ℓ M₁ M₂ : ℕ) (w : List Bool) :
    PianoTable M₁ M₂ (Fin c) (BitString ℓ) where
  primarySets i j := BitString.ofList ℓ (BitString.listRow ℓ (i.val * c + j.val) w)
  replOffsets j k := BitString.ofList ℓ (BitString.listRow ℓ (M₁ * c + j.val * M₂ + k.val) w)
  backupSets j k j' :=
    BitString.ofList ℓ (BitString.listRow ℓ (M₁ * c + c * M₂ + (j.val * M₂ + k.val) * c + j'.val) w)

private def pianoTableIndexEquiv (c M₁ M₂ : ℕ) :
    ((Fin M₁ × Fin c) ⊕ ((Fin c × Fin M₂) ⊕ ((Fin c × Fin M₂) × Fin c))) ≃
      Fin (pianoTableBlocks c M₁ M₂) :=
  ((finProdFinEquiv.sumCongr
      (finProdFinEquiv.sumCongr ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
        finProdFinEquiv))).trans
    ((Equiv.refl _).sumCongr finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [pianoTableBlocks, Nat.add_assoc])))

private def pianoTableSumTripleEquiv (c ℓ M₁ M₂ : ℕ) :
    (((Fin M₁ × Fin c) ⊕ ((Fin c × Fin M₂) ⊕ ((Fin c × Fin M₂) × Fin c))) → BitString ℓ) ≃
      ((Fin M₁ → Fin c → BitString ℓ) × (Fin c → Fin M₂ → BitString ℓ) ×
        (Fin c → Fin M₂ → Fin c → BitString ℓ)) where
  toFun f :=
    (fun i j => f (Sum.inl (i, j)),
     fun j k => f (Sum.inr (Sum.inl (j, k))),
     fun j k j' => f (Sum.inr (Sum.inr ((j, k), j'))))
  invFun
    | (primary, repl, bak) => fun
      | Sum.inl (i, j) => primary i j
      | Sum.inr (Sum.inl (j, k)) => repl j k
      | Sum.inr (Sum.inr ((j, k), j')) => bak j k j'
  left_inv f := by
    funext x
    rcases x with ⟨i, j⟩ | ⟨j, k⟩ | ⟨⟨j, k⟩, j'⟩ <;> rfl
  right_inv _ := rfl

/-- Decoding a uniformly random bitstring of length `pianoTableBlocks c M₁ M₂ * ℓ` recovers
`uniformPianoTable M₁ M₂ (Fin c) (BitString ℓ)` with zero statistical error. -/
theorem eval_decodePianoWord_uniformList (c ℓ M₁ M₂ : ℕ) :
    (BitString.uniformList (pianoTableBlocks c M₁ M₂ * ℓ)).map (decodePianoWord c ℓ M₁ M₂) =
      ProbComp.eval (uniformPianoTable M₁ M₂ (Fin c) (BitString ℓ)) := by
  let toTable : ((Fin M₁ → Fin c → BitString ℓ) × (Fin c → Fin M₂ → BitString ℓ) ×
      (Fin c → Fin M₂ → Fin c → BitString ℓ)) → PianoTable M₁ M₂ (Fin c) (BitString ℓ) :=
    fun (primary, repl, bak) => ⟨primary, repl, bak⟩
  have hcomp :
      decodePianoWord c ℓ M₁ M₂ =
        toTable ∘ (pianoTableSumTripleEquiv c ℓ M₁ M₂) ∘
          fun w x =>
            BitString.ofList ℓ (BitString.listRow ℓ (pianoTableIndexEquiv c M₁ M₂ x) w) := by
    funext w
    simp only [Function.comp_apply, toTable, decodePianoWord, pianoTableSumTripleEquiv,
      pianoTableIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_apply, finProdFinEquiv, finSumFinEquiv,
      finCongr_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.val_cast, Fin.val_castAdd,
      Fin.val_natAdd]
    congr 1
    · funext i j
      congr 2
      ring
    · funext j k
      congr 2
      ring
    · funext j k j'
      congr 2
      ring
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    BitString.uniformList_map_listRow_equiv (pianoTableIndexEquiv c M₁ M₂) ℓ]
  simp only [uniformPianoTable, toTable, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map, Function.comp_def]
  relabel_uniform (pianoTableSumTripleEquiv c ℓ M₁ M₂) with f

/-- Canonical distinct `inLen n`-bit PRF domain points indexing the `pianoTableBlocks (c n) (M₁ n)
(M₂ n)` table entries in little-endian binary via `BitString.lowBits`. -/
@[expose] def pianoCoordPoints (c M₁ M₂ inLen : ℕ → ℕ)
    (hcap : ∀ n, pianoTableBlocks (c n) (M₁ n) (M₂ n) ≤ 2 ^ inLen n) (n : ℕ) :
    Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n) :=
  ⟨fun i => BitString.ofList (inLen n) (BitString.lowBits (inLen n) i.val), fun i j hij => by
    have hlow : BitString.lowBits (inLen n) i.val = BitString.lowBits (inLen n) j.val := by
      have h := congrArg List.ofFn hij
      simpa only [BitString.ofFn_ofList (BitString.length_lowBits _ _)] using h
    exact Fin.ext (BitString.lowBits_injective_of_lt (i.isLt.trans_le (hcap n))
      (j.isLt.trans_le (hcap n)) hlow)⟩

/-- Computing the canonical PRF query-point list `pianoCoordPoints` from unary `n` is polynomial
time whenever `c`, `M₁`, `M₂`, and `inLen` are computable in unary polynomial time. -/
theorem computableInPolyTime_pianoCoordPoints {c M₁ M₂ inLen : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hM₁ : ComputableInPolyTime M₁ encUnary encUnary)
    (hM₂ : ComputableInPolyTime M₂ encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hcap : ∀ n, pianoTableBlocks (c n) (M₁ n) (M₂ n) ≤ 2 ^ inLen n) :
    ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) =>
        List.ofFn (pianoCoordPoints c M₁ M₂ inLen hcap n i))
      encUnary (encList encBits) := by
  have heq :
      (fun n => List.ofFn fun i : Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) =>
        List.ofFn (pianoCoordPoints c M₁ M₂ inLen hcap n i)) =
      fun n => (List.range (pianoTableBlocks (c n) (M₁ n) (M₂ n))).map fun k =>
        BitString.lowBits (inLen n) k := by
    funext n
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, pianoCoordPoints]
    exact BitString.ofFn_ofList (BitString.length_lowBits _ _)
  rw [heq]
  realize_ppt [pianoTableBlocks]

/-- PRF-keyed Piano preprocessing table sampler: samples a uniform `n`-bit seed, evaluates
`prgFromPRF family (pianoTableBlocks c M₁ M₂) inLen pts`, and decodes the flat output word. -/
@[expose] noncomputable def pianoPRFTable (family : List Bool → List Bool → List Bool)
    (c ℓ M₁ M₂ inLen : ℕ → ℕ)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n)) (n : ℕ) :
    ProbComp (PianoTable (M₁ n) (M₂ n) (Fin (c n)) (BitString (ℓ n))) :=
  decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) <$>
    (prgFromPRF family (fun m => pianoTableBlocks (c m) (M₁ m) (M₂ m)) inLen pts <$>
      BitString.sampleList n)

/-- PRF-instantiated Piano client-preprocessing PIR scheme at security parameter `n`, packaged as
an instance of `pianoWithTables`. -/
@[expose] noncomputable def pianoPRFScheme (family : List Bool → List Bool → List Bool)
    (c ℓ M₁ M₂ inLen : ℕ → ℕ)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n)) (n : ℕ) :
    Scheme (Fin (c n) × BitString (ℓ n))
      (HintTable (M₁ n) (M₂ n) (Fin (c n)) (BitString (ℓ n)))
      (PianoQueryRecord (M₁ n) (Fin (c n)) (BitString (ℓ n)))
      (Fin (c n) → BitString (ℓ n)) Bool :=
  pianoWithTables (M₁ n) (M₂ n) (Fin (c n)) (BitString (ℓ n))
    (pianoPRFTable family c ℓ M₁ M₂ inLen pts n)

/-- Every preprocessed table in the support of `pianoWithTables` is valid for `db`. -/
theorem valid_of_mem_support_preprocess_pianoWithTables {M₁ M₂ : ℕ} {Chunk Offset : Type}
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (tableDist : ProbComp (PianoTable M₁ M₂ Chunk Offset))
    (db : Chunk × Offset → Bool) {h : HintTable M₁ M₂ Chunk Offset}
    (hmem : h ∈ (ProbComp.eval
      ((pianoWithTables M₁ M₂ Chunk Offset tableDist).preprocess db)).support) :
    h.Valid db := by
  simp only [pianoWithTables, Scheme.ofSeed, ProbComp.eval_map, PMF.support_map,
    Set.mem_image] at hmem
  rcases hmem with ⟨tbl, _, rfl⟩
  exact HintTable.valid_streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets

/-- Availability-conditioned deterministic correctness for `pianoWithTables` (for any table
distribution, including PRF-seeded tables). -/
theorem isCorrectFrom_pianoWithTables_of_canAnswerSeq {M₁ M₂ : ℕ} {Chunk Offset : Type}
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (tableDist : ProbComp (PianoTable M₁ M₂ Chunk Offset))
    {db : Chunk × Offset → Bool} {h : HintTable M₁ M₂ Chunk Offset}
    {xs : List (Chunk × Offset)} (hval : h.Valid db) (hcan : h.CanAnswerSeq db xs) :
    (pianoWithTables M₁ M₂ Chunk Offset tableDist).IsCorrectFrom db h xs ∧
      ∀ h' βs,
        (h', βs) ∈ (ProbComp.eval
          ((pianoWithTables M₁ M₂ Chunk Offset tableDist).runQueriesFrom db h xs)).support →
        h'.Valid db := by
  simpa only [Scheme.IsCorrectFrom,
    Scheme.runQueriesFrom_eq_of_step_eq (P₁ := pianoWithTables M₁ M₂ Chunk Offset tableDist)
      (P₂ := pianoIdealScheme M₁ M₂ Chunk Offset) (fun _ _ => rfl)] using
    HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq hval hcan

/-- Availability-conditioned deterministic correctness for `pianoPRFScheme`. -/
theorem isCorrectFrom_pianoPRFScheme_of_canAnswerSeq
    (family : List Bool → List Bool → List Bool) (c ℓ M₁ M₂ inLen : ℕ → ℕ)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n)) (n : ℕ)
    {db : Fin (c n) × BitString (ℓ n) → Bool}
    {h : HintTable (M₁ n) (M₂ n) (Fin (c n)) (BitString (ℓ n))}
    {xs : List (Fin (c n) × BitString (ℓ n))} (hval : h.Valid db) (hcan : h.CanAnswerSeq db xs) :
    (pianoPRFScheme family c ℓ M₁ M₂ inLen pts n).IsCorrectFrom db h xs ∧
      ∀ h' βs,
        (h', βs) ∈ (ProbComp.eval
          ((pianoPRFScheme family c ℓ M₁ M₂ inLen pts n).runQueriesFrom db h xs)).support →
        h'.Valid db :=
  isCorrectFrom_pianoWithTables_of_canAnswerSeq _ hval hcan

end PRFTable

section AdaptivePrivacy

/-- Wire encoding of a client query `(j, δ) : Fin c × BitString ℓ`: `ℓ` offset bits followed by
`j` unary `true` bits. -/
@[expose] def encodePianoQuery {c ℓ : ℕ} (x : Fin c × BitString ℓ) : List Bool :=
  List.ofFn x.2 ++ List.replicate x.1.val true

/-- Wire decoder for `encodePianoQuery`: accepts words of length `ℓ + j` (`j < c`) whose trailing
`j` bits are all `true`, rejecting malformed requests with `none`. -/
@[expose] def decodePianoQuery (c ℓ : ℕ) (req : List Bool) : Option (Fin c × BitString ℓ) :=
  if _ : ℓ ≤ req.length then
    if hlt : req.length - ℓ < c then
      if (req.drop ℓ).all id then
        some (⟨req.length - ℓ, hlt⟩, BitString.ofList ℓ (req.take ℓ))
      else
        none
    else
      none
  else
    none

/-- Exact round-trip decoding of `encodePianoQuery`. -/
@[simp] theorem decodePianoQuery_encodePianoQuery {c ℓ : ℕ} (x : Fin c × BitString ℓ) :
    decodePianoQuery c ℓ (encodePianoQuery x) = some x := by
  rcases x with ⟨j, δ⟩
  have hlen : (encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).length = ℓ + j.val := by
    simp [encodePianoQuery]
  have hdrop : (encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).drop ℓ = List.replicate j.val true := by
    simp [encodePianoQuery]
  have htake : (encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).take ℓ = List.ofFn δ := by
    simp [encodePianoQuery]
  have h1 : ℓ ≤ (encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).length := by omega
  have h2 : (encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).length - ℓ < c := by omega
  have h3 : ((encodePianoQuery (c := c) (ℓ := ℓ) (j, δ)).drop ℓ).all id = true := by simp [hdrop]
  simp only [decodePianoQuery, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq, Fin.ext_iff, htake, BitString.ofList_ofFn, and_true]
  omega

/-- Flat `c * ℓ`-bit wire encoding of a Piano server query `q : Fin c → BitString ℓ`. -/
@[expose] def encodePianoServerQuery {c ℓ : ℕ} (q : Fin c → BitString ℓ) : List Bool :=
  (List.ofFn fun j => List.ofFn (q j)).flatten

private theorem length_encodePianoServerQuery {c ℓ : ℕ} (q : Fin c → BitString ℓ) :
    (encodePianoServerQuery q).length = c * ℓ := by
  simp [encodePianoServerQuery, List.length_flatten, List.map_ofFn, Function.comp_def]

private theorem eval_encodePianoServerQuery_uniform (c ℓ : ℕ) :
    (PMF.uniformOfFintype (Fin c → BitString ℓ)).map encodePianoServerQuery =
      BitString.uniformList (c * ℓ) := by
  unfold encodePianoServerQuery
  simpa only [List.take_of_length_le (List.length_ofFn.le), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using
    BitString.uniformOfFintype_map_flatten_take (m := c) (w := ℓ) (fun _ => ℓ) (fun _ => le_rfl)

private theorem getElem_encodePianoServerQuery {c ℓ : ℕ} (f : Fin c → BitString ℓ)
    {idx : ℕ} (hidx : idx < c * ℓ) :
    (encodePianoServerQuery f)[idx]'(length_encodePianoServerQuery f ▸ hidx) =
      f ⟨idx / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨idx % ℓ, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx)⟩ := by
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  let j : Fin c := ⟨idx / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let b : Fin ℓ := ⟨idx % ℓ, Nat.mod_lt idx hℓpos⟩
  have hidx_eq : j.val * ℓ + b.val = idx := by
    change (idx / ℓ) * ℓ + idx % ℓ = idx
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hrow : BitString.listRow ℓ j.val (encodePianoServerQuery f) = List.ofFn (f j) :=
    BitString.listRow_flatten_ofFn (fun k => List.ofFn (f k)) (fun _ => List.length_ofFn) j
  have hget := congrArg (fun l => l.getD b.val false) hrow
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, b.isLt, List.length_ofFn,
    BitString.length_listRow, Option.getD_some, List.getElem_ofFn, BitString.getElem_listRow b.isLt,
    hidx_eq, length_encodePianoServerQuery, hidx] using hget

/-- Stateful word-channel oracle driven directly by a Piano `Preprocessing.Scheme` `P` and
database `db`: valid queries run `P.query`, feed the honest server reply `P.answer db q` into
`P.reconstruct` and `P.refresh`, and return `encodePianoServerQuery q`; malformed queries return
`[]` without mutating state.

For a general `Scheme P`, this feeds honest `P.answer db q` rather than an adversary-chosen answer
bit (unlike `Scheme.realAdaptiveStep` in `Basic.lean`). For `pianoWithTables` and `pianoPRFScheme`,
`query` never reads `primaryParities` and `refresh` updates only `primaryParities` from `β`, which
is why malicious server answers should not change the query view; no malicious-answer oracle or
formal equivalence theorem is stated here. -/
@[expose] noncomputable def pianoSchemeOracle (c ℓ M₁ M₂ : ℕ)
    (P : Scheme (Fin c × BitString ℓ) (HintTable M₁ M₂ (Fin c) (BitString ℓ))
      (PianoQueryRecord M₁ (Fin c) (BitString ℓ)) (Fin c → BitString ℓ) Bool)
    (db : Fin c × BitString ℓ → Bool) :
    Unit × List Bool → StateT (HintTable M₁ M₂ (Fin c) (BitString ℓ)) ProbComp (List Bool) :=
  fun req h =>
    match decodePianoQuery c ℓ req.2 with
    | some x => do
      let (rec, q) ← P.query h x
      let h' ← P.refresh h x rec (P.reconstruct rec (P.answer db q))
      pure (encodePianoServerQuery q, h')
    | none => pure ([], h)

/-- Real word-channel adaptive privacy experiment for `pianoPRFScheme` on database family `db`
against a uniform oracle adversary `adv` interacting with `pianoSchemeOracle`. -/
@[expose] noncomputable def pianoPRFAdaptiveGame
    (family : List Bool → List Bool → List Bool) (c ℓ M₁ M₂ inLen : ℕ → ℕ)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n))
    (db : ∀ n, Fin (c n) × BitString (ℓ n) → Bool) (adv : OracleDistinguisher) (n : ℕ) : Game :=
  ProbComp.eval (do
    let h₀ ← (pianoPRFScheme family c ℓ M₁ M₂ inLen pts n).preprocess (db n)
    Prod.fst <$> ((adv n []).runState
      (pianoSchemeOracle (c n) (ℓ n) (M₁ n) (M₂ n)
        (pianoPRFScheme family c ℓ M₁ M₂ inLen pts n) (db n))).run h₀)

/-- Stateless ideal simulator oracle for Piano adaptive privacy: returns a fresh uniform
`c * ℓ`-bit word on every valid query and `[]` on malformed queries. -/
@[expose] noncomputable def pianoSimOracle (c ℓ : ℕ) : Unit × List Bool → ProbComp (List Bool) :=
  fun req =>
    match decodePianoQuery c ℓ req.2 with
    | some _ => BitString.sampleList (c * ℓ)
    | none => pure []

/-- Ideal simulator adaptive privacy experiment for Piano against a uniform oracle adversary
`adv`. -/
@[expose] noncomputable def pianoSimAdaptiveGame (c ℓ : ℕ → ℕ) (adv : OracleDistinguisher)
    (n : ℕ) : Game :=
  ProbComp.eval ((adv n []).run (pianoSimOracle (c n) (ℓ n)))

private def findHintWord (ℓ : ℕ) (primary : List (List Bool)) (j : ℕ) (δ : List Bool) :
    Option ℕ :=
  (primary.zipIdx.find? fun p => decide (BitString.listRow ℓ j p.1 = δ)).map Prod.snd

private def pianoWordStepDet (c ℓ M₁ M₂ : ℕ) (w : List Bool) (j : ℕ) (δ : List Bool)
    (primary : List (List Bool)) (used : List ℕ) :
    List Bool × (List (List Bool) × List ℕ) :=
  let k := used.getD j 0
  let repl := BitString.listRow ℓ (M₁ * c + j * M₂ + k) w
  let bak := BitString.listRow (c * ℓ) (M₁ + M₂ + j * M₂ + k) w
  let used' := used.set j (k + 1)
  match findHintWord ℓ primary j δ with
  | some i =>
    let row := primary.getD i []
    let q := BitString.replaceRow ℓ c j repl row
    let promoted := BitString.replaceRow ℓ c j δ bak
    (q, (primary.set i promoted, used'))
  | none =>
    (BitString.replaceRow ℓ c j repl bak, (primary, used'))

private noncomputable def pianoWordStep (c ℓ M₁ M₂ : ℕ) (w : List Bool)
    (req : Unit × List Bool) (st : List (List Bool) × List ℕ) :
    ProbComp (List Bool × (List (List Bool) × List ℕ)) :=
  let (_, reqWord) := req
  let (primary, used) := st
  if ℓ ≤ reqWord.length ∧ reqWord.length - ℓ < c ∧ (reqWord.drop ℓ).all id then
    let j := reqWord.length - ℓ
    let δ := reqWord.take ℓ
    let k := used.getD j 0
    if k < M₂ then
      pure (pianoWordStepDet c ℓ M₁ M₂ w j δ primary used)
    else do
      let q ← BitString.sampleList (c * ℓ)
      pure (q, (primary, used))
  else
    pure ([], (primary, used))

/-- Closed word distinguisher reducing adaptive Piano privacy against `adv` to distinguishing
`prgFromPRF` output words from `BitString.uniformList`. -/
noncomputable def pianoPrivacyDistinguisher (c ℓ M₁ M₂ : ℕ → ℕ)
    (adv : OracleDistinguisher) : Distinguisher :=
  fun n w =>
    Prod.fst <$>
      ((adv n []).runState (pianoWordStep (c n) (ℓ n) (M₁ n) (M₂ n) w)).run
        (BitString.listRows (M₁ n) (c n * ℓ n) w, List.replicate (c n) 0)

private theorem length_encList_set_unary_succ_le (l : List ℕ) (j : ℕ) :
    (encList encUnary (l.set j (l.getD j 0 + 1))).length ≤ (encList encUnary l).length + 2 := by
  rcases h : l[j]? with _ | a
  · rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp h)]
    exact Nat.le_add_right _ _
  · have hget : l.getD j 0 = a := by simp [List.getD_eq_getElem?_getD, h]
    rw [hget]
    have heq := Turing.MultiTapeTM.length_encList_set_eq encUnary l j a (a + 1) h
    have h1 : (encUnary a).length = a := by enc_len
    have h2 : (encUnary (a + 1)).length = a + 1 := by enc_len
    omega

private theorem length_encTableState_pianoWordStepDet_le (c ℓ M₁ M₂ : ℕ) (w : List Bool)
    (j : ℕ) {δ : List Bool} (hδ : δ.length = ℓ) (primary : List (List Bool)) (used : List ℕ) :
    let (_, primary', used') := pianoWordStepDet c ℓ M₁ M₂ w j δ primary used
    (encProd (encList encBits) (encList encUnary) (primary', used')).length ≤
      (encProd (encList encBits) (encList encUnary) (primary, used)).length +
        4 * (c * ℓ) + 6 := by
  dsimp only [pianoWordStepDet]
  split
  · rename_i i _
    have hprom : (BitString.replaceRow ℓ c j δ
        (BitString.listRow (c * ℓ) (M₁ + M₂ + j * M₂ + used.getD j 0) w)).length = c * ℓ :=
      BitString.length_replaceRow hδ _
    have hp := Turing.MultiTapeTM.length_encList_set_le encBits primary i
      (BitString.replaceRow ℓ c j δ
        (BitString.listRow (c * ℓ) (M₁ + M₂ + j * M₂ + used.getD j 0) w))
    have hu := length_encList_set_unary_succ_le used j
    simp only [encBits_apply] at hp
    enc_len [hp, hu, hprom]
  · have hu := length_encList_set_unary_succ_le used j
    enc_len [hu]

@[local fun_prop]
private theorem computableInPolyTime_pianoWordStepDet {γ : Type} {encIn : γ ↪ List Bool}
    {c ℓ M₁ M₂ j : γ → ℕ} {w δ : γ → List Bool} {primary : γ → List (List Bool)}
    {used : γ → List ℕ}
    (hc : ComputableInPolyTime c encIn encUnary)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hM₁ : ComputableInPolyTime M₁ encIn encUnary)
    (hM₂ : ComputableInPolyTime M₂ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hprimary : ComputableInPolyTime primary encIn (encList encBits))
    (hused : ComputableInPolyTime used encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun a => pianoWordStepDet (c a) (ℓ a) (M₁ a) (M₂ a) (w a) (j a) (δ a)
        (primary a) (used a))
      encIn (encProd encBits (encProd (encList encBits) (encList encUnary))) := by
  let encOut := encProd encBits (encProd (encList encBits) (encList encUnary))
  have hfind : ComputableInPolyTime (fun a => findHintWord (ℓ a) (primary a) (j a) (δ a))
      encIn (encSilentOption encUnary) := by realize_ppt [findHintWord]
  have hmiss : ComputableInPolyTime
      (fun a =>
        (BitString.replaceRow (ℓ a) (c a) (j a)
          (BitString.listRow (ℓ a) (M₁ a * c a + j a * M₂ a + (used a).getD (j a) 0) (w a))
          (BitString.listRow (c a * ℓ a)
            (M₁ a + M₂ a + j a * M₂ a + (used a).getD (j a) 0) (w a)),
        (primary a, (used a).set (j a) ((used a).getD (j a) 0 + 1))))
      encIn encOut := by realize_ppt
  let hitBody : γ → ℕ → List Bool × (List (List Bool) × List ℕ) := fun a i =>
    (BitString.replaceRow (ℓ a) (c a) (j a)
      (BitString.listRow (ℓ a) (M₁ a * c a + j a * M₂ a + (used a).getD (j a) 0) (w a))
      ((primary a).getD i []),
    ((primary a).set i
      (BitString.replaceRow (ℓ a) (c a) (j a) (δ a)
        (BitString.listRow (c a * ℓ a)
          (M₁ a + M₂ a + j a * M₂ a + (used a).getD (j a) 0) (w a))),
      (used a).set (j a) ((used a).getD (j a) 0 + 1)))
  have hhit : ComputableInPolyTime (fun p : γ × ℕ => hitBody p.1 p.2)
      (encProd encIn encUnary) encOut := by realize_ppt [hitBody]
  exact (hfind.optionElimWithInput (body := hitBody) hmiss hhit).of_enc_eq fun a => by
    unfold pianoWordStepDet
    cases findHintWord (ℓ a) (primary a) (j a) (δ a) <;> rfl

/-- Explicit `IsPPT` certificate for `pianoPrivacyDistinguisher` whenever the parameter schedules
are unary polynomial time and `adv` is a uniform strict oracle-PPT adversary. -/
theorem isPPT_pianoPrivacyDistinguisher {c ℓ M₁ M₂ : ℕ → ℕ} {adv : OracleDistinguisher}
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM₁ : ComputableInPolyTime M₁ encUnary encUnary)
    (hM₂ : ComputableInPolyTime M₂ encUnary encUnary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPT encBool (pianoPrivacyDistinguisher c ℓ M₁ M₂ adv) := by
  let encSt : List (List Bool) × List ℕ ↪ List Bool :=
    encProd (encList encBits) (encList encUnary)
  let handler : (ℕ × List Bool) → Unit × List Bool → List (List Bool) × List ℕ →
      ProbComp (List Bool × (List (List Bool) × List ℕ)) :=
    fun caller req st =>
      pianoWordStep (c caller.1) (ℓ caller.1) (M₁ caller.1) (M₂ caller.1) caller.2 req st
  have hhandler : IsPPTOn (encHandlerCall (encProd encUnary encBits) encUnit encSt)
      (encProd encBits encSt) (fun ⟨caller, req, st⟩ => handler caller req st) := by
    dsimp only [handler, pianoWordStep]
    realize_ppt [encHandlerCall]
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List Bool => (BitString.listRows (M₁ p.1) (c p.1 * ℓ p.1) p.2,
        List.replicate (c p.1) 0))
      (encProd encUnary encBits) encSt := by realize_ppt
  have hrun := hadv.run_interpret_preprocess_of_bounded_growth
    (input := encProd encUnary encBits) (operationEncoding := encUnit) (stateEncoding := encSt)
    (handler := handler) (prepare := fun p : ℕ × List Bool => (p.1, [])) (by realize_ppt)
    hhandler hinit (fun _ _ => True) (fun _ => trivial)
    (growth := fun caller _ => 4 * (c caller.1 * ℓ caller.1) + 6)
    (by growth_poly)
    fun ⟨n, w⟩ ⟨⟨⟩, reqWord⟩ ⟨primary, used⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [handler, pianoWordStep] at hres
      split_ifs at hres with hvalid hk
      · supp_cases hres
        exact length_encTableState_pianoWordStepDet_le (c n) (ℓ n) (M₁ n) (M₂ n) w
          (reqWord.length - ℓ n) (List.length_take_of_le hvalid.1) primary used
      · supp_cases hres
        exact Nat.le_add_right _ _
      · supp_cases hres
        exact Nat.le_add_right _ _
  exact (hrun.map (by realize_ppt)).isPPT

private theorem encodePianoServerQuery_replaceInChunk {c ℓ : ℕ} (S : Fin c → BitString ℓ)
    (j : Fin c) (r : BitString ℓ) :
    BitString.replaceRow ℓ c j.val (List.ofFn r) (encodePianoServerQuery S) =
      encodePianoServerQuery (replaceInChunk S j r) := by
  rw [← BitString.flatten_listRows_of_length (BitString.length_replaceRow List.length_ofFn _)]
  unfold BitString.listRows encodePianoServerQuery replaceInChunk
  rw [List.map_range_eq_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [BitString.listRow_replaceRow List.length_ofFn _ i.isLt,
    BitString.listRow_flatten_ofFn (fun k => List.ofFn (S k)) (fun _ => List.length_ofFn) i]
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi, mt Fin.ext hi]

private theorem findHintWord_eq_findHint {c ℓ M₁ : ℕ}
    (T : Fin M₁ → Fin c → BitString ℓ) (x : Fin c × BitString ℓ) :
    findHintWord ℓ (List.ofFn fun i : Fin M₁ => encodePianoServerQuery (T i)) x.1.val
        (List.ofFn x.2) =
      (findHint T x).map Fin.val := by
  unfold findHintWord findHint
  have hrow (i : Fin M₁) :
      BitString.listRow ℓ x.1.val (encodePianoServerQuery (T i)) = List.ofFn (T i x.1) :=
    BitString.listRow_flatten_ofFn (fun j => List.ofFn (T i j)) (fun _ => List.length_ofFn) x.1
  have hzip : (List.ofFn fun i : Fin M₁ => encodePianoServerQuery (T i)).zipIdx =
      (List.finRange M₁).map fun i => (encodePianoServerQuery (T i), i.val) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [hzip, List.find?_map, Option.map_map]
  congr 1
  congr 1
  funext i
  simp [hrow i, List.ofFn_injective.eq_iff]

private def encodeProjState {c ℓ M₁ : ℕ}
    (st : (Fin M₁ → Fin c → BitString ℓ) × (Fin c → ℕ)) : List (List Bool) × List ℕ :=
  (List.ofFn fun i => encodePianoServerQuery (st.1 i), List.ofFn fun j => st.2 j)

private theorem encodeRow_eq_listRow {c ℓ : ℕ} (w : List Bool) (row : ℕ) :
    encodePianoServerQuery
      (fun j : Fin c => BitString.ofList ℓ (BitString.listRow ℓ (row * c + j.val) w)) =
      BitString.listRow (c * ℓ) row w := by
  apply List.ext_getElem (by simp [length_encodePianoServerQuery])
  intro idx hidx _
  rw [length_encodePianoServerQuery] at hidx
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  rw [getElem_encodePianoServerQuery _ hidx, BitString.getElem_listRow hidx]
  change (BitString.listRow ℓ (row * c + idx / ℓ) w).getD (idx % ℓ) false = _
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [Nat.mod_lt idx hℓpos]), Option.getD_some,
    BitString.getElem_listRow (Nat.mod_lt idx hℓpos)]
  congr 1
  have hdiv : idx / ℓ * ℓ + idx % ℓ = idx := by rw [Nat.mul_comm, Nat.div_add_mod]
  calc (row * c + idx / ℓ) * ℓ + idx % ℓ
      = row * (c * ℓ) + (idx / ℓ * ℓ + idx % ℓ) := by ring
    _ = row * (c * ℓ) + idx := by rw [hdiv]

private theorem encodeProjState_decodePianoWord {c ℓ M₁ M₂ : ℕ} (w : List Bool) :
    encodeProjState ((decodePianoWord c ℓ M₁ M₂ w).primarySets, fun _ : Fin c => 0) =
      (BitString.listRows M₁ (c * ℓ) w, List.replicate c 0) := by
  dsimp only [encodeProjState, decodePianoWord]
  refine Prod.ext (List.ext_getElem (by simp) fun i hi _ => ?_)
    (List.ext_getElem (by simp) fun _ _ _ => by simp)
  simp only [List.getElem_ofFn, BitString.listRows, List.getElem_map, List.getElem_range]
  exact encodeRow_eq_listRow w i

private theorem encodeBackupSet_eq_listRow {c ℓ M₁ M₂ : ℕ}
    (w : List Bool) (j : Fin c) (k : Fin M₂) :
    encodePianoServerQuery ((decodePianoWord c ℓ M₁ M₂ w).backupSets j k) =
      BitString.listRow (c * ℓ) (M₁ + M₂ + j.val * M₂ + k.val) w := by
  have heq : (decodePianoWord c ℓ M₁ M₂ w).backupSets j k =
      fun j' : Fin c =>
        BitString.ofList ℓ
          (BitString.listRow ℓ ((M₁ + M₂ + j.val * M₂ + k.val) * c + j'.val) w) := by
    funext j'
    simp only [decodePianoWord]
    congr 2
    ring
  rw [heq]
  exact encodeRow_eq_listRow w _

private theorem pianoSchemeOracle_preserves_tables {c ℓ M₁ M₂ : ℕ}
    (tableDist : ProbComp (PianoTable M₁ M₂ (Fin c) (BitString ℓ)))
    (db : Fin c × BitString ℓ → Bool) (w : List Bool)
    (req : Unit × List Bool) (h : HintTable M₁ M₂ (Fin c) (BitString ℓ))
    (hinv : h.replOffsets = (decodePianoWord c ℓ M₁ M₂ w).replOffsets ∧
      h.backupSets = (decodePianoWord c ℓ M₁ M₂ w).backupSets)
    (a : List Bool) (h' : HintTable M₁ M₂ (Fin c) (BitString ℓ))
    (hmem : (a, h') ∈ (ProbComp.eval (pianoSchemeOracle c ℓ M₁ M₂
      (pianoWithTables M₁ M₂ (Fin c) (BitString ℓ) tableDist) db req h)).support) :
    h'.replOffsets = (decodePianoWord c ℓ M₁ M₂ w).replOffsets ∧
      h'.backupSets = (decodePianoWord c ℓ M₁ M₂ w).backupSets := by
  simp only [pianoSchemeOracle, pianoWithTables, Scheme.ofSeed] at hmem
  cases hdec : decodePianoQuery c ℓ req.2 with
  | none =>
    simp only [hdec] at hmem
    supp_cases hmem
    exact hinv
  | some x =>
    simp only [hdec] at hmem
    supp_cases hmem with ⟨⟨rec, q⟩, -, h₁, hh₁, -, rfl⟩
    have htab := refresh_pianoIdealScheme_tables_eq h x rec _ hh₁
    exact ⟨htab.1.trans hinv.1, htab.2.trans hinv.2⟩

private noncomputable def projectedStep {c ℓ M₁ M₂ : ℕ}
    (repl : Fin c → Fin M₂ → BitString ℓ) (bak : Fin c → Fin M₂ → Fin c → BitString ℓ)
    (req : Unit × List Bool) (st : (Fin M₁ → Fin c → BitString ℓ) × (Fin c → ℕ)) :
    PMF (List Bool × ((Fin M₁ → Fin c → BitString ℓ) × (Fin c → ℕ))) :=
  match decodePianoQuery c ℓ req.2 with
  | some x =>
    if hk : st.2 x.1 < M₂ then
      let idx : Fin M₂ := ⟨st.2 x.1, hk⟩
      let step := pianoStepSets x (st.1, replaceInChunk (bak x.1 idx) x.1 (repl x.1 idx))
      PMF.pure (encodePianoServerQuery step.2,
        (step.1, Function.update st.2 x.1 (st.2 x.1 + 1)))
    else
      (BitString.uniformList (c * ℓ)).map fun q => (q, st)
  | none => PMF.pure ([], st)

private noncomputable def runProjectedOracle {c ℓ M₁ M₂ : ℕ}
    (repl : Fin c → Fin M₂ → BitString ℓ) (bak : Fin c → Fin M₂ → Fin c → BitString ℓ)
    (prog : FunctionOracleComp Unit Bool) (T : Fin M₁ → Fin c → BitString ℓ) (u : Fin c → ℕ) :
    PMF Bool :=
  (ProbOracleComp.runWith (projectedStep repl bak) prog (T, u)).map Prod.fst

private theorem eval_pianoSchemeOracle_eq_projected {c ℓ M₁ M₂ : ℕ}
    (tableDist : ProbComp (PianoTable M₁ M₂ (Fin c) (BitString ℓ)))
    (db : Fin c × BitString ℓ → Bool) (w : List Bool)
    (prog : FunctionOracleComp Unit Bool) (h : HintTable M₁ M₂ (Fin c) (BitString ℓ))
    (hinv : h.replOffsets = (decodePianoWord c ℓ M₁ M₂ w).replOffsets ∧
      h.backupSets = (decodePianoWord c ℓ M₁ M₂ w).backupSets) :
    (ProbComp.eval ((prog.runState
        (pianoSchemeOracle c ℓ M₁ M₂
          (pianoWithTables M₁ M₂ (Fin c) (BitString ℓ) tableDist) db)).run h)).map Prod.fst =
      runProjectedOracle (decodePianoWord c ℓ M₁ M₂ w).replOffsets
        (decodePianoWord c ℓ M₁ M₂ w).backupSets prog h.primarySets h.used := by
  rw [ProbOracleComp.eval_runState, runProjectedOracle]
  refine ProbOracleComp.runWith_map_fst_of_invariant
    (fun q s => ProbComp.eval (pianoSchemeOracle c ℓ M₁ M₂
      (pianoWithTables M₁ M₂ (Fin c) (BitString ℓ) tableDist) db q s))
    (projectedStep (decodePianoWord c ℓ M₁ M₂ w).replOffsets
      (decodePianoWord c ℓ M₁ M₂ w).backupSets)
    (fun s => (s.primarySets, s.used))
    (fun s => s.replOffsets = (decodePianoWord c ℓ M₁ M₂ w).replOffsets ∧
      s.backupSets = (decodePianoWord c ℓ M₁ M₂ w).backupSets)
    (fun q s hs a s' hm => pianoSchemeOracle_preserves_tables tableDist db w q s hs a s' hm)
    (fun q s hs => ?_) prog h hinv
  simp only [pianoSchemeOracle, pianoWithTables, Scheme.ofSeed, projectedStep]
  cases hdec : decodePianoQuery c ℓ q.2 with
  | none => simp [pmf_norm]
  | some x =>
    simp only [pmf_norm]
    have hstep := eval_pianoIdealScheme_query_refresh_proj s x
      (fun qSet => PMF.pure ((), (pianoIdealScheme M₁ M₂ (Fin c) (BitString ℓ)).answer db qSet))
      (fun _ qSet h' => PMF.pure (encodePianoServerQuery qSet, (h'.primarySets, h'.used)))
      (fun _ qSet T' u' => PMF.pure (encodePianoServerQuery qSet, (T', u')))
      (fun _ _ _ _ _ => rfl)
    simp only [PMF.pure_bind] at hstep
    rw [hstep]
    split_ifs with hk
    · simp only [hs.1, hs.2]
    · simp only [← eval_encodePianoServerQuery_uniform, pmf_norm, PMF.map]

private theorem eval_projectedStep_map_encodeProjState {c ℓ M₁ M₂ : ℕ} (w : List Bool)
    (st : (Fin M₁ → Fin c → BitString ℓ) × (Fin c → ℕ)) (req : Unit × List Bool) :
    (projectedStep (decodePianoWord c ℓ M₁ M₂ w).replOffsets
      (decodePianoWord c ℓ M₁ M₂ w).backupSets req st).map
      (fun p => (p.1, encodeProjState p.2)) =
      ProbComp.eval (pianoWordStep c ℓ M₁ M₂ w req (encodeProjState st)) := by
  rcases req with ⟨⟨⟩, reqWord⟩
  simp only [projectedStep, pianoWordStep, decodePianoQuery]
  by_cases hvalid : ℓ ≤ reqWord.length ∧ reqWord.length - ℓ < c ∧ (reqWord.drop ℓ).all id = true
  · rcases hvalid with ⟨h1, h2, h3⟩
    simp only [h1, h2, h3, and_self, ↓reduceDIte, ↓reduceIte, encodeProjState]
    set j : Fin c := ⟨reqWord.length - ℓ, h2⟩
    set δ : BitString ℓ := BitString.ofList ℓ (reqWord.take ℓ)
    have hδ : List.ofFn δ = reqWord.take ℓ :=
      BitString.ofFn_ofList (List.length_take.trans (Nat.min_eq_left h1))
    have hk_eq : (List.ofFn fun j' : Fin c => st.2 j').getD (reqWord.length - ℓ) 0 = st.2 j :=
      List.getD_ofFn_of_lt (fun j' : Fin c => st.2 j') h2 0
    by_cases hk : st.2 j < M₂
    · have hrepl_w : BitString.listRow ℓ (M₁ * c + (reqWord.length - ℓ) * M₂ + st.2 j) w =
          List.ofFn ((decodePianoWord c ℓ M₁ M₂ w).replOffsets j ⟨st.2 j, hk⟩) := by
        rw [decodePianoWord, BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
      have hbak_w : BitString.listRow (c * ℓ) (M₁ + M₂ + (reqWord.length - ℓ) * M₂ + st.2 j) w =
          encodePianoServerQuery ((decodePianoWord c ℓ M₁ M₂ w).backupSets j ⟨st.2 j, hk⟩) :=
        (encodeBackupSet_eq_listRow w j ⟨st.2 j, hk⟩).symm
      have hfind : findHintWord ℓ (List.ofFn fun i => encodePianoServerQuery (st.1 i))
          (reqWord.length - ℓ) (reqWord.take ℓ) = (findHint st.1 (j, δ)).map Fin.val := by
        simpa only [hδ] using findHintWord_eq_findHint st.1 (j, δ)
      simp only [hk_eq, hk, ↓reduceDIte, ↓reduceIte, pianoWordStepDet, hrepl_w, hbak_w, hfind,
        pianoStepSets]
      have hjv : reqWord.length - ℓ = j.val := rfl
      cases hfh : findHint st.1 (j, δ) with
      | some i =>
        simp only [Option.map_some, List.getD_ofFn, ← hδ, hjv,
          encodePianoServerQuery_replaceInChunk, replaceInChunk_self, replaceInChunk_idem,
          pmf_norm, List.set_ofFn]
        refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (congrArg List.ofFn ?_) rfl))
        funext i'
        by_cases hi : i' = i <;> simp [hi]
      | none =>
        simp only [Option.map_none, hjv, encodePianoServerQuery_replaceInChunk, pmf_norm,
          List.set_ofFn]
    · simp only [hk_eq, hk, ↓reduceDIte, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
      rfl
  · simp only [hvalid, ↓reduceIte]
    split_ifs <;> try omega
    all_goals simp_all [pmf_norm]

private theorem runProjectedOracle_eq_pianoWordStep {c ℓ M₁ M₂ : ℕ} (w : List Bool)
    (prog : FunctionOracleComp Unit Bool) (T : Fin M₁ → Fin c → BitString ℓ) (u : Fin c → ℕ) :
    runProjectedOracle (decodePianoWord c ℓ M₁ M₂ w).replOffsets
      (decodePianoWord c ℓ M₁ M₂ w).backupSets prog T u =
      (ProbComp.eval ((prog.runState (pianoWordStep c ℓ M₁ M₂ w)).run
        (encodeProjState (T, u)))).map Prod.fst := by
  rw [runProjectedOracle, ProbOracleComp.eval_runState]
  exact ProbOracleComp.runWith_map_fst_of_invariant _ _ encodeProjState (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => eval_projectedStep_map_encodeProjState w s q)
    prog (T, u) trivial

/-- The real adaptive privacy game for `pianoPRFScheme` equals running `pianoPrivacyDistinguisher`
on `generatorEnsemble (prgFromPRF ...)` (independently of `db`). -/
theorem eval_pianoPRFAdaptiveGame_eq_distinguishingGame
    (family : List Bool → List Bool → List Bool) (c ℓ M₁ M₂ inLen : ℕ → ℕ)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n))
    (db : ∀ n, Fin (c n) × BitString (ℓ n) → Bool) (adv : OracleDistinguisher) (n : ℕ) :
    pianoPRFAdaptiveGame family c ℓ M₁ M₂ inLen pts db adv n =
      distinguishingGame
        (generatorEnsemble (prgFromPRF family (fun m => pianoTableBlocks (c m) (M₁ m) (M₂ m))
          inLen pts) n)
        (pianoPrivacyDistinguisher c ℓ M₁ M₂ adv n) := by
  simp only [pianoPRFAdaptiveGame, pianoPRFScheme, pianoPRFTable, pianoWithTables, Scheme.ofSeed,
    distinguishingGame_eq_bind, generatorEnsemble, pianoPrivacyDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_map, BitString.eval_sampleList]
  simp only [Bind.bind, PMF.bind_map, Function.comp_def]
  congr 1 with seed : 1
  let w := prgFromPRF family (fun m => pianoTableBlocks (c m) (M₁ m) (M₂ m)) inLen pts seed
  have h1 := eval_pianoSchemeOracle_eq_projected
    (pianoPRFTable family c ℓ M₁ M₂ inLen pts n) (db n) w (adv n [])
    (streamPreprocess (db n)
      (decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w).primarySets
      (decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w).replOffsets
      (decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w).backupSets)
    ⟨rfl, rfl⟩
  exact h1.trans (by
    simpa only [streamPreprocess, streamUpTo, encodeProjState_decodePianoWord] using
      runProjectedOracle_eq_pianoWordStep (M₁ := M₁ n) (M₂ := M₂ n) w (adv n [])
        (decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w).primarySets (fun _ => 0))

private theorem runProjectedOracle_congr {c ℓ M₁ M₂ : ℕ}
    {repl₁ repl₂ : Fin c → Fin M₂ → BitString ℓ}
    {bak₁ bak₂ : Fin c → Fin M₂ → Fin c → BitString ℓ}
    (prog : FunctionOracleComp Unit Bool) (T : Fin M₁ → Fin c → BitString ℓ) (u : Fin c → ℕ)
    (hrepl : ∀ j (i : Fin M₂), u j ≤ i.val → repl₁ j i = repl₂ j i)
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    runProjectedOracle repl₁ bak₁ prog T u = runProjectedOracle repl₂ bak₂ prog T u := by
  induction prog using ProbOracleComp.induction generalizing T u with
  | pure b => simp [runProjectedOracle]
  | sample_bind m cont ih =>
    simp only [runProjectedOracle, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    congr 1 with i : 1
    exact ih i T u hrepl hbak
  | query_bind req cont ih =>
    simp only [runProjectedOracle, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      projectedStep, PMF.map_bind]
    cases hdec : decodePianoQuery c ℓ req.2 with
    | none =>
      simp only [PMF.pure_bind]
      exact ih [] T u hrepl hbak
    | some x =>
      dsimp only
      split_ifs with hk
      · have hr : repl₁ x.1 ⟨u x.1, hk⟩ = repl₂ x.1 ⟨u x.1, hk⟩ := hrepl x.1 ⟨u x.1, hk⟩ le_rfl
        have hb : bak₁ x.1 ⟨u x.1, hk⟩ = bak₂ x.1 ⟨u x.1, hk⟩ := hbak x.1 ⟨u x.1, hk⟩ le_rfl
        simp only [hr, hb, PMF.pure_bind]
        exact ih _ _ _ (fun j i hi => hrepl j i (le_of_update_succ_le hi))
          (fun j i hi => hbak j i (le_of_update_succ_le hi))
      · simp only [PMF.bind_map]
        congr 1 with q : 1
        exact ih q T u hrepl hbak

private theorem uniform_runProjectedOracle_eq_sim {c ℓ M₁ M₂ : ℕ}
    (prog : FunctionOracleComp Unit Bool) (u : Fin c → ℕ) :
    ((PMF.uniformOfFintype (Fin M₁ → Fin c → BitString ℓ)).bind fun T =>
      (PMF.uniformOfFintype (Fin c → Fin M₂ → BitString ℓ)).bind fun repl =>
        (PMF.uniformOfFintype (Fin c → Fin M₂ → Fin c → BitString ℓ)).bind fun bak =>
          runProjectedOracle repl bak prog T u) =
      ProbComp.eval (prog.run (pianoSimOracle c ℓ)) := by
  induction prog using ProbOracleComp.induction generalizing u with
  | pure b =>
    simp [runProjectedOracle, ProbOracleComp.run_pure, PMF.bind_const]
  | sample_bind m cont ih =>
    simp only [runProjectedOracle, ProbOracleComp.runWith_sample_bind, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.map_bind]
    pmf_swap with i
    exact ih i u
  | query_bind req cont ih =>
    simp only [runProjectedOracle, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      projectedStep, ProbOracleComp.run_bind, ProbOracleComp.run_query, pianoSimOracle,
      ProbComp.eval_bind, PMF.map_bind]
    cases hdec : decodePianoQuery c ℓ req.2 with
    | none =>
      simp only [PMF.pure_bind, ProbComp.eval_pure]
      exact ih [] u
    | some x =>
      dsimp only
      split_ifs with hk
      · set idx : Fin M₂ := ⟨u x.1, hk⟩
        set u' : Fin c → ℕ := Function.update u x.1 (u x.1 + 1)
        simp only [PMF.pure_bind, BitString.eval_sampleList,
          ← eval_encodePianoServerQuery_uniform]
        have hstep := uniform_bind_pianoStepSets_entry (M₁ := M₁) x idx
          (fun tq repl bak => runProjectedOracle repl bak (cont (encodePianoServerQuery tq.2))
            tq.1 u')
          (fun tq repl bak a => runProjectedOracle_congr _ tq.1 u'
            (update_entry_eq_of_le repl u x.1 hk a) (fun _ _ _ => rfl))
          (fun tq repl bak a => runProjectedOracle_congr _ tq.1 u'
            (fun _ _ _ => rfl) (update_entry_eq_of_le bak u x.1 hk a))
        dsimp only [runProjectedOracle] at hstep
        rw [hstep, PMF.bind_map]
        pmf_swap with q
        dsimp only [Function.comp_apply]
        rw [← ih (encodePianoServerQuery q) u']
        pmf_swap
      · simp only [PMF.bind_map, BitString.eval_sampleList]
        pmf_swap with q
        exact ih q u

/-- On a uniform table word, `pianoPrivacyDistinguisher` matches the stateless ideal simulator
`pianoSimAdaptiveGame` identically. -/
theorem eval_pianoUniformAdaptiveGame_eq_sim (c ℓ M₁ M₂ : ℕ → ℕ)
    (adv : OracleDistinguisher) (n : ℕ) :
    distinguishingGame (BitString.uniformList (pianoTableBlocks (c n) (M₁ n) (M₂ n) * ℓ n))
        (pianoPrivacyDistinguisher c ℓ M₁ M₂ adv n) =
      pianoSimAdaptiveGame c ℓ adv n := by
  have hpoint (w : List Bool) :
      ProbComp.eval (pianoPrivacyDistinguisher c ℓ M₁ M₂ adv n w) =
        let tbl := decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w
        runProjectedOracle tbl.replOffsets tbl.backupSets
          (adv n []) tbl.primarySets (fun _ => 0) := by
    simpa only [pianoPrivacyDistinguisher, ProbComp.eval_map,
      encodeProjState_decodePianoWord] using
      (runProjectedOracle_eq_pianoWordStep (M₁ := M₁ n) (M₂ := M₂ n) w (adv n [])
        (decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n) w).primarySets (fun _ => 0)).symm
  simp only [distinguishingGame_eq_bind, hpoint, pianoSimAdaptiveGame]
  change (BitString.uniformList (pianoTableBlocks (c n) (M₁ n) (M₂ n) * ℓ n)).bind
      ((fun tbl : PianoTable (M₁ n) (M₂ n) (Fin (c n)) (BitString (ℓ n)) =>
        runProjectedOracle tbl.replOffsets tbl.backupSets (adv n []) tbl.primarySets (fun _ => 0)) ∘
        decodePianoWord (c n) (ℓ n) (M₁ n) (M₂ n)) = _
  rw [← PMF.bind_map, eval_decodePianoWord_uniformList]
  simp only [uniformPianoTable, pmf_norm, ProbComp.eval_uniform]
  exact uniform_runProjectedOracle_eq_sim (adv n []) (fun _ => 0)

/-- At an index where the padding widths and the distinguishers agree, `prgFromPRFReduction`
agrees. -/
private theorem prgFromPRFReduction_apply_congr {B inLen ℓ₁ ℓ₂ : ℕ → ℕ}
    (pts : ∀ n, Fin (B n) ↪ BitString (inLen n)) {A₁ A₂ : Distinguisher} {n : ℕ}
    (hℓ : ℓ₁ n = ℓ₂ n) (hA : A₁ n = A₂ n) :
    prgFromPRFReduction B inLen ℓ₁ pts A₁ n = prgFromPRFReduction B inLen ℓ₂ pts A₂ n := by
  funext aux
  unfold prgFromPRFReduction
  rw [hA, hℓ]

/-- With no table blocks at index `n`, the generated word is `[]`, matching the empty uniform
word. -/
private theorem generatorEnsemble_prgFromPRF_of_eq_zero
    {family : List Bool → List Bool → List Bool} {B inLen ℓ : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = ℓ key.length)
    (pts : ∀ n, Fin (B n) ↪ BitString (inLen n)) {n : ℕ} (h0 : B n = 0) :
    generatorEnsemble (prgFromPRF family B inLen pts) n = BitString.uniformList (B n * ℓ n) := by
  have hnil (seed : List Bool) (hseed : seed ∈ (BitString.uniformList n).support) :
      prgFromPRF family B inLen pts seed = [] := by
    rw [← List.length_eq_zero_iff, length_prgFromPRF hlength,
      BitString.length_of_mem_support_uniformList hseed, h0, zero_mul]
  rw [h0, zero_mul, BitString.uniformList_zero, generatorEnsemble,
    PMF.map_congr_on_support _ _ (Function.const _ []) hnil, PMF.map_const]

/-- Word-channel computational adaptive privacy step for PRF-instantiated Piano PIR (toward
[Zhou, Park, Zheng and Shi, Theorems 3.2 and C.1][ZhouParkZhengShi2024], pp. 8–9 & 24–26; not
those theorems, which remain open under #6041): under `PseudorandomFunctionOver inLen ℓ family`,
for unary polynomial-time parameters `(c, M₁, M₂)` and a distinct PRF query-point schedule `pts`
computable in polynomial time from unary `n` (`hpts`, which bounds `inLen n` polynomially whenever
`0 < pianoTableBlocks (c n) (M₁ n) (M₂ n)`), and for every database family `db`, the adaptive
server view in `pianoPRFAdaptiveGame` is computationally indistinguishable from the stateless
uniform simulator `pianoSimAdaptiveGame` against every uniform strict oracle-PPT server
(`IsOraclePPT encBool`). No bound on `ℓ` is assumed: it is computed from the first query point
whenever `0 < pianoTableBlocks (c n) (M₁ n) (M₂ n)`, and both games coincide otherwise.

`pianoPRFAdaptiveGame` interacts through the honest-answer channel `pianoSchemeOracle`, which feeds
`P.answer db q` into `P.refresh` without placing `db` on `adv`'s input tape; its relation to a
malicious-answer channel is argued in prose only (see the module `## Scope`). -/
theorem pianoPRF_adaptivePrivate
    {family : List Bool → List Bool → List Bool} {c ℓ M₁ M₂ inLen : ℕ → ℕ}
    (hfamily : PseudorandomFunctionOver inLen ℓ family)
    (pts : ∀ n, Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) ↪ BitString (inLen n))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hM₁ : ComputableInPolyTime M₁ encUnary encUnary)
    (hM₂ : ComputableInPolyTime M₂ encUnary encUnary)
    (hpts : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) =>
        List.ofFn (pts n i)) encUnary (encList encBits))
    (db : ∀ n, Fin (c n) × BitString (ℓ n) → Bool) :
    Game.Indistinguishable
      (pianoPRFAdaptiveGame family c ℓ M₁ M₂ inLen pts db)
      (pianoSimAdaptiveGame c ℓ)
      (IsOraclePPT encBool) := by
  intro adv hadv
  let ℓ' : ℕ → ℕ := fun n => (family (List.replicate n false)
    ((List.ofFn fun i : Fin (pianoTableBlocks (c n) (M₁ n) (M₂ n)) => List.ofFn (pts n i)).headD
      [])).length
  have hℓ' : ComputableInPolyTime ℓ' encUnary encUnary :=
    prfOutLen_polyTime_of_query hfamily.polyTime ((ComputableInPolyTime.headD []).comp hpts)
      fun _ => rfl
  have hsec := hfamily.secure _ (isOraclePPT_prgFromPRFReduction hpts hℓ'
    (isPPT_pianoPrivacyDistinguisher hc hℓ' hM₁ hM₂ hadv))
  refine negligible_of_le hsec fun n => ?_
  dsimp only
  rw [eval_pianoPRFAdaptiveGame_eq_distinguishingGame,
    ← eval_pianoUniformAdaptiveGame_eq_sim c ℓ M₁ M₂ adv n]
  rcases Nat.eq_zero_or_pos (pianoTableBlocks (c n) (M₁ n) (M₂ n)) with h0 | hpos
  · rw [generatorEnsemble_prgFromPRF_of_eq_zero hfamily.length_eq pts h0, Game.advantage_self]
    positivity
  have hℓn : ℓ' n = ℓ n := by
    simp only [ℓ', List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, hpos,
      ↓reduceDIte, Option.getD_some]
    simpa only [List.length_replicate] using hfamily.length_eq (List.replicate n false)
      (List.ofFn (pts n ⟨0, hpos⟩)) (by simp only [List.length_ofFn, List.length_replicate])
  have hR := prgFromPRFReduction_apply_congr pts hℓn
    (A₁ := pianoPrivacyDistinguisher c ℓ' M₁ M₂ adv)
    (A₂ := pianoPrivacyDistinguisher c ℓ M₁ M₂ adv) (by
      funext w
      simp only [pianoPrivacyDistinguisher, hℓn])
  refine le_of_eq ?_
  rw [← eval_prgRealGame, ← eval_prgIdealGame
    (fun m => pianoTableBlocks (c m) (M₁ m) (M₂ m) * ℓ m)
    (pianoPrivacyDistinguisher c ℓ M₁ M₂ adv) n, advantage_prgFromPRF_eq hfamily.length_eq pts]
  unfold prfRealGame prfIdealGame
  rw [hR]

/-- Canonical-coordinate specialization of `pianoPRF_adaptivePrivate` using `pianoCoordPoints`
whenever `pianoTableBlocks (c n) (M₁ n) (M₂ n) ≤ 2 ^ inLen n`, with `hinLen` bounding `inLen`
polynomially (the `PseudorandomFunctionOver` length disclosure of `assumptions.md`). -/
theorem pianoPRF_adaptivePrivate_canonical
    {family : List Bool → List Bool → List Bool} {c ℓ M₁ M₂ inLen : ℕ → ℕ}
    (hfamily : PseudorandomFunctionOver inLen ℓ family)
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hM₁ : ComputableInPolyTime M₁ encUnary encUnary)
    (hM₂ : ComputableInPolyTime M₂ encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hcap : ∀ n, pianoTableBlocks (c n) (M₁ n) (M₂ n) ≤ 2 ^ inLen n)
    (db : ∀ n, Fin (c n) × BitString (ℓ n) → Bool) :
    Game.Indistinguishable
      (pianoPRFAdaptiveGame family c ℓ M₁ M₂ inLen (pianoCoordPoints c M₁ M₂ inLen hcap) db)
      (pianoSimAdaptiveGame c ℓ)
      (IsOraclePPT encBool) :=
  pianoPRF_adaptivePrivate hfamily (pianoCoordPoints c M₁ M₂ inLen hcap) hc hM₁ hM₂
    (computableInPolyTime_pianoCoordPoints hc hM₁ hM₂ hinLen hcap) db

end AdaptivePrivacy

end Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
