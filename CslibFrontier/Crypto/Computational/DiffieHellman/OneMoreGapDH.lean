/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# The One-More Gap Diffie–Hellman (`OMGapDH`) assumption on decodable prime-order groups

This module defines the interactive word-level One-More Gap Diffie–Hellman (`OMGapDH`) security
game and asymptotic hardness assumption (`DecodablePrimeOrderGroupFamily.OneMoreGapDH`) over a
`DecodablePrimeOrderGroupFamily`, matching the conventions of
`CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/Assumption.lean` (`GapCDH`).

## Game specification

Given a setup law `setup : ℕ → PMF F.Desc`, `oneMoreGapDHGame F setup adv n` samples
`d ← setup n` and a uniform secret exponent `sk ← ZMod (F.order d)` (including `0`, matching
`GapCDH` and `UCOPRF`), gives `adv` the input `⟨n, d, F.encode d (sk • F.generator d)⟩`, and
grants adaptive access to three word-level oracle channels (`OneMoreGapDHOp`):

1. `challenge`: samples a fresh uniform unit `u ← (ZMod (F.order d))ˣ`, appends
   `h_i := u • F.generator d` to the chronological challenge log, and returns `F.encode d h_i`
   (matching the nonzero `H₁` target distribution of `UCOPRF`).
2. `dhEval`: on word `w`, increments `evalCount` by `1` and returns `F.smul (d, sk.val, w)` when
   `F.isElem (d, w) = true` (i.e., `F.encode d (sk • U)` for `w = F.encode d U`) and `[]`
   otherwise.
3. `ddh`: answers fixed-base DDH queries `(U, V)` via `F.ddhFunctionOracle d sk` (returning
   `encBool true` iff `w = encDDHOracleQuery ⟨u, v⟩` with valid `u, v` and `V = sk • U`, without
   incrementing `evalCount`).

The adversary outputs `claims : List OneMoreGapDHClaim` of `(challengeIndex, dhWord)` pairs and
wins (`oneMoreGapDHAccept`) iff all claimed `challengeIndex` values are pairwise distinct,
`evalCount < claims.length`, and every claim satisfies `0 ≤ challengeIndex < challenges.length`
with `dhWord = F.encode d (sk • challenges[challengeIndex])`.

## Main definitions

* `Cslib.Crypto.OneMoreGapDHOp`: three-channel oracle operation type (`.challenge`, `.dhEval`,
  `.ddh`).
* `Cslib.Crypto.OneMoreGapDHInput`, `Cslib.Crypto.encOneMoreGapDHInput`: encoded input
  `(1^n, d, pk)` of a word-level `OMGapDH` adversary.
* `Cslib.Crypto.OneMoreGapDHClaim`, `Cslib.Crypto.encOneMoreGapDHClaim`: output pair
  `(challengeIndex, dhWord)` and its canonical encoding.
* `Cslib.Crypto.queryOMChallenge`, `Cslib.Crypto.queryOMDHEval`, `Cslib.Crypto.queryOMDDH`:
  bounded-reply oracle-call helpers with uniform strict oracle-PPT certificates.
* `Cslib.Crypto.omDHEvalCost`: query cost function counting `.dhEval` oracle calls.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHPublicInput`: public input
  `⟨n, d, F.encode d (sk • g)⟩` handed to a `OneMoreGapDH` adversary.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDHState`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDHAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHOracle`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAccept`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH`: interactive game, concrete
  advantage, and uniform strict oracle-PPT hardness assumption.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHGuessZero`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.gapCDHToOneMoreGapDH`: zero-key guesser and
  certified reduction from `GapCDH` to `OneMoreGapDH`.

## Main results

* `Cslib.Crypto.isOraclePPTOn_queryOMChallenge`, `Cslib.Crypto.isOraclePPTOn_queryOMDHEval`,
  `Cslib.Crypto.isOraclePPTOn_queryOMDDH`: strict oracle-PPT certificates for oracle helpers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.runWith_queryOMChallenge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.runWith_queryOMDHEval_of_isElem`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.runWith_queryOMDDH`: exact oracle step laws.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.negligible_expected_inv_order`:
  exact expected inverse-order success probability of the `1`-challenge zero-key guesser.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_gapCDHToOneMoreGapDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_gapCDHWordGame_le_oneMoreGapDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.gapCDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.wordCDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.cdh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.discreteLog`: `OneMoreGapDH` implies
  `GapCDH`, `WordCDH`, `CDH`, and `DiscreteLog`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  background context for one-more gap Diffie–Hellman in `2HashDH` OPRF security (`OneMoreGapDH`
  here is a uniform strict oracle-PPT word-level assumption novel to this library).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4, p. 434 (`GapCDH` and fixed-base DDH oracle `O_y`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Oracle channels, input/claim records, and query helpers -/

/-- Oracle operations of the interactive word-level One-More Gap Diffie–Hellman (`OMGapDH`) game. -/
inductive OneMoreGapDHOp where
  /-- Sample a fresh uniform nonzero challenge group element `h_i ← (ZMod q)ˣ • g`. -/
  | challenge
  /-- Evaluate `sk • w` on a valid group word `w` and increment `evalCount`. -/
  | dhEval
  /-- Query the fixed-base DDH oracle `O_sk(U, V)` (does not increment `evalCount`). -/
  | ddh
  deriving DecidableEq, Repr

instance : Finite OneMoreGapDHOp :=
  Finite.of_injective
    (fun
      | .challenge => (0 : Fin 3)
      | .dhEval => 1
      | .ddh => 2)
    (by rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | exact absurd h (by decide))

/-- Input `(1^n, d, pk)` of a word-level One-More Gap Diffie–Hellman adversary over `F`: unary
security parameter `n`, group description `d`, and encoded public key `F.encode d (sk • g)`. -/
structure OneMoreGapDHInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the group, its prime order, and its generator. -/
  groupParameters : F.Desc
  /-- Encoded public key `F.encode d (sk • F.generator d)`. -/
  publicKey : List Bool

/-- Encoding of `OneMoreGapDHInput F`: unary `secParam`, `groupParameters` under `F.encDesc`, and
`publicKey` under `encBits`, framed as a nested pair. -/
enc_structure encOneMoreGapDHInput (F : PrimeOrderGroupFamily) : OneMoreGapDHInput F where
  secParam : encUnary, groupParameters : F.encDesc, publicKey : encBits

/-- A single output claim `(challengeIndex, dhWord)` in the One-More Gap Diffie–Hellman game,
pairing a `0`-based index into the chronological challenge log with a candidate word
`F.encode d (sk • h_i)`. -/
structure OneMoreGapDHClaim where
  /-- Chronological `0`-based index of the challenged element in the issued challenge log. -/
  challengeIndex : ℕ
  /-- Candidate encoded Diffie–Hellman evaluation `F.encode d (sk • h_i)`. -/
  dhWord : List Bool
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `OneMoreGapDHClaim`: binary `challengeIndex` framed before
`dhWord`. -/
enc_structure encOneMoreGapDHClaim : OneMoreGapDHClaim where
  challengeIndex : encNat, dhWord : encBits

/-- Request a fresh challenge word from the `OneMoreGapDHOp.challenge` channel, reading up to
`lenBound` reply bits. -/
@[expose] def queryOMChallenge (lenBound : ℕ) : FunctionOracleComp OneMoreGapDHOp (List Bool) :=
  List.take lenBound <$>
    ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool) (.challenge, [])

/-- Evaluate the DH oracle `OneMoreGapDHOp.dhEval` on candidate word `w`, reading up to `lenBound`
reply bits. -/
@[expose] def queryOMDHEval (lenBound : ℕ) (w : List Bool) :
    FunctionOracleComp OneMoreGapDHOp (List Bool) :=
  List.take lenBound <$>
    ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool) (.dhEval, w)

/-- Query the fixed-base DDH oracle `OneMoreGapDHOp.ddh` on candidate element words `(u, v)` and
decode its 1-bit Boolean answer via `Decoder.bool`. -/
@[expose] def queryOMDDH (u v : List Bool) : FunctionOracleComp OneMoreGapDHOp Bool :=
  Decoder.bool.decode <$>
    ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
      (.ddh, encDDHOracleQuery ⟨u, v⟩)

/-- `queryOMChallenge` is uniform strict oracle-PPT whenever `lenBound` is computable in unary
polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryOMChallenge {α : Type} {input : α ↪ List Bool} {lenBound : α → ℕ}
    (hlen : ComputableInPolyTime lenBound input encUnary) :
    IsOraclePPTOn input encBits (fun a => queryOMChallenge (lenBound a)) :=
  IsOraclePPTOn.query_take OneMoreGapDHOp.challenge (ComputableInPolyTime.const []) hlen

/-- `queryOMDHEval` is uniform strict oracle-PPT whenever `lenBound` (unary) and `w` are computable
in polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryOMDHEval {α : Type} {input : α ↪ List Bool} {lenBound : α → ℕ}
    {w : α → List Bool} (hlen : ComputableInPolyTime lenBound input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    IsOraclePPTOn input encBits (fun a => queryOMDHEval (lenBound a) (w a)) :=
  IsOraclePPTOn.query_take OneMoreGapDHOp.dhEval hw hlen

/-- `queryOMDDH` is uniform strict oracle-PPT whenever its two word arguments are computable in
polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryOMDDH {α : Type} {input : α ↪ List Bool} {u v : α → List Bool}
    (hu : ComputableInPolyTime u input encBits) (hv : ComputableInPolyTime v input encBits) :
    IsOraclePPTOn input encBool (fun a => queryOMDDH (u a) (v a)) := by
  have hreq := (encDDHOracleQuery_mk_polyTime hu hv).encoding_comp
  have htake : IsOraclePPTOn input encBits (fun a =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
          (.ddh, encDDHOracleQuery ⟨u a, v a⟩)) :=
    IsOraclePPTOn.query_take OneMoreGapDHOp.ddh hreq (ComputableInPolyTime.const 1)
  refine (IsOraclePPTOn.map htake Decoder.bool.computableInPolyTime).congr
    fun a State oracle s => ?_
  have hhead : ∀ w : List Bool, Decoder.bool.decode (List.take 1 w) = Decoder.bool.decode w := by
    intro w; cases w <;> rfl
  simp only [queryOMDDH, Functor.map_map, hhead]

/-! ### `.dhEval` query cost function and query-budget lemmas -/

/-- Query cost counting `1` per `.dhEval` query and `0` on other channels. -/
@[expose] def omDHEvalCost : OneMoreGapDHOp × List Bool → ℕ
  | (.dhEval, _) => 1
  | _ => 0

/-- `queryOMChallenge` makes exactly `1` external query. -/
theorem isQueryBounded_queryOMChallenge (lenBound : ℕ) :
    ProbOracleComp.IsQueryBounded (queryOMChallenge lenBound) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (OneMoreGapDHOp.challenge, []))

/-- `queryOMDHEval` makes exactly `1` external query. -/
theorem isQueryBounded_queryOMDHEval (lenBound : ℕ) (w : List Bool) :
    ProbOracleComp.IsQueryBounded (queryOMDHEval lenBound w) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (OneMoreGapDHOp.dhEval, w))

/-- `queryOMDDH` makes exactly `1` external query. -/
theorem isQueryBounded_queryOMDDH (u v : List Bool) :
    ProbOracleComp.IsQueryBounded (queryOMDDH u v) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (OneMoreGapDHOp.ddh, encDDHOracleQuery ⟨u, v⟩))

/-- `queryOMChallenge` has `.dhEval` cost `0`. -/
theorem isCostBounded_omDHEval_queryOMChallenge (lenBound : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) omDHEvalCost)
      (queryOMChallenge lenBound) 0 := by
  rw [queryOMChallenge, OracleComp.isCostBounded_map_iff]
  exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) omDHEvalCost)
    (Sum.inr (OneMoreGapDHOp.challenge, []))).mono (by simp [omDHEvalCost])

/-- `queryOMDHEval` has `.dhEval` cost `1`. -/
theorem isCostBounded_omDHEval_queryOMDHEval (lenBound : ℕ) (w : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) omDHEvalCost)
      (queryOMDHEval lenBound w) 1 := by
  rw [queryOMDHEval, OracleComp.isCostBounded_map_iff]
  exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) omDHEvalCost)
    (Sum.inr (OneMoreGapDHOp.dhEval, w))).mono (by simp [omDHEvalCost])

/-- `queryOMDDH` has `.dhEval` cost `0`. -/
theorem isCostBounded_omDHEval_queryOMDDH (u v : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) omDHEvalCost) (queryOMDDH u v) 0 := by
  rw [queryOMDDH, OracleComp.isCostBounded_map_iff]
  exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) omDHEvalCost)
    (Sum.inr (OneMoreGapDHOp.ddh, encDDHOracleQuery ⟨u, v⟩))).mono (by simp [omDHEvalCost])

/-! ### One-More Gap Diffie–Hellman oracle, game, and hardness assumption -/

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Stateful challenger state for `oneMoreGapDHOracle`: chronological list of issued nonzero
challenge group elements and count of `dhEval` queries answered. -/
structure OneMoreGapDHState (d : F.Desc) : Type where
  /-- Chronological list of issued challenge group elements `h_0, h_1, …`. -/
  challenges : List (F.Carrier d) := []
  /-- Number of `dhEval` oracle queries made by the adversary. -/
  evalCount : ℕ := 0

/-- A word-level One-More Gap Diffie–Hellman adversary over `F` maps
`OneMoreGapDHInput F.toPrimeOrderGroupFamily` to a list of `OneMoreGapDHClaim` pairs using private
coins and adaptive access to `OneMoreGapDHOp`. -/
abbrev OneMoreGapDHAdversary : Type :=
  OneMoreGapDHInput F.toPrimeOrderGroupFamily →
    FunctionOracleComp OneMoreGapDHOp (List OneMoreGapDHClaim)

/-- Stateful PMF oracle for `oneMoreGapDHExperiment`:
* `.challenge`: samples uniform `u : (ZMod (F.order d))ˣ`, appends `u • F.generator d` to
  `st.challenges`, and returns `F.encode d (u • F.generator d)`.
* `.dhEval`: increments `st.evalCount` and returns `F.smul (d, sk.val, w)` when `F.isElem (d, w)`
  holds (`[]` otherwise).
* `.ddh`: returns `F.ddhFunctionOracle d sk w` without incrementing `st.evalCount`. -/
@[expose] noncomputable def oneMoreGapDHOracle (d : F.Desc) (sk : ZMod (F.order d)) :
    OneMoreGapDHOp × List Bool → StateT (F.OneMoreGapDHState d) PMF (List Bool)
  | (.challenge, _), st =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        (F.encode d (u • F.generator d),
          { st with challenges := st.challenges ++ [u • F.generator d] })
  | (.dhEval, w), st =>
      PMF.pure (if F.isElem (d, w) then F.smul (d, sk.val, w) else [],
        { st with evalCount := st.evalCount + 1 })
  | (.ddh, w), st =>
      PMF.pure (F.ddhFunctionOracle d sk w, st)

/-- Acceptance predicate for the One-More Gap Diffie–Hellman game: claimed challenge indices are
pairwise distinct, strictly more claims are output than `dhEval` queries were made, and every claim
matches `F.encode d (sk • challenges[c.challengeIndex])`. -/
@[expose] def oneMoreGapDHAccept (d : F.Desc) (sk : ZMod (F.order d))
    (st : F.OneMoreGapDHState d) (claims : List OneMoreGapDHClaim) : Bool :=
  decide ((claims.map OneMoreGapDHClaim.challengeIndex).Nodup ∧ st.evalCount < claims.length) &&
    claims.all fun c =>
      match st.challenges[c.challengeIndex]? with
      | some h => c.dhWord == F.encode d (sk • h)
      | none => false

/-- Characterization of `oneMoreGapDHAccept = true`. -/
theorem oneMoreGapDHAccept_eq_true_iff (d : F.Desc) (sk : ZMod (F.order d))
    (st : F.OneMoreGapDHState d) (claims : List OneMoreGapDHClaim) :
    F.oneMoreGapDHAccept d sk st claims = true ↔
      (claims.map OneMoreGapDHClaim.challengeIndex).Nodup ∧
        st.evalCount < claims.length ∧
        ∀ c ∈ claims, ∃ h : F.Carrier d,
          st.challenges[c.challengeIndex]? = some h ∧ c.dhWord = F.encode d (sk • h) := by
  simp only [oneMoreGapDHAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun c => imp_congr_right fun _ => ?_
  cases hget : st.challenges[c.challengeIndex]? with
  | none => simp
  | some h => simp [beq_iff_eq]

/-- Executing `queryOMChallenge lenBound` against `oneMoreGapDHOracle` when `F.elemLenBound d ≤
lenBound` returns the exact encoded uniform nonzero challenge element and appends it to
`st.challenges`. -/
theorem runWith_queryOMChallenge (d : F.Desc) (sk : ZMod (F.order d)) {lenBound : ℕ}
    (hlen : F.elemLenBound d ≤ lenBound) (st : F.OneMoreGapDHState d) :
    ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk) (queryOMChallenge lenBound) st =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        (F.encode d (u • F.generator d),
          { st with challenges := st.challenges ++ [u • F.generator d] }) := by
  simp only [queryOMChallenge, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapDHOracle, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  congr 1
  funext u
  rw [List.take_of_length_le ((F.length_encode_le_elemLenBound d _).trans hlen)]

/-- Executing `queryOMDHEval lenBound w` against `oneMoreGapDHOracle` on a valid group word `w`
when `F.elemLenBound d ≤ lenBound` returns `F.smul (d, sk.val, w)` and increments `st.evalCount`. -/
theorem runWith_queryOMDHEval_of_isElem (d : F.Desc) (sk : ZMod (F.order d)) {lenBound : ℕ}
    (hlen : F.elemLenBound d ≤ lenBound) {w : List Bool} (hw : F.isElem (d, w) = true)
    (st : F.OneMoreGapDHState d) :
    ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk) (queryOMDHEval lenBound w) st =
      PMF.pure (F.smul (d, sk.val, w), { st with evalCount := st.evalCount + 1 }) := by
  obtain ⟨U, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hw
  simp only [queryOMDHEval, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapDHOracle, hw, ↓reduceIte, PMF.pure_map, Prod.map, id_eq]
  rw [List.take_of_length_le ((F.length_smul_encode_le_elemLenBound d sk.val U).trans hlen)]

/-- Executing `queryOMDDH u v` against `oneMoreGapDHOracle` decides `F.ddhOraclePred d sk u v`
without modifying the state. -/
@[simp] theorem runWith_queryOMDDH (d : F.Desc) (sk : ZMod (F.order d)) (u v : List Bool)
    (st : F.OneMoreGapDHState d) :
    ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk) (queryOMDDH u v) st =
      PMF.pure (F.ddhOraclePred d sk u v, st) := by
  simp only [queryOMDDH, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapDHOracle, ddhFunctionOracle_encDDHOracleQuery, PMF.pure_map, Prod.map, id_eq,
    Decoder.bool.decode_enc]

/-- Public input `⟨n, d, F.encode d (sk • F.generator d)⟩` handed to a `OneMoreGapDH` adversary. -/
abbrev oneMoreGapDHPublicInput (n : ℕ) (d : F.Desc) (sk : ZMod (F.order d)) :
    OneMoreGapDHInput F.toPrimeOrderGroupFamily :=
  ⟨n, d, F.encode d (sk • F.generator d)⟩

/-- Single-group One-More Gap Diffie–Hellman experiment for descriptor `d`: sample uniform
`sk : ZMod (F.order d)`, run `adv (F.oneMoreGapDHPublicInput n d sk)` against
`oneMoreGapDHOracle d sk`, and evaluate `oneMoreGapDHAccept`. -/
@[expose] noncomputable def oneMoreGapDHExperiment (d : F.Desc) (adv : F.OneMoreGapDHAdversary)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
    (ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk)
      (adv (F.oneMoreGapDHPublicInput n d sk)) {}).map fun (claims, st) =>
        F.oneMoreGapDHAccept d sk st claims

/-- Asymptotic One-More Gap Diffie–Hellman game for group setup law `setup`. -/
@[expose] noncomputable def oneMoreGapDHGame (setup : ℕ → PMF F.Desc)
    (adv : F.OneMoreGapDHAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d => F.oneMoreGapDHExperiment d adv n

/-- Concrete winning probability (advantage) of `adv` in `oneMoreGapDHGame setup adv n`. -/
@[expose] noncomputable def oneMoreGapDHAdvantage (setup : ℕ → PMF F.Desc)
    (adv : F.OneMoreGapDHAdversary) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (F.oneMoreGapDHGame setup adv n)

/-- **Uniform One-More Gap Diffie–Hellman assumption (`OneMoreGapDH`)**, novel to this library:
for a `DecodablePrimeOrderGroupFamily` `F` and arbitrary setup law `setup : ℕ → PMF F.Desc`,
every uniform strict oracle-PPT adversary (`IsOraclePPTOn (encOneMoreGapDHInput …)
(encList encOneMoreGapDHClaim)`) given `(1^n, d, sk • g)` and adaptive access to the nonzero
challenge oracle (`challenge`), DH evaluation oracle (`dhEval`), and fixed-base `sk`-DDH oracle
(`ddh`) wins `oneMoreGapDHGame` with only negligible probability.

This formalizes a uniform strict oracle-PPT, word-level counterpart of the interactive one-more
gap Diffie–Hellman assumption used for `2HashDH` OPRF security (background context in
[JareckiKiayiasKrawczyk2014], locator not verified):
* The secret key `sk` is drawn uniformly from all of `ZMod (F.order d)` (including `0`, matching
  `GapCDH` and `UCOPRF`), while `challenge` draws nonzero elements from `(ZMod (F.order d))ˣ • g`.
* The DDH oracle is the fixed-base oracle `O_sk(U, V) = decide (V = sk • U)` reused from
  `GapCDH.Assumption` (`ddhFunctionOracle`).
* `setup` is an arbitrary `ℕ → PMF F.Desc` (matching `DiscreteLog`, `CDH`, `DDH`, and `GapCDH`).

**Relation to standard assumptions:** implies `DecodablePrimeOrderGroupFamily.GapCDH`,
`PrimeOrderGroupFamily.WordCDH`, `PrimeOrderGroupFamily.CDH`, and
`PrimeOrderGroupFamily.DiscreteLog` (`OneMoreGapDH.gapCDH`, `OneMoreGapDH.wordCDH`,
`OneMoreGapDH.cdh`, `OneMoreGapDH.discreteLog`), and implies negligible expected inverse group
order (`OneMoreGapDH.negligible_expected_inv_order`).

**Plausibility:** over prime-order groups where Gap-CDH is hard and group order grows
superpolynomially, independent random targets `h_0, h_1, …` admit no known polynomial-time
algorithm that leverages `q` adaptive evaluations of `w ↦ sk • w` and `O_sk` to evaluate `q + 1`
distinct targets. The assumption fails for every fixed group descriptor `fun _ => PMF.pure d`
(witnessed by `not_oneMoreGapDH_const` via `oneMoreGapDHGuessZero`). -/
@[expose] def OneMoreGapDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ adv : F.OneMoreGapDHAdversary,
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      (encList encOneMoreGapDHClaim) adv →
      Negligible fun n => F.oneMoreGapDHAdvantage setup adv n

/-! ### Zero-key guesser (`1 / order` baseline) and fixed-group refutation -/

/-- Uniform strict oracle-PPT `1`-challenge, `0`-`dhEval` adversary guessing `sk = 0`: requests one
challenge element and outputs `[⟨0, F.encode d 0⟩]`, winning iff `sk = 0` (probability `1 / q`). -/
@[expose] noncomputable def oneMoreGapDHGuessZero : F.OneMoreGapDHAdversary := fun inp => do
  let _ ← queryOMChallenge 0
  return [⟨0, F.encode inp.groupParameters 0⟩]

/-- `oneMoreGapDHGuessZero` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_oneMoreGapDHGuessZero :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      (encList encOneMoreGapDHClaim) F.oneMoreGapDHGuessZero := by
  let encIn := encOneMoreGapDHInput F.toPrimeOrderGroupFamily
  have hq : IsOraclePPTOn encIn encBits (fun _ => queryOMChallenge 0) :=
    isOraclePPTOn_queryOMChallenge (ComputableInPolyTime.const 0)
  have hdesc : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool => p.1.groupParameters)
      (encProd encIn encBits) F.encDesc := by
    fun_prop
  have hzero : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        F.encode p.1.groupParameters 0)
      (encProd encIn encBits) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hdesc
  have hclaim : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        (⟨0, F.encode p.1.groupParameters 0⟩ : OneMoreGapDHClaim))
      (encProd encIn encBits) encOneMoreGapDHClaim :=
    encOneMoreGapDHClaim_mk_polyTime (ComputableInPolyTime.const 0) hzero
  have hlist : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        ([⟨0, F.encode p.1.groupParameters 0⟩] : List OneMoreGapDHClaim))
      (encProd encIn encBits) (encList encOneMoreGapDHClaim) :=
    ComputableInPolyTime.cons' hclaim (ComputableInPolyTime.const ([] : List OneMoreGapDHClaim))
  exact hq.bind_with hlist.isOraclePPTOn

private theorem oneMoreGapDHExperiment_guessZero_apply_true (d : F.Desc) (n : ℕ) :
    F.oneMoreGapDHExperiment d F.oneMoreGapDHGuessZero n true = (F.order d : ℝ≥0∞)⁻¹ := by
  have hinner (sk : ZMod (F.order d)) :
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk)
        (F.oneMoreGapDHGuessZero ⟨n, d, F.encode d (sk • F.generator d)⟩) {}).map
          fun (claims, st) => F.oneMoreGapDHAccept d sk st claims) =
        PMF.pure (decide (sk = 0)) := by
    simp only [oneMoreGapDHGuessZero, queryOMChallenge, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      oneMoreGapDHOracle, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (decide (sk = 0))) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    have hsmul : (F.encode d 0 == F.encode d (sk • (u • F.generator d))) = decide (sk = 0) := by
      have hu : u • F.generator d ≠ 0 := by
        intro h0
        rw [Units.smul_def, smul_eq_zero] at h0
        exact h0.elim u.ne_zero (F.generator_ne_zero d)
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eq_comm,
        (F.encode_injective d).eq_iff, smul_eq_zero, or_iff_left hu]
    simp [oneMoreGapDHAccept, hsmul]
  simp only [oneMoreGapDHExperiment, hinner, PMF.bind_apply, PMF.pure_apply,
    PMF.uniformOfFintype_apply, ZMod.card]
  rw [tsum_eq_single (0 : ZMod (F.order d))]
  · simp
  · intro sk hsk
    simp [hsk]

/-- Exact success probability of `oneMoreGapDHGuessZero`: the expected inverse group order
`(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem oneMoreGapDHAdvantage_guessZero (setup : ℕ → PMF F.Desc) (n : ℕ) :
    F.oneMoreGapDHAdvantage setup F.oneMoreGapDHGuessZero n =
      (∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  simp only [oneMoreGapDHAdvantage, Game.succProbability, oneMoreGapDHGame, PMF.bind_apply,
    F.oneMoreGapDHExperiment_guessZero_apply_true]

/-- On a fixed group `d`, `oneMoreGapDHGuessZero` wins with exact probability `(F.order d)⁻¹`. -/
theorem oneMoreGapDHAdvantage_guessZero_const (d : F.Desc) (n : ℕ) :
    F.oneMoreGapDHAdvantage (fun _ => PMF.pure d) F.oneMoreGapDHGuessZero n =
      (F.order d : ℝ≥0)⁻¹ := by
  rw [F.oneMoreGapDHAdvantage_guessZero, tsum_eq_single d]
  · simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  · intro d' hd'
    simp [PMF.pure_apply, hd']

/-- Under `OneMoreGapDH`, the expected inverse group order is negligible. -/
theorem OneMoreGapDH.negligible_expected_inv_order {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (h : F.OneMoreGapDH setup) :
    Negligible fun n => (∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  (h F.oneMoreGapDHGuessZero F.isOraclePPTOn_oneMoreGapDHGuessZero).congr fun n =>
    F.oneMoreGapDHAdvantage_guessZero setup n

/-! ### Certified reduction from `GapCDH` to `OneMoreGapDH` -/

/-- Certified reduction lifting any `GapCDHAdversary` to a `OneMoreGapDHAdversary` making `1`
`.challenge` query, `0` `.dhEval` queries, and forwarding every DDH query to `.ddh`. -/
@[expose] noncomputable def gapCDHToOneMoreGapDH (adversary : F.GapCDHAdversary) :
    F.OneMoreGapDHAdversary := fun inp => do
  let chal ← queryOMChallenge (F.elemLenBound inp.groupParameters)
  (fun guess => [⟨0, guess⟩]) <$> OracleComp.interpret
    (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      (fun req : Unit × List Bool =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
            (.ddh, req.2)))
    (adversary ⟨inp.secParam, inp.groupParameters, chal, inp.publicKey⟩)

/-- `gapCDHToOneMoreGapDH` preserves uniform strict oracle-PPT. -/
theorem isOraclePPTOn_gapCDHToOneMoreGapDH {adversary : F.GapCDHAdversary}
    (hA : IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      (encList encOneMoreGapDHClaim) (F.gapCDHToOneMoreGapDH adversary) := by
  let encIn := encOneMoreGapDHInput F.toPrimeOrderGroupFamily
  have hdesc : ComputableInPolyTime
      (fun inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily => inp.groupParameters)
      encIn F.encDesc := by
    fun_prop
  have hchal : IsOraclePPTOn encIn encBits
      (fun inp => queryOMChallenge (F.elemLenBound inp.groupParameters)) :=
    isOraclePPTOn_queryOMChallenge (F.computableInPolyTime_elemLenBound hdesc)
  have hprep : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        (⟨p.1.secParam, p.1.groupParameters, p.2, p.1.publicKey⟩ :
          GapCDHInput F.toPrimeOrderGroupFamily))
      (encProd encIn encBits) (encGapCDHInput F.toPrimeOrderGroupFamily) := by
    have hsec : ComputableInPolyTime
        (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool => p.1.secParam)
        (encProd encIn encBits) encUnary := by fun_prop
    have hd : ComputableInPolyTime
        (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool => p.1.groupParameters)
        (encProd encIn encBits) F.encDesc := by fun_prop
    have hpk : ComputableInPolyTime
        (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool => p.1.publicKey)
        (encProd encIn encBits) encBits := by fun_prop
    have hch : ComputableInPolyTime
        (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool => p.2)
        (encProd encIn encBits) encBits := by fun_prop
    exact encGapCDHInput_mk_polyTime F.toPrimeOrderGroupFamily hsec hd hch hpk
  have hfwd : IsOraclePPTOn (encProd encUnit encBits) encBits
      (fun req : Unit × List Bool =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
            (.ddh, req.2)) :=
    IsOraclePPTOn.query_take OneMoreGapDHOp.ddh (ComputableInPolyTime.snd encUnit encBits)
      (ComputableInPolyTime.const 1)
  have hstep : IsOraclePPTOn
      (encStatelessHandlerCall (encProd encIn encBits) encUnit) encBits
      (fun x => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
          (.ddh, x.2.2)) :=
    hfwd.preprocess (ComputableInPolyTime.snd (encProd encIn encBits) (encProd encUnit encBits))
  have hsim : IsOraclePPTOn (encProd encIn encBits) encBits (fun p =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (fun req : Unit × List Bool =>
            List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
                (.ddh, req.2)))
        (adversary ⟨p.1.secParam, p.1.groupParameters, p.2, p.1.publicKey⟩)) :=
    hA.interpret_preprocess_open hprep hstep
  have hwrap : ComputableInPolyTime
      (fun w : List Bool => ([⟨0, w⟩] : List OneMoreGapDHClaim))
      encBits (encList encOneMoreGapDHClaim) :=
    ComputableInPolyTime.cons'
      (encOneMoreGapDHClaim_mk_polyTime (ComputableInPolyTime.const 0) ComputableInPolyTime.id')
      (ComputableInPolyTime.const ([] : List OneMoreGapDHClaim))
  exact hchal.bind_with (hsim.map hwrap)

private theorem runWith_forwardGapDDH (d : F.Desc) (sk : ZMod (F.order d)) {α : Type}
    (prog : FunctionOracleComp Unit α) (st : F.OneMoreGapDHState d) :
    ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (fun req : Unit × List Bool =>
              List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : OneMoreGapDHOp × List Bool => List Bool)
                  (.ddh, req.2)))
          prog) st =
      (prog.run (fun req => pure (F.ddhFunctionOracle d sk req.2))).eval.map fun a => (a, st) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, ProbOracleComp.run_pure]
  | query_bind q cont ih =>
    rcases q with len | ⟨_, req⟩
    · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_map, PMF.map_bind,
        Function.comp_def, ih]
    · have hlen : (F.ddhFunctionOracle d sk req).length = 1 := by
        simp [ddhFunctionOracle, encBool]
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, oneMoreGapDHOracle, List.take_of_length_le hlen.le,
        PMF.pure_map, PMF.pure_bind, Prod.map, id_eq, ProbOracleComp.run, ProbComp.eval_bind,
        ProbComp.eval_pure, ih]

private theorem gapCDH_fixed_b_le_unit_sum (d : F.Desc) (f : ZMod (F.order d) → ℝ≥0∞)
    (hf : ∀ a, f a ≤ 1) :
    (∑' a : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) a * f a) ≤
      (∑' u : (ZMod (F.order d))ˣ,
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u * f (u : ZMod (F.order d))) +
        (F.order d : ℝ≥0∞)⁻¹ := by
  have hinv_le : (F.order d : ℝ≥0∞)⁻¹ ≤ (Fintype.card (ZMod (F.order d))ˣ : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr
      (ZMod.card_units_eq_totient (F.order d) ▸ Nat.totient_le _))
  rw [tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (F.order d))), add_comm,
    tsum_fintype]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_bij (fun (u : (ZMod (F.order d))ˣ) _ => (u : ZMod (F.order d)))
        (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun a ha => ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun u _ => by
      simp only [PMF.uniformOfFintype_apply, ZMod.card]
      exact mul_le_mul_of_nonneg_right hinv_le zero_le
  · simp only [PMF.uniformOfFintype_apply, ZMod.card]
    exact (mul_le_mul_of_nonneg_left (hf 0) zero_le).trans_eq (mul_one _)

private theorem gapCDHWordGame_le_oneMoreGapDH_ennreal (setup : ℕ → PMF F.Desc)
    (adversary : F.GapCDHAdversary) (n : ℕ) :
    F.gapCDHWordGame setup adversary n true ≤
      F.oneMoreGapDHGame setup (F.gapCDHToOneMoreGapDH adversary) n true +
        F.oneMoreGapDHGame setup F.oneMoreGapDHGuessZero n true := by
  simp only [gapCDHWordGame, Game.withSetup, oneMoreGapDHGame,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  rw [← mul_add, F.oneMoreGapDHExperiment_guessZero_apply_true d n]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  simp only [oneMoreGapDHExperiment, oneMoreGapDHPublicInput, PMF.bind_apply]
  let g : ZMod (F.order d) → ZMod (F.order d) → ℝ≥0∞ := fun a b =>
    ((adversary ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
      (fun req => pure (F.ddhFunctionOracle d b req.2))).eval.bind
        (fun guess => PMF.pure (decide (guess = F.encode d ((a * b) • F.generator d)))) true
  have hred (sk : ZMod (F.order d)) :
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d sk)
        (F.gapCDHToOneMoreGapDH adversary ⟨n, d, F.encode d (sk • F.generator d)⟩) {}).map
          fun (claims, st) => F.oneMoreGapDHAccept d sk st claims) true =
      ∑' u : (ZMod (F.order d))ˣ,
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u * g (u : ZMod (F.order d)) sk := by
    simp only [gapCDHToOneMoreGapDH, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      F.runWith_queryOMChallenge d sk le_rfl, F.runWith_forwardGapDDH d sk,
      PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_apply]
    refine tsum_congr fun u => congrArg (_ * ·) ?_
    have hacc : ∀ guess : List Bool,
        F.oneMoreGapDHAccept d sk
            { challenges := [(u : ZMod (F.order d)) • F.generator d], evalCount := 0 }
            [⟨0, guess⟩] =
          decide (guess = F.encode d (((u : ZMod (F.order d)) * sk) • F.generator d)) := by
      intro guess
      simp only [oneMoreGapDHAccept, List.map_cons, List.map_nil, List.nodup_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.zero_lt_one, decide_true, List.all_cons, List.all_nil,
        List.getElem?_cons_zero, Bool.and_true, Bool.true_and, smul_smul,
        mul_comm sk (u : ZMod (F.order d))]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    simp only [g, Function.comp_def, Prod.map, id_eq, List.nil_append, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Units.smul_def, hacc]
  simp_rw [hred]
  rw [show (∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
        ∑' u : (ZMod (F.order d))ˣ,
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u * g (u : ZMod (F.order d)) b) +
        (F.order d : ℝ≥0∞)⁻¹ =
      ∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
        ((∑' u : (ZMod (F.order d))ˣ,
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u * g (u : ZMod (F.order d)) b) +
          (F.order d : ℝ≥0∞)⁻¹) by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]]
  exact tsum_le_tsum fun b => mul_le_mul_of_nonneg_left
    (F.gapCDH_fixed_b_le_unit_sum d (fun a => g a b) (fun _ => PMF.coe_le_one _ _)) zero_le

/-- Concrete bound reducing word-level `GapCDH` to `OneMoreGapDH` plus the `1 / order` zero-key
baseline (`oneMoreGapDHGuessZero`). -/
theorem succProbability_gapCDHWordGame_le_oneMoreGapDH (setup : ℕ → PMF F.Desc)
    (adversary : F.GapCDHAdversary) (n : ℕ) :
    Game.succProbability (F.gapCDHWordGame setup adversary n) ≤
      F.oneMoreGapDHAdvantage setup (F.gapCDHToOneMoreGapDH adversary) n +
        F.oneMoreGapDHAdvantage setup F.oneMoreGapDHGuessZero n := by
  have hne : F.oneMoreGapDHGame setup (F.gapCDHToOneMoreGapDH adversary) n true +
      F.oneMoreGapDHGame setup F.oneMoreGapDHGuessZero n true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
  exact (ENNReal.toNNReal_mono hne
    (F.gapCDHWordGame_le_oneMoreGapDH_ennreal setup adversary n)).trans_eq
    (ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))

/-- Uniform one-more gap Diffie–Hellman hardness implies `GapCDH`. -/
theorem OneMoreGapDH.gapCDH {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.OneMoreGapDH setup) : F.GapCDH setup := by
  intro adversary hA
  exact negligible_of_le
    ((h (F.gapCDHToOneMoreGapDH adversary) (F.isOraclePPTOn_gapCDHToOneMoreGapDH hA)).add
      (h F.oneMoreGapDHGuessZero F.isOraclePPTOn_oneMoreGapDHGuessZero))
    (F.succProbability_gapCDHWordGame_le_oneMoreGapDH setup adversary)

/-- Uniform one-more gap Diffie–Hellman hardness implies `WordCDH`. -/
theorem OneMoreGapDH.wordCDH {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.OneMoreGapDH setup) : F.toPrimeOrderGroupFamily.WordCDH setup :=
  h.gapCDH.wordCDH

/-- Uniform one-more gap Diffie–Hellman hardness implies `CDH`. -/
theorem OneMoreGapDH.cdh {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.OneMoreGapDH setup) : F.toPrimeOrderGroupFamily.CDH setup :=
  h.gapCDH.cdh

/-- Uniform one-more gap Diffie–Hellman hardness implies `DiscreteLog`. -/
theorem OneMoreGapDH.discreteLog {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.OneMoreGapDH setup) : F.toPrimeOrderGroupFamily.DiscreteLog setup :=
  h.gapCDH.discreteLog

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
