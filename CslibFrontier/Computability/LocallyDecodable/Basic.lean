/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.PMF.Expect

/-!
# Locally decodable codes

A code `C : (ι → Bool) → P → Γ` encodes messages, bit strings indexed by `ι`, as words over the
alphabet `Γ` indexed by the positions `P`. A **local decoder** `A : LocalDecoder ι P Γ` is, for
each message index `i`, a program with private coins (`ProbOracleComp`) that queries positions of
a received word and guesses the bit `i` of the message. The queries are genuine oracle calls, so
the decoder may be adaptive, and its query budget is the library's
`ProbOracleComp.IsQueryBounded`: on every path, whatever its coins and the symbols read.

* `IsLocalDecoder C q δ ε A`: `A` makes at most `q` queries and, from every word `y` within
  Hamming distance `δ |P|` of the codeword `C x`, outputs each bit `x i` with probability at least
  `1 / 2 + ε` [KatzTrevisan2000]. This is [Kerenidis and de Wolf, Definition 1 and
  Appendix B][KerenidisDeWolf2004] (numbering of arXiv:quant-ph/0208062v2), except that the
  decoder here may be adaptive; [Yekhanin, Definition 2.1][Yekhanin2012] also allows adaptive
  decoders and writes the success probability as `1 - ε`.
* `IsSmoothDecoder C q c ε A`: `A` makes at most `q` queries non-adaptively (`IsNonadaptive q`),
  decodes the codewords themselves with probability at least `1 / 2 + ε`, and on codewords reads
  each position at most `c / |P|` times in expectation (`Code.expectedReads`, an
  `OracleComp.expectedCost`). Smooth codes in [Kerenidis and de Wolf, Definition 3]
  [KerenidisDeWolf2004], after [KatzTrevisan2000], have non-adaptive decoders and bound the
  probability of querying each position by `c / |P|`. A position that is read is read at least
  once, so the expected-reads bound here implies that read-probability bound; the two coincide for
  decoders that never read a position twice, such as one-query decoders.

The received word is the oracle: `Code.decodeLaw program y` answers the private coins uniformly
and each query `j` by `y j`. A decoder whose expected reads do not depend on the received word
has oblivious reads (`Code.HasObliviousReads`); every non-adaptive decoder
(`Code.nonadaptive`), which draws its queries and its decision rule before reading anything, is
one (`Code.hasObliviousReads_nonadaptive`).

## Main definitions

* `Cslib.Code.LocalDecoder`: decoders querying a received word.
* `Cslib.Code.decodeLaw`, `Cslib.Code.decodeTraceLaw`, `Cslib.Code.expectedReads`: the output
  distribution, the joint `(queryTrace, result)` distribution, and the expected number of reads of
  a position, against a received word.
* `Cslib.Code.IsLocalDecoder`, `Cslib.Code.IsLocallyDecodable`: `(q, δ, ε)` local decoding.
* `Cslib.Code.IsSmoothDecoder`, `Cslib.Code.IsSmoothCode`: `(q, c, ε)` non-adaptive smooth decoding.
* `Cslib.Code.HasObliviousReads`: reads that do not depend on the received word.
* `Cslib.Code.readAll`, `Cslib.Code.nonadaptive`, `Cslib.Code.NonadaptivePlan`,
  `Cslib.Code.nonadaptivePlan`, `Cslib.Code.IsNonadaptive`:
  non-adaptive decoders, query plans, and behavioral non-adaptivity.

## Main results

* `Cslib.Code.sum_expectedReads_le`: a decoder making `q` queries reads `q` positions in
  expectation.
* `Cslib.Code.decodeLaw_nonadaptive`, `Cslib.Code.expectedReads_nonadaptive`: the output law and
  the reads of a non-adaptive decoder.
* `Cslib.Code.expectedReads_nonadaptive_of_uniform`: a non-adaptive decoder whose queries are each
  uniform reads every position `q / |P|` times in expectation.

## References

* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004], numbering of arXiv:quant-ph/0208062v2
* [S. Yekhanin, *Locally decodable codes*][Yekhanin2012]
-/

public section

open scoped ENNReal

namespace Cslib.Code

open OracleComp ProbOracleComp Probability

/-- A local decoder for messages indexed by `ι` from words over the alphabet `Γ` indexed by the
positions `P`: for each message index `i`, a program with private coins that queries positions of
the received word and guesses the bit `i` of the message. -/
abbrev LocalDecoder (ι P Γ : Type) := ι → ProbOracleComp (fun _ : P => Γ) Bool

variable {ι P Γ α : Type}

/-- The handler answering private coins uniformly and a query of the position `j` by `y j`. -/
noncomputable abbrev functionOracle (y : P → Γ) :
    (q : ℕ ⊕ P) → PMF (probOracleSpec (fun _ : P => Γ) q) :=
  sumHandler ProbComp.unifOracle fun j => PMF.pure (y j)

/-- The output distribution of a program with private coins run against the received word `y`. -/
noncomputable def decodeLaw (program : ProbOracleComp (fun _ : P => Γ) α) (y : P → Γ) : PMF α :=
  evalWith (functionOracle y) program

/-- The joint distribution of `(queriesMadeInOrder, result)` when running `program` against the
received word `y`. -/
@[expose] noncomputable def decodeTraceLaw {α : Type} :
    ProbOracleComp (fun _ : P => Γ) α → (P → Γ) → PMF (List P × α)
  | .pure a, _ => PMF.pure ([], a)
  | .liftBind (.inl n) cont, y =>
    (ProbComp.unifOracle n).bind fun c => decodeTraceLaw (cont c) y
  | .liftBind (.inr j) cont, y =>
    (decodeTraceLaw (cont (y j)) y).map fun p => (j :: p.1, p.2)

/-- The cost of a call that reads the position `j`; private coins are free. -/
def readCost [DecidableEq P] (j : P) : ℕ ⊕ P → ℝ≥0∞ :=
  Sum.elim 0 fun j' => if j' = j then 1 else 0

/-- The expected number of times `program`, run against the received word `y`, reads the
position `j`. -/
noncomputable def expectedReads [DecidableEq P] (program : ProbOracleComp (fun _ : P => Γ) α)
    (y : P → Γ) (j : P) : ℝ≥0∞ :=
  expectedCost (functionOracle y) (readCost j) program

@[simp] theorem readCost_inl [DecidableEq P] (j : P) (n : ℕ) : readCost j (.inl n) = 0 := by
  rw [readCost]
  rfl

@[simp] theorem readCost_inr [DecidableEq P] (j j' : P) :
    readCost j (.inr j') = if j' = j then 1 else 0 := by
  rw [readCost]
  rfl

theorem decodeLaw_eq (program : ProbOracleComp (fun _ : P => Γ) α) (y : P → Γ) :
    decodeLaw program y = evalWith (functionOracle y) program := by
  rw [decodeLaw.eq_def]

theorem expectedReads_eq [DecidableEq P] (program : ProbOracleComp (fun _ : P => Γ) α)
    (y : P → Γ) (j : P) :
    expectedReads program y j = expectedCost (functionOracle y) (readCost j) program := by
  rw [expectedReads.eq_def]

/-- The program reads each position equally often in expectation against every received word. -/
def HasObliviousReads [DecidableEq P] (program : ProbOracleComp (fun _ : P => Γ) α) : Prop :=
  ∀ y y' j, expectedReads program y j = expectedReads program y' j

theorem hasObliviousReads_iff [DecidableEq P] {program : ProbOracleComp (fun _ : P => Γ) α} :
    HasObliviousReads program ↔
      ∀ y y' j, expectedReads program y j = expectedReads program y' j := by
  rw [HasObliviousReads]

/-- A program with oblivious reads reads each position as often against `y` as against `y'`. -/
theorem HasObliviousReads.expectedReads_eq [DecidableEq P]
    {program : ProbOracleComp (fun _ : P => Γ) α} (h : HasObliviousReads program)
    (y y' : P → Γ) (j : P) : expectedReads program y j = expectedReads program y' j :=
  hasObliviousReads_iff.mp h y y' j

/-! ### Non-adaptive query plans -/

/-- A deterministic non-adaptive query plan making at most `q` queries: slot `k` queries `j` when
`queries k = some j` and is skipped when `queries k = none`, and `decide` computes the output bit
from the symbols read. -/
structure NonadaptivePlan (P Γ : Type) (q : ℕ) where
  /-- Position queried in each of the `q` slots, or `none` to skip the slot. -/
  queries : Fin q → Option P
  /-- Deterministic decision rule applied to the symbols read. -/
  decide : (Fin q → Option Γ) → Bool

namespace NonadaptivePlan

variable {q : ℕ}

instance [Finite P] [Finite Γ] : Finite (NonadaptivePlan P Γ q) := by
  refine Finite.of_injective (fun plan => (plan.queries, plan.decide)) fun a b h => ?_
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- Evaluate a non-adaptive query plan against a received word `y`. -/
@[expose] def eval (plan : NonadaptivePlan P Γ q) (y : P → Γ) : Bool :=
  plan.decide fun k => (plan.queries k).map y

/-- The set of positions queried by a non-adaptive query plan. -/
def querySet [DecidableEq P] (plan : NonadaptivePlan P Γ q) : Finset P :=
  Finset.univ.biUnion fun k => (plan.queries k).toFinset

theorem mem_querySet_iff [DecidableEq P] (plan : NonadaptivePlan P Γ q) (j : P) :
    j ∈ plan.querySet ↔ ∃ k, plan.queries k = some j := by
  simp [querySet]

theorem card_querySet_le [DecidableEq P] (plan : NonadaptivePlan P Γ q) :
    plan.querySet.card ≤ q := by
  calc
    plan.querySet.card ≤ ∑ k : Fin q, (plan.queries k).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin q, 1 := Finset.sum_le_sum fun k _ => by cases plan.queries k <;> simp
    _ = q := by simp

/-- The output of a non-adaptive plan depends only on the received word on its query set. -/
theorem eval_eq_of_eqOn [DecidableEq P] (plan : NonadaptivePlan P Γ q) {y y' : P → Γ}
    (h : ∀ j ∈ plan.querySet, y j = y' j) : plan.eval y = plan.eval y' := by
  simp only [eval]
  refine congrArg plan.decide (funext fun k => ?_)
  cases hk : plan.queries k with
  | none => rfl
  | some j => exact congrArg some (h j ((mem_querySet_iff plan j).mpr ⟨k, hk⟩))

/-- Evaluate a non-adaptive plan given only the symbols on its query set. -/
def restrictEval [DecidableEq P] (plan : NonadaptivePlan P Γ q)
    (w : plan.querySet → Γ) : Bool :=
  plan.decide fun k =>
    match hk : plan.queries k with
    | none => none
    | some j => some (w ⟨j, (mem_querySet_iff plan j).mpr ⟨k, hk⟩⟩)

theorem restrictEval_restrict [DecidableEq P] (plan : NonadaptivePlan P Γ q) (y : P → Γ) :
    plan.restrictEval (plan.querySet.restrict y) = plan.eval y := by
  simp only [restrictEval, eval]
  congr 1
  funext k
  split <;> simp_all [Finset.restrict]

/-- Convert a fixed-tuple non-adaptive decision `(Q, output)` into a `NonadaptivePlan`. -/
def ofTuple (Q : Fin q → P) (output : (Fin q → Γ) → Bool) :
    NonadaptivePlan P Γ q where
  queries k := some (Q k)
  decide vals :=
    if h : ∀ k, (vals k).isSome then output fun k => (vals k).get (h k) else false

@[simp] theorem queries_ofTuple (Q : Fin q → P) (output : (Fin q → Γ) → Bool) (k : Fin q) :
    (ofTuple Q output).queries k = some (Q k) := by
  rfl

theorem eval_ofTuple (Q : Fin q → P) (output : (Fin q → Γ) → Bool) (y : P → Γ) :
    (ofTuple Q output).eval y = output (y ∘ Q) := by
  simp only [eval, ofTuple, Option.map_some, Option.isSome_some, Option.get_some]
  split_ifs with h
  · rfl
  · exact absurd (fun _ => trivial) h

end NonadaptivePlan

section NonadaptivePlanDef

variable {q : ℕ}

/-- Query a single optional position: `none` makes no query. -/
private def readOption (o : Option P) : ProbOracleComp (fun _ : P => Γ) (Option Γ) :=
  match o with
  | none => pure none
  | some j => some <$> ProbOracleComp.query j

/-- Query `q` optional positions in order, returning the optional symbols read. -/
private def readAllOption :
    {q : ℕ} → (Fin q → Option P) → ProbOracleComp (fun _ : P => Γ) (Fin q → Option Γ)
  | 0, _ => pure Fin.elim0
  | _ + 1, Q => do
    let a ← readOption (Q 0)
    let rest ← readAllOption (Fin.tail Q)
    pure (Fin.cons a rest)

/-- Run a distribution over non-adaptive query plans as a local-decoder program. -/
def nonadaptivePlan (planLaw : ProbComp (NonadaptivePlan P Γ q)) :
    ProbOracleComp (fun _ : P => Γ) Bool := do
  let plan ← sample planLaw
  let answers ← readAllOption plan.queries
  pure (plan.decide answers)

/-- `program` is non-adaptive of query budget `q` when it makes at most `q` queries on every path
(`IsQueryBounded q`) and there is a distribution over `q`-slot `NonadaptivePlan`s with the exact
same joint `(queryTrace, output)` law (`decodeTraceLaw`) against every word. -/
@[expose] def IsNonadaptive (q : ℕ)
    (program : ProbOracleComp (fun _ : P => Γ) Bool) : Prop :=
  program.IsQueryBounded q ∧
    ∃ planLaw : ProbComp (NonadaptivePlan P Γ q),
      ∀ y, decodeTraceLaw program y = decodeTraceLaw (nonadaptivePlan planLaw) y

end NonadaptivePlanDef

section Defs

variable [Fintype P]

/-- `A` is a `(q, δ, ε)` local decoder for the code `C`: it makes at most `q` queries, and from
every word within Hamming distance `δ |P|` of the codeword of `x` it outputs each bit of `x` with
probability at least `1 / 2 + ε`. This is [Kerenidis and de Wolf, Definition 1 and
Appendix B][KerenidisDeWolf2004] (arXiv:quant-ph/0208062v2), with adaptive decoders allowed.

For `δ < 0` and `Nonempty P`, the radius is negative, so the query bound alone suffices.
For empty `P`, the radius is zero for every `δ` and correctness still applies to the empty word. -/
structure IsLocalDecoder [DecidableEq Γ] (C : (ι → Bool) → P → Γ) (q : ℕ) (δ ε : ℝ)
    (A : LocalDecoder ι P Γ) : Prop where
  /-- Each bit is decoded with at most `q` queries on every path. -/
  isQueryBounded : ∀ i, (A i).IsQueryBounded q
  /-- Every bit is recovered from every word close to the codeword. -/
  correct : ∀ x y i, (hammingDist y (C x) : ℝ) ≤ δ * Fintype.card P →
    1 / 2 + ε ≤ (decodeLaw (A i) y (x i)).toReal

/-- `A` is a `(q, c, ε)` smooth decoder for the code `C` ([Kerenidis and de Wolf, Definition 3]
[KerenidisDeWolf2004] (arXiv:quant-ph/0208062v2), after [KatzTrevisan2000]): it makes at most `q`
queries non-adaptively (`IsNonadaptive q`), outputs each bit of `x` from the codeword of `x` with
probability at least `1 / 2 + ε`, and on codewords reads each position at most `c / |P|` times in
expectation. Expected reads upper-bound per-position query probability, so the read-probability
clause of the source definition follows. -/
structure IsSmoothDecoder [DecidableEq P] (C : (ι → Bool) → P → Γ) (q : ℕ) (c ε : ℝ)
    (A : LocalDecoder ι P Γ) : Prop where
  /-- Each bit is decoded with at most `q` queries on every path. -/
  isQueryBounded : ∀ i, (A i).IsQueryBounded q
  /-- Each bit is decoded non-adaptively. -/
  isNonadaptive : ∀ i, IsNonadaptive q (A i)
  /-- Every bit is recovered from the codeword. -/
  correct : ∀ x i, 1 / 2 + ε ≤ (decodeLaw (A i) (C x) (x i)).toReal
  /-- On codewords, no position is read more than `c / |P|` times in expectation. -/
  smooth : ∀ x i j, (expectedReads (A i) (C x) j).toReal ≤ c / Fintype.card P

/-- The code `C` is a `(q, δ, ε)` locally decodable code: it has a `(q, δ, ε)` local decoder. -/
def IsLocallyDecodable [DecidableEq Γ] (C : (ι → Bool) → P → Γ) (q : ℕ) (δ ε : ℝ) : Prop :=
  ∃ A, IsLocalDecoder C q δ ε A

/-- The code `C` is a `(q, c, ε)` smooth code: it has a `(q, c, ε)` smooth decoder. -/
def IsSmoothCode [DecidableEq P] (C : (ι → Bool) → P → Γ) (q : ℕ) (c ε : ℝ) : Prop :=
  ∃ A, IsSmoothDecoder C q c ε A

theorem isLocallyDecodable_iff [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ} :
    IsLocallyDecodable C q δ ε ↔ ∃ A, IsLocalDecoder C q δ ε A := by
  rw [IsLocallyDecodable]

theorem isSmoothCode_iff [DecidableEq P] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε : ℝ} :
    IsSmoothCode C q c ε ↔ ∃ A, IsSmoothDecoder C q c ε A := by
  rw [IsSmoothCode]

theorem IsLocalDecoder.isLocallyDecodable [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ}
    {δ ε : ℝ} {A : LocalDecoder ι P Γ} (hA : IsLocalDecoder C q δ ε A) :
    IsLocallyDecodable C q δ ε :=
  isLocallyDecodable_iff.mpr ⟨A, hA⟩

theorem IsSmoothDecoder.isSmoothCode [DecidableEq P] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε : ℝ}
    {A : LocalDecoder ι P Γ} (hA : IsSmoothDecoder C q c ε A) : IsSmoothCode C q c ε :=
  isSmoothCode_iff.mpr ⟨A, hA⟩

end Defs

/-! ### The output law -/

section Law

variable (y : P → Γ)

@[simp] theorem decodeLaw_pure (a : α) :
    decodeLaw (pure a : ProbOracleComp (fun _ : P => Γ) α) y = PMF.pure a := by
  rw [decodeLaw_eq, evalWith_pure]

@[simp] theorem decodeLaw_bind {β : Type} (program : ProbOracleComp (fun _ : P => Γ) α)
    (next : α → ProbOracleComp (fun _ : P => Γ) β) :
    decodeLaw (program >>= next) y = (decodeLaw program y).bind fun a => decodeLaw (next a) y := by
  simp only [decodeLaw_eq, evalWith_bind]

@[simp] theorem decodeLaw_map {β : Type} (f : α → β)
    (program : ProbOracleComp (fun _ : P => Γ) α) :
    decodeLaw (f <$> program) y = (decodeLaw program y).map f := by
  simp only [decodeLaw_eq, evalWith_map]

@[simp] theorem decodeLaw_query (j : P) :
    decodeLaw (ProbOracleComp.query (spec := fun _ : P => Γ) j) y = PMF.pure (y j) := by
  rw [decodeLaw_eq]
  exact OracleComp.evalWith_query _ _

/-- A private coin of `n` bits is uniform. A rewrite lemma, used with `rw`: `simp` does not match
the call `OracleComp.query (.inl n)` at the index type of `probOracleSpec`. -/
theorem decodeLaw_query_inl (n : ℕ) :
    decodeLaw (OracleComp.query (spec := probOracleSpec fun _ : P => Γ) (.inl n)) y =
      ProbComp.unifOracle n := by
  rw [decodeLaw_eq]
  exact evalWith_query _ _

/-- A query of the position `j` is answered by `y j`. A rewrite lemma, used with `rw`, like
`decodeLaw_query_inl`. -/
theorem decodeLaw_query_inr (j : P) :
    decodeLaw (OracleComp.query (spec := probOracleSpec fun _ : P => Γ) (.inr j)) y =
      PMF.pure (y j) := by
  rw [decodeLaw_eq]
  exact evalWith_query _ _

@[simp] theorem decodeLaw_sample (program : ProbComp α) :
    decodeLaw (sample (spec := fun _ : P => Γ) program) y = ProbComp.eval program := by
  rw [decodeLaw_eq, ProbOracleComp.sample, OracleComp.evalWith_substitute,
    ProbComp.eval_eq_evalWith]
  simp only [OracleComp.evalWith_query]

/-- The probabilities of the two outputs of a decoder add up to one. -/
theorem toReal_decodeLaw_add_not (program : ProbOracleComp (fun _ : P => Γ) Bool) (b : Bool) :
    (decodeLaw program y b).toReal + (decodeLaw program y (!b)).toReal = 1 := by
  have h := (decodeLaw program y).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  cases b
  · rw [Bool.not_false, add_comm, h, ENNReal.toReal_one]
  · rw [Bool.not_true, h, ENNReal.toReal_one]

@[simp] theorem decodeTraceLaw_pure (a : α) :
    decodeTraceLaw (pure a : ProbOracleComp (fun _ : P => Γ) α) y = PMF.pure ([], a) := by
  change decodeTraceLaw (.pure a) y = _
  rw [decodeTraceLaw]

@[simp] theorem decodeTraceLaw_bind {β : Type} (program : ProbOracleComp (fun _ : P => Γ) α)
    (next : α → ProbOracleComp (fun _ : P => Γ) β) :
    decodeTraceLaw (program >>= next) y =
      (decodeTraceLaw program y).bind fun p =>
        (decodeTraceLaw (next p.2) y).map fun q => (p.1 ++ q.1, q.2) := by
  induction program with
  | pure a =>
    change decodeTraceLaw (next a) y = (PMF.pure ([], a)).bind _
    simp only [PMF.pure_bind, List.nil_append, Prod.mk.eta]
    exact (PMF.map_id _).symm
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      change ((ProbComp.unifOracle n).bind fun c => decodeTraceLaw (cont c >>= next) y) =
        ((ProbComp.unifOracle n).bind fun c => decodeTraceLaw (cont c) y).bind _
      rw [PMF.bind_bind]
      exact congrArg _ (funext fun c => ih c)
    | inr j =>
      change (decodeTraceLaw (cont (y j) >>= next) y).map (fun p => (j :: p.1, p.2)) =
        ((decodeTraceLaw (cont (y j)) y).map (fun p => (j :: p.1, p.2))).bind _
      rw [ih (y j), PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun p => ?_)
      rw [PMF.map_comp]
      rfl

@[simp] theorem decodeTraceLaw_map {β : Type} (f : α → β)
    (program : ProbOracleComp (fun _ : P => Γ) α) :
    decodeTraceLaw (f <$> program) y =
      (decodeTraceLaw program y).map fun p => (p.1, f p.2) := by
  rw [← bind_pure_comp, decodeTraceLaw_bind]
  simp only [decodeTraceLaw_pure, PMF.pure_map, List.append_nil]
  rfl

@[simp] theorem decodeTraceLaw_query (j : P) :
    decodeTraceLaw (ProbOracleComp.query (spec := fun _ : P => Γ) j) y =
      PMF.pure ([j], y j) := by
  rw [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.lift, decodeTraceLaw]
  exact PMF.pure_map (fun p : List P × Γ => (j :: p.1, p.2)) ([], y j)

theorem decodeTraceLaw_query_inl (n : ℕ) :
    decodeTraceLaw (OracleComp.query (spec := probOracleSpec fun _ : P => Γ) (.inl n)) y =
      (ProbComp.unifOracle n).map ([], ·) := by
  rw [OracleComp.query, PFunctor.FreeM.lift, decodeTraceLaw]
  rfl

@[simp] theorem decodeTraceLaw_sample (program : ProbComp α) :
    decodeTraceLaw (sample (spec := fun _ : P => Γ) program) y =
      (ProbComp.eval program).map ([], ·) := by
  induction program with
  | pure a =>
    change decodeTraceLaw (pure a) y = (ProbComp.eval (pure a)).map ([], ·)
    rw [decodeTraceLaw_pure, ProbComp.eval_pure, PMF.pure_map]
  | liftBind n cont ih =>
    change (ProbComp.unifOracle n).bind (fun c => decodeTraceLaw (sample (cont c)) y) =
      (ProbComp.eval (OracleComp.query n >>= cont)).map ([], ·)
    rw [ProbComp.eval_bind, ProbComp.eval_eq_evalWith (OracleComp.query n),
      OracleComp.evalWith_query, PMF.map_bind]
    exact congrArg _ (funext ih)

theorem map_snd_decodeTraceLaw (program : ProbOracleComp (fun _ : P => Γ) α) :
    (decodeTraceLaw program y).map Prod.snd = decodeLaw program y := by
  induction program with
  | pure a =>
    change (decodeTraceLaw (pure a) y).map Prod.snd = decodeLaw (pure a) y
    rw [decodeTraceLaw_pure, PMF.pure_map, decodeLaw_pure]
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      change ((ProbComp.unifOracle n).bind fun c => decodeTraceLaw (cont c) y).map Prod.snd =
        decodeLaw (OracleComp.query (.inl n) >>= cont) y
      rw [PMF.map_bind, decodeLaw_bind, decodeLaw_query_inl]
      exact congrArg _ (funext ih)
    | inr j =>
      change ((decodeTraceLaw (cont (y j)) y).map fun p => (j :: p.1, p.2)).map Prod.snd =
        decodeLaw (OracleComp.query (.inr j) >>= cont) y
      rw [PMF.map_comp, decodeLaw_bind, decodeLaw_query_inr, PMF.pure_bind]
      exact ih (y j)

theorem decodeLaw_eq_of_decodeTraceLaw_eq
    {program program' : ProbOracleComp (fun _ : P => Γ) α}
    (h : decodeTraceLaw program y = decodeTraceLaw program' y) :
    decodeLaw program y = decodeLaw program' y := by
  rw [← map_snd_decodeTraceLaw, ← map_snd_decodeTraceLaw, h]

end Law

/-! ### Expected reads -/

section Reads

variable [DecidableEq P]

theorem sum_readCost [Fintype P] :
    ∑ j, readCost (P := P) j = fun q => ((Sum.elim (fun _ => 0) (fun _ => 1) q : ℕ) : ℝ≥0∞) := by
  funext q
  cases q with
  | inl n => simp [readCost]
  | inr j' => simp [readCost, Finset.sum_apply]

/-- A decoder making at most `q` queries reads at most `q` positions in expectation. -/
theorem sum_expectedReads_le [Fintype P] {program : ProbOracleComp (fun _ : P => Γ) α} {q : ℕ}
    (hq : program.IsQueryBounded q) (y : P → Γ) : ∑ j, expectedReads program y j ≤ q := by
  simp only [expectedReads_eq]
  rw [← expectedCost_sum, sum_readCost]
  exact expectedCost_le_of_isCostBounded _ hq

/-- A decoder making at most `q` queries reads each position at most `q` times in expectation. -/
theorem expectedReads_le {program : ProbOracleComp (fun _ : P => Γ) α} {q : ℕ}
    (hq : program.IsQueryBounded q) (y : P → Γ) (j : P) : expectedReads program y j ≤ q := by
  refine (expectedCost_mono _ ?_ program).trans
      (expectedCost_le_of_isCostBounded (functionOracle y) hq)
  rintro (_ | j')
  · simp [readCost]
  by_cases h : j' = j <;> simp [readCost, h]

theorem expectedReads_ne_top {program : ProbOracleComp (fun _ : P => Γ) α} {q : ℕ}
    (hq : program.IsQueryBounded q) (y : P → Γ) (j : P) : expectedReads program y j ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) (expectedReads_le hq y j)

theorem expectedReads_eq_tsum_decodeTraceLaw (program : ProbOracleComp (fun _ : P => Γ) α)
    (y : P → Γ) (j : P) :
    expectedReads program y j = ∑' p, decodeTraceLaw program y p * (p.1.count j : ℝ≥0∞) := by
  induction program with
  | pure a =>
    change expectedReads (pure a) y j =
      ∑' p, decodeTraceLaw (pure a) y p * (p.1.count j : ℝ≥0∞)
    rw [expectedReads_eq, expectedCost_pure, decodeTraceLaw_pure,
      tsum_eq_single ([], a) fun p hp => by rw [PMF.pure_apply_of_ne _ _ hp, zero_mul]]
    simp
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      change expectedReads (OracleComp.query (.inl n) >>= cont) y j =
        ∑' p, ((ProbComp.unifOracle n).bind fun c => decodeTraceLaw (cont c) y) p *
          (p.1.count j : ℝ≥0∞)
      rw [expectedReads_eq, expectedCost_query_bind, readCost_inl, zero_add,
        Probability.PMF.tsum_bind_mul]
      exact tsum_congr fun c => congrArg _ (by rw [← expectedReads_eq]; exact ih c)
    | inr j' =>
      change expectedReads (OracleComp.query (.inr j') >>= cont) y j =
        ∑' p, ((decodeTraceLaw (cont (y j')) y).map fun p => (j' :: p.1, p.2)) p *
          (p.1.count j : ℝ≥0∞)
      rw [expectedReads_eq, expectedCost_query_bind, readCost_inr,
        Probability.PMF.tsum_map_mul]
      have hpure : ∑' a, functionOracle y (.inr j') a * expectedCost (functionOracle y) (readCost j)
          (cont a) = expectedReads (cont (y j')) y j := by
        change ∑' a, PMF.pure (y j') a * _ = _
        rw [tsum_eq_single (y j') fun a ha => by rw [PMF.pure_apply_of_ne _ _ ha, zero_mul],
          PMF.pure_apply_self, one_mul, expectedReads_eq]
      rw [hpure, ih (y j')]
      have hcount (l : List P) :
          (((j' :: l).count j : ℕ) : ℝ≥0∞) =
            (if j' = j then 1 else 0) + (l.count j : ℝ≥0∞) := by
        rw [List.count_cons, Nat.cast_add, add_comm]
        by_cases hjj : j' = j <;> simp [hjj]
      simp_rw [hcount, mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem expectedReads_eq_of_decodeTraceLaw_eq
    {program program' : ProbOracleComp (fun _ : P => Γ) α} {y : P → Γ}
    (h : decodeTraceLaw program y = decodeTraceLaw program' y) (j : P) :
    expectedReads program y j = expectedReads program' y j := by
  rw [expectedReads_eq_tsum_decodeTraceLaw, expectedReads_eq_tsum_decodeTraceLaw, h]

end Reads

/-! ### Non-adaptive decoders -/

/-- Read the positions `Q 0, …, Q (q - 1)` in order, returning the symbols read. -/
def readAll : {q : ℕ} → (Fin q → P) → ProbOracleComp (fun _ : P => Γ) (Fin q → Γ)
  | 0, _ => pure Fin.elim0
  | _ + 1, Q => do
    let a ← ProbOracleComp.query (Q 0)
    let rest ← readAll (Fin.tail Q)
    pure (Fin.cons a rest)

/-- The non-adaptive decoder that draws a random string `r` from `coins`, reads the positions
`Q r k` for `k < q`, and outputs `output r` of the symbols read. -/
def nonadaptive {R : Type} {q : ℕ} (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) : ProbOracleComp (fun _ : P => Γ) Bool := do
  let r ← sample coins
  let a ← readAll (Q r)
  pure (output r a)

section Nonadaptive

variable {R : Type} {q : ℕ}

theorem isQueryBounded_readAll (Q : Fin q → P) :
    (readAll (Γ := Γ) Q).IsQueryBounded q := by
  induction q with
  | zero => exact .pure _ 0
  | succ _ ih => exact ((IsQueryBounded.query (Q 0)).bind fun _ =>
      (ih (Fin.tail Q)).bind fun _ => .pure _ 0).mono (by omega)

theorem isQueryBounded_nonadaptive (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) : (nonadaptive coins Q output).IsQueryBounded q := by
  unfold nonadaptive
  simpa only [Nat.zero_add, Nat.add_zero] using
    (IsQueryBounded.sample (spec := fun _ : P => Γ) coins).bind fun r =>
      (isQueryBounded_readAll (Γ := Γ) (Q r)).bind fun a => .pure (output r a) 0

@[simp] theorem decodeLaw_readAll (Q : Fin q → P) (y : P → Γ) :
    decodeLaw (readAll Q) y = PMF.pure (y ∘ Q) := by
  induction q with
  | zero =>
    rw [readAll, decodeLaw_pure]
    congr 1 with k : 1
    exact k.elim0
  | succ q ih =>
    simp only [readAll, decodeLaw_bind, decodeLaw_query, PMF.pure_bind, ih, decodeLaw_pure]
    congr 1
    exact Fin.cons_self_tail (y ∘ Q)

theorem decodeLaw_nonadaptive (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) (y : P → Γ) :
    decodeLaw (nonadaptive coins Q output) y =
      (ProbComp.eval coins).map fun r => output r (y ∘ Q r) := by
  simp only [nonadaptive, decodeLaw_bind, decodeLaw_sample, decodeLaw_readAll, PMF.pure_bind,
    decodeLaw_pure]
  rfl

@[simp] theorem expectedReads_query [DecidableEq P] (j' : P) (y : P → Γ) (j : P) :
    expectedReads (ProbOracleComp.query (spec := fun _ : P => Γ) j') y j =
      if j' = j then 1 else 0 := by
  rw [expectedReads_eq, ProbOracleComp.query, expectedCost_query]
  rfl

theorem expectedReads_bind [DecidableEq P] {β : Type}
    (program : ProbOracleComp (fun _ : P => Γ) α) (next : α → ProbOracleComp (fun _ : P => Γ) β)
    (y : P → Γ) (j : P) :
    expectedReads (program >>= next) y j =
      expectedReads program y j + ∑' a, decodeLaw program y a * expectedReads (next a) y j := by
  simp only [expectedReads_eq, decodeLaw_eq, expectedCost_bind]

@[simp] theorem expectedReads_pure [DecidableEq P] (a : α) (y : P → Γ) (j : P) :
    expectedReads (pure a : ProbOracleComp (fun _ : P => Γ) α) y j = 0 := by
  rw [expectedReads_eq, expectedCost_pure]

/-- A call reads its position, then the continuation runs on the answer. -/
theorem expectedReads_query_bind [DecidableEq P] (q' : ℕ ⊕ P)
    (cont : probOracleSpec (fun _ : P => Γ) q' → ProbOracleComp (fun _ : P => Γ) α)
    (y : P → Γ) (j : P) :
    expectedReads (OracleComp.query q' >>= cont) y j =
      readCost j q' + ∑' a, functionOracle y q' a * expectedReads (cont a) y j := by
  rw [expectedReads_eq]
  exact expectedCost_query_bind _ _ _ _

@[simp] theorem expectedReads_sample [DecidableEq P] (program : ProbComp α) (y : P → Γ) (j : P) :
    expectedReads (sample (spec := fun _ : P => Γ) program) y j = 0 := by
  rw [expectedReads_eq, readCost]
  exact expectedCost_sample _ _ _

theorem expectedReads_readAll [DecidableEq P] (Q : Fin q → P) (y : P → Γ) (j : P) :
    expectedReads (readAll Q) y j = ∑ k, if Q k = j then 1 else 0 := by
  induction q with
  | zero => simp [readAll]
  | succ q ih =>
    simp only [readAll, expectedReads_bind, expectedReads_query, expectedReads_pure, add_zero,
      mul_zero, tsum_zero, ih, decodeLaw_query, decodeLaw_readAll]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Fin.sum_univ_succ]
    rfl

theorem expectedReads_nonadaptive [DecidableEq P] (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) (y : P → Γ) (j : P) :
    expectedReads (nonadaptive coins Q output) y j =
      ∑' r, ProbComp.eval coins r * ∑ k, if Q r k = j then 1 else 0 := by
  simp only [nonadaptive, expectedReads_bind, expectedReads_sample, zero_add, decodeLaw_sample,
    expectedReads_readAll, expectedReads_pure, mul_zero, tsum_zero, add_zero]

theorem hasObliviousReads_nonadaptive [DecidableEq P] (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) : HasObliviousReads (nonadaptive coins Q output) :=
  fun _ _ _ => by simp only [expectedReads_nonadaptive]

private theorem isQueryBounded_readOption (o : Option P) :
    (readOption (Γ := Γ) o).IsQueryBounded 1 := by
  cases o with
  | none => exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | some j =>
    change IsCostBounded _ (ProbOracleComp.query j >>= fun a => pure (some a)) 1
    exact ((IsQueryBounded.query j).bind fun _ => .pure _ 0).mono (by omega)

private theorem isQueryBounded_readAllOption (Q : Fin q → Option P) :
    (readAllOption (Γ := Γ) Q).IsQueryBounded q := by
  induction q with
  | zero => exact .pure _ 0
  | succ q ih =>
    simp only [readAllOption]
    exact ((isQueryBounded_readOption (Q 0)).bind fun _ =>
      (ih (Fin.tail Q)).bind fun _ => .pure _ 0).mono (by omega)

theorem isQueryBounded_nonadaptivePlan (planLaw : ProbComp (NonadaptivePlan P Γ q)) :
    (nonadaptivePlan planLaw).IsQueryBounded q :=
  ((IsQueryBounded.sample (spec := fun _ : P => Γ) planLaw).bind fun plan =>
    (isQueryBounded_readAllOption (Γ := Γ) plan.queries).bind fun answers =>
      .pure (plan.decide answers) 0).mono (by omega)

private theorem decodeLaw_readOption (o : Option P) (y : P → Γ) :
    decodeLaw (readOption o) y = PMF.pure (o.map y) := by
  cases o <;> simp [readOption]

private theorem decodeLaw_readAllOption (Q : Fin q → Option P) (y : P → Γ) :
    decodeLaw (readAllOption Q) y = PMF.pure (fun k => (Q k).map y) := by
  induction q with
  | zero => exact (decodeLaw_pure y _).trans (congrArg PMF.pure (funext fun k => k.elim0))
  | succ q ih =>
    simp only [readAllOption, decodeLaw_bind, decodeLaw_readOption, PMF.pure_bind, ih,
      decodeLaw_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail fun k => (Q k).map y)

theorem decodeLaw_nonadaptivePlan (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) :
    decodeLaw (nonadaptivePlan planLaw) y =
      (ProbComp.eval planLaw).map fun plan => plan.eval y := by
  simp only [nonadaptivePlan, decodeLaw_bind, decodeLaw_sample, decodeLaw_readAllOption,
    PMF.pure_bind, decodeLaw_pure]
  rfl

@[simp] theorem decodeTraceLaw_readAll (Q : Fin q → P) (y : P → Γ) :
    decodeTraceLaw (readAll Q) y = PMF.pure (List.ofFn Q, y ∘ Q) := by
  induction q with
  | zero =>
    rw [readAll, decodeTraceLaw_pure, List.ofFn_zero]
    congr 2 with k : 1
    exact k.elim0
  | succ q ih =>
    simp only [readAll, decodeTraceLaw_bind, decodeTraceLaw_query, PMF.pure_bind, ih,
      decodeTraceLaw_pure, PMF.pure_map, List.singleton_append, List.append_nil]
    congr 1
    exact (Prod.mk.injEq _ _ _ _).mpr ⟨(List.ofFn_succ (f := Q)).symm, Fin.cons_self_tail (y ∘ Q)⟩

theorem decodeTraceLaw_nonadaptive (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) (y : P → Γ) :
    decodeTraceLaw (nonadaptive coins Q output) y =
      (ProbComp.eval coins).map fun r => (List.ofFn (Q r), output r (y ∘ Q r)) := by
  simp only [nonadaptive, decodeTraceLaw_bind, decodeTraceLaw_sample, decodeTraceLaw_readAll,
    PMF.bind_map, Function.comp_def, PMF.pure_bind, decodeTraceLaw_pure, PMF.pure_map,
    List.nil_append, List.append_nil]
  rfl

private theorem decodeTraceLaw_readOption (o : Option P) (y : P → Γ) :
    decodeTraceLaw (readOption o) y = PMF.pure (o.toList, o.map y) := by
  cases o <;> simp [readOption]

private theorem decodeTraceLaw_readAllOption (Q : Fin q → Option P) (y : P → Γ) :
    decodeTraceLaw (readAllOption Q) y =
      PMF.pure ((List.ofFn Q).filterMap id, fun k => (Q k).map y) := by
  induction q with
  | zero =>
    rw [readAllOption, decodeTraceLaw_pure, List.ofFn_zero, List.filterMap_nil]
    congr 2 with k : 1
    exact k.elim0
  | succ q ih =>
    simp only [readAllOption, decodeTraceLaw_bind, decodeTraceLaw_readOption, PMF.pure_bind, ih,
      decodeTraceLaw_pure, PMF.pure_map, List.append_nil]
    congr 1
    refine (Prod.mk.injEq _ _ _ _).mpr ⟨?_, Fin.cons_self_tail fun k => (Q k).map y⟩
    rw [List.ofFn_succ]
    cases Q 0 <;> rfl

theorem decodeTraceLaw_nonadaptivePlan (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) :
    decodeTraceLaw (nonadaptivePlan planLaw) y =
      (ProbComp.eval planLaw).map fun plan =>
        ((List.ofFn plan.queries).filterMap id, plan.eval y) := by
  simp only [nonadaptivePlan, decodeTraceLaw_bind, decodeTraceLaw_sample,
    decodeTraceLaw_readAllOption, PMF.bind_map, Function.comp_def, PMF.pure_bind,
    decodeTraceLaw_pure, PMF.pure_map, List.nil_append, List.append_nil]
  rfl

private theorem expectedReads_readOption [DecidableEq P] (o : Option P) (y : P → Γ) (j : P) :
    expectedReads (readOption (Γ := Γ) o) y j = if o = some j then 1 else 0 := by
  cases o with
  | none => simp [readOption]
  | some j' =>
    rw [readOption, expectedReads_eq, expectedCost_map, ← expectedReads_eq, expectedReads_query]
    simp

private theorem expectedReads_readAllOption [DecidableEq P] (Q : Fin q → Option P) (y : P → Γ)
    (j : P) :
    expectedReads (readAllOption (Γ := Γ) Q) y j = ∑ k, if Q k = some j then 1 else 0 := by
  induction q with
  | zero => simp [readAllOption]
  | succ q ih =>
    simp only [readAllOption, expectedReads_bind, expectedReads_readOption, expectedReads_pure,
      add_zero, mul_zero, tsum_zero, ih, decodeLaw_readOption, decodeLaw_readAllOption]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Fin.sum_univ_succ]
    rfl

theorem expectedReads_nonadaptivePlan [DecidableEq P] (planLaw : ProbComp (NonadaptivePlan P Γ q))
    (y : P → Γ) (j : P) :
    expectedReads (nonadaptivePlan planLaw) y j =
      ∑' plan, ProbComp.eval planLaw plan * ∑ k, if plan.queries k = some j then 1 else 0 := by
  simp only [nonadaptivePlan, expectedReads_bind, expectedReads_sample, zero_add, decodeLaw_sample,
    expectedReads_readAllOption, expectedReads_pure, mul_zero, tsum_zero, add_zero]

theorem hasObliviousReads_nonadaptivePlan [DecidableEq P]
    (planLaw : ProbComp (NonadaptivePlan P Γ q)) :
    HasObliviousReads (nonadaptivePlan planLaw) :=
  hasObliviousReads_iff.mpr fun _ _ _ => by
    rw [expectedReads_nonadaptivePlan, expectedReads_nonadaptivePlan]

theorem isNonadaptive_nonadaptivePlan
    (planLaw : ProbComp (NonadaptivePlan P Γ q)) :
    IsNonadaptive q (nonadaptivePlan planLaw) :=
  ⟨isQueryBounded_nonadaptivePlan planLaw, planLaw, fun _ => rfl⟩

/-- The query-trace distribution of a non-adaptive program does not depend on the received word. -/
theorem IsNonadaptive.map_fst_decodeTraceLaw_eq
    {program : ProbOracleComp (fun _ : P => Γ) Bool} (h : IsNonadaptive q program)
    (y y' : P → Γ) :
    (decodeTraceLaw program y).map Prod.fst = (decodeTraceLaw program y').map Prod.fst := by
  obtain ⟨_, planLaw, hlaw⟩ := h
  rw [hlaw y, hlaw y', decodeTraceLaw_nonadaptivePlan, decodeTraceLaw_nonadaptivePlan,
    PMF.map_comp, PMF.map_comp]
  rfl

theorem IsNonadaptive.hasObliviousReads [DecidableEq P]
    {program : ProbOracleComp (fun _ : P => Γ) Bool} (h : IsNonadaptive q program) :
    HasObliviousReads program := by
  obtain ⟨_, planLaw, hlaw⟩ := h
  refine hasObliviousReads_iff.mpr fun y y' j => ?_
  rw [expectedReads_eq_of_decodeTraceLaw_eq (hlaw y) j,
    expectedReads_eq_of_decodeTraceLaw_eq (hlaw y') j]
  exact (hasObliviousReads_nonadaptivePlan planLaw).expectedReads_eq y y' j

/-- Convert a `Code.nonadaptive` decoder into an equivalent `NonadaptivePlan` sampler. -/
private def nonadaptivePlanOf (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) : ProbComp (NonadaptivePlan P Γ q) :=
  (fun r => NonadaptivePlan.ofTuple (Q r) (output r)) <$> coins

private theorem decodeTraceLaw_nonadaptivePlanOf (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) (y : P → Γ) :
    decodeTraceLaw (nonadaptivePlan (nonadaptivePlanOf coins Q output)) y =
      decodeTraceLaw (nonadaptive coins Q output) y := by
  rw [decodeTraceLaw_nonadaptivePlan, decodeTraceLaw_nonadaptive, nonadaptivePlanOf,
    ProbComp.eval_map, PMF.map_comp]
  refine congrArg (PMF.map · (ProbComp.eval coins)) (funext fun r => ?_)
  refine (Prod.mk.injEq _ _ _ _).mpr ⟨?_, NonadaptivePlan.eval_ofTuple (Q r) (output r) y⟩
  have hq : (NonadaptivePlan.ofTuple (Q r) (output r)).queries = fun k => some (Q r k) :=
    funext (NonadaptivePlan.queries_ofTuple (Q r) (output r))
  rw [hq, show (fun k => some (Q r k)) = some ∘ Q r from rfl, ← List.map_ofFn, List.filterMap_map]
  simp

theorem isNonadaptive_nonadaptive (coins : ProbComp R) (Q : R → Fin q → P)
    (output : R → (Fin q → Γ) → Bool) :
    IsNonadaptive q (nonadaptive coins Q output) :=
  ⟨isQueryBounded_nonadaptive coins Q output, nonadaptivePlanOf coins Q output,
    fun y => (decodeTraceLaw_nonadaptivePlanOf coins Q output y).symm⟩

/-- A non-adaptive decoder each of whose `q` queries is a uniform position reads every position
`q / |P|` times in expectation, against every received word. -/
theorem expectedReads_nonadaptive_of_uniform [Fintype P] [Nonempty P] [DecidableEq P]
    (coins : ProbComp R) (Q : R → Fin q → P) (output : R → (Fin q → Γ) → Bool)
    (huniform : ∀ k, (ProbComp.eval coins).map (fun r => Q r k) = PMF.uniformOfFintype P)
    (y : P → Γ) (j : P) :
    expectedReads (nonadaptive coins Q output) y j = q / Fintype.card P := by
  have hk (k : Fin q) : ∑' r, ProbComp.eval coins r * (if Q r k = j then 1 else 0) =
      (Fintype.card P : ℝ≥0∞)⁻¹ := by
    simpa only [PMF.map_apply, PMF.uniformOfFintype_apply, eq_comm (a := j), mul_ite, mul_one,
      mul_zero] using congrArg (· j) (huniform k)
  rw [expectedReads_nonadaptive]
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- A non-adaptive decoder each of whose `q` queries is a uniform position is a `(q, q, ε)` smooth
decoder as soon as it decodes codewords with probability `1 / 2 + ε`. -/
theorem isSmoothDecoder_nonadaptive_of_uniform [Fintype P] [Nonempty P] [DecidableEq P]
    {C : (ι → Bool) → P → Γ} {ε : ℝ} (coins : ι → ProbComp R)
    (Q : ι → R → Fin q → P) (output : ι → R → (Fin q → Γ) → Bool)
    (huniform : ∀ i k, (ProbComp.eval (coins i)).map (fun r => Q i r k) =
      PMF.uniformOfFintype P)
    (hcorrect : ∀ x i, 1 / 2 + ε ≤
      (decodeLaw (nonadaptive (coins i) (Q i) (output i)) (C x) (x i)).toReal) :
    IsSmoothDecoder C q q ε fun i => nonadaptive (coins i) (Q i) (output i) where
  isQueryBounded i := isQueryBounded_nonadaptive _ _ _
  isNonadaptive i := isNonadaptive_nonadaptive _ _ _
  correct := hcorrect
  smooth x i j := by
    rw [expectedReads_nonadaptive_of_uniform _ _ _ (huniform i), ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end Nonadaptive

end Cslib.Code
