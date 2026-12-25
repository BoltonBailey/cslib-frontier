/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.RealizePPT

/-!
# Fixed-width XOR aggregate MACs: word-level algorithms and completeness

Word-level binary algorithms, plain polynomial-time certificates (`ComputableInPolyTime`), and
algebraic completeness bridges for a **restricted** fixed-width, list-batch, PRF-based variant of
the XOR aggregate MAC of [KatzLindell2008], Construction 1 (p. 6 of the full version).

Individual tags are evaluated directly with `Cslib.Crypto.prfOracle` (using `Cslib.Crypto.keyBlock`
in the multi-sender setting), combined across a non-empty duplicate-free list batch by fixed-width
bitwise XOR (`Cslib.BitString.listXor`), and verified at positive tag width `0 < n` by checking key,
message, and tag bit widths together with non-emptiness and `List.Nodup` before recomputing and
comparing the XOR aggregate. The single-key and `t`-sender verifiers `aggMacVerifyWord` and
`aggMacMultiVerifyWord` are instances of one verifier, `aggMacVerifyWith`, augmented with key-width
checks (`key.length == n` and `keys.length == t * n`), and share its certificate and its bridge to
`Cslib.Crypto.Primitives.AggregateMAC.aggVerify`. Sender/message entries reuse
`Cslib.Crypto.Primitives.AggregateMAC.Entry`, candidate forgeries use the named record
`AggMacForgery`, and the computable freshness predicate `hasOddFreshEntry` checks whether a list
batch contains an unqueried entry of odd multiplicity.

This formalization does **not** capture the setting of [KatzLindell2008], Definition 2
(pp. 4-5) and Construction 1 with Theorem 1 (p. 6), which remains open (#5293, #640): there,
variable-length messages are aggregated from any adaptively secure deterministic MAC over sets of
distinct sender/message pairs, with polynomially varying sender counts and adaptive key corruption.
Here messages and tags have fixed positive width `n`, batches are validated non-empty duplicate-free
lists paired with odd-multiplicity freshness, individual tags come from a keyed function family via
`prfOracle`, and the companion security module
`CslibFrontier.Crypto.Computational.AggregateMAC.Security` proves only a restricted
fixed-sender-count, signing-only result.

## Main definitions

* `Cslib.Crypto.AggregateMAC.encAggEntry`, `encMultiAggEntry`: `enc_structure` multi-tape encodings
  of `Cslib.Crypto.Primitives.AggregateMAC.Entry`.
* `Cslib.Crypto.AggregateMAC.AggMacForgery`, `encAggMacForgery`, `encAggForgery`,
  `encMultiAggForgery`: named forgery-attempt record `(batch, tag)` and its `enc_structure`
  encodings.
* `Cslib.Crypto.AggregateMAC.AggVerifyInput`, `encAggVerifyInput`, `MultiAggVerifyInput`,
  `encMultiAggVerifyInput`: structured verifier inputs and their `enc_structure` encodings.
* `Cslib.Crypto.AggregateMAC.aggMacVerifyWith`: fixed-width XOR aggregate verification over a
  non-empty, duplicate-free batch of entries at positive width `n`.
* `Cslib.Crypto.AggregateMAC.aggMacVerifyWord`, `aggMacMultiTagWord`, `aggMacMultiVerifyWord`:
  word-level fixed-width XOR aggregate MAC tagging and the two key-length-checked instances of
  verification.
* `Cslib.Crypto.AggregateMAC.hasOddFreshEntry`: computable list-batch freshness predicate checking
  whether a batch contains an unqueried entry of odd multiplicity.

## Main results

* `Cslib.Crypto.AggregateMAC.computableInPolyTime_aggMacVerifyWith`,
  `computableInPolyTime_aggMacVerifyWord`, `computableInPolyTime_aggMacMultiTagWord`,
  `computableInPolyTime_aggMacMultiVerifyWord`, `computableInPolyTime_hasOddFreshEntry`:
  deterministic polynomial-time certificates.
* `Cslib.Crypto.AggregateMAC.hasOddFreshEntry_iff`, `hasOddFreshEntry_of_nodup`: semantic
  characterization of odd-multiplicity freshness and duplicate-free sufficiency.
* `Cslib.Crypto.AggregateMAC.aggMacVerifyWith_iff_aggVerify`,
  `aggMacMultiVerifyWord_eq_aggVerify`, `aggMacVerifyWith_combine_tags`,
  `aggMacVerifyWord_combine_tags`, `aggMacMultiVerifyWord_combine_tags`,
  `aggMacVerifyWord_singleton`: well-formedness guards, algebraic completeness, and
  correspondence with `Cslib.Crypto.Primitives.AggregateMAC` and `Cslib.Crypto.prfMAC`.

## Scope

This module defines the deterministic word-level operations for the restricted fixed-width
list-batch XOR aggregate MAC, their polynomial-time certificates, and bridges to
`Primitives.AggregateMAC` and `prfMAC`. Restricted fixed-sender-count, signing-only adaptive
security games, PRF reductions, and structural boundaries live in
`CslibFrontier.Crypto.Computational.AggregateMAC.Security`. The full statement of
[KatzLindell2008], Theorem 1 (p. 6), for the notion of Definition 2 (pp. 4–5: sets of distinct
pairs, variable-length messages, arbitrary deterministic MACs, adaptive corruption, and
polynomially varying sender counts) remains open (#5293, #640).

## References

* [KatzLindell2008]: Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*,
  CT-RSA 2008. Locators follow the authors' full version: Definition 2 on pp. 4–5, Section 3 on
  pp. 5–7, with the PRF example on p. 5 and Construction 1 and Theorem 1 on p. 6. The
  fixed-width, list-batch, PRF-based formulation here is a restricted variant of Construction 1.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateMAC

open Turing.MultiTapeTM
open Cslib.Crypto.Primitives.AggregateMAC

/-! ### Domain records and encodings -/

section EncRecords

variable {K α : Type}

/-- Multi-tape encoding of `Primitives.AggregateMAC.Entry K (List Bool)` as the framed pair
`(key, msg)`. -/
enc_structure encAggEntry (encK : K ↪ List Bool) : Entry K (List Bool) where
  key : encK, msg : encBits

/-- Candidate aggregate-MAC forgery pairing a batch of entries with a combined tag word. -/
structure AggMacForgery (α : Type) where
  /-- Batch of entries authenticated by `tag`. -/
  batch : List α
  /-- Candidate aggregate tag word. -/
  tag : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `AggMacForgery α` as the framed pair `(batch, tag)`, encoding `batch`
with `encList encα` and `tag` with `encBits`. -/
enc_structure encAggMacForgery (encα : α ↪ List Bool) : AggMacForgery α where
  batch : (encList encα), tag : encBits

end EncRecords

/-- Multi-tape encoding of a single-key forgery attempt `AggMacForgery (List Bool)` as the framed
pair `(batch, tag)`. -/
abbrev encAggForgery : AggMacForgery (List Bool) ↪ List Bool :=
  encAggMacForgery encBits

/-- Multi-tape encoding of a `t`-sender entry `Entry (Fin t) (List Bool)` as the framed pair
`(key, msg)` using `encFinEnum (Fin t)` for the sender index. -/
abbrev encMultiAggEntry (t : ℕ) : Entry (Fin t) (List Bool) ↪ List Bool :=
  encAggEntry (encFinEnum (Fin t))

/-- Multi-tape encoding of a `t`-sender forgery attempt
`AggMacForgery (Entry (Fin t) (List Bool))` as the framed pair `(batch, tag)`. -/
abbrev encMultiAggForgery (t : ℕ) : AggMacForgery (Entry (Fin t) (List Bool)) ↪ List Bool :=
  encAggMacForgery (encMultiAggEntry t)

/-- Structured input record for verifying a single-key aggregate MAC (`aggMacVerifyWord`). -/
structure AggVerifyInput where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Secret key word. -/
  key : List Bool
  /-- Candidate message batch and aggregate tag. -/
  attempt : AggMacForgery (List Bool)

/-- Multi-tape encoding of `AggVerifyInput` as the framed triple `(param, key, attempt)` with
unary `param`. -/
enc_structure encAggVerifyInput : AggVerifyInput where
  param : encUnary, key : encBits, attempt : encAggForgery

/-- Structured input record for verifying a `t`-key aggregate MAC (`aggMacMultiVerifyWord`). -/
structure MultiAggVerifyInput (t : ℕ) where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Concatenated `t * n`-bit sender keys. -/
  keys : List Bool
  /-- Candidate `(sender, msg)` entry batch and aggregate tag. -/
  attempt : AggMacForgery (Entry (Fin t) (List Bool))

/-- Multi-tape encoding of `MultiAggVerifyInput t` as the framed triple `(param, keys, attempt)`
with unary `param`. -/
enc_structure encMultiAggVerifyInput (t : ℕ) : MultiAggVerifyInput t where
  param : encUnary, keys : encBits, attempt : (encMultiAggForgery t)

/-! ### Word-level tagging, XOR aggregation, verification, and freshness -/

/-- Verify a fixed-width XOR aggregate tag over a non-empty, duplicate-free batch of entries at
positive width `n`: `0 < n`, `attempt.batch` must be non-empty and duplicate-free
(`attempt.batch.Nodup`), the message `msgOf e` of every entry must have length `n`, `attempt.tag`
must have length `n`, and the fixed-width XOR (`Cslib.BitString.listXor`) of the entry tags
`tagOf e` must equal `attempt.tag`. The single-key and `t`-sender verifiers are its two
instances. -/
def aggMacVerifyWith {α : Type} [DecidableEq α] (msgOf tagOf : α → List Bool) (n : ℕ)
    (attempt : AggMacForgery α) : Bool :=
  decide (0 < n) && !attempt.batch.isEmpty && decide attempt.batch.Nodup &&
    attempt.batch.all (fun e => (msgOf e).length == n) && (attempt.tag.length == n) &&
    (Cslib.BitString.listXor n (attempt.batch.map tagOf) == attempt.tag)

/-- Verify a fixed-width single-key XOR aggregate MAC `attempt` at positive width `n`: `key` must
have length `n`, `attempt.batch` must be non-empty and duplicate-free, all messages and
`attempt.tag` must have length `n`, and the fixed-width XOR (`Cslib.BitString.listXor`) of
individual `prfOracle` tags must equal `attempt.tag`. -/
def aggMacVerifyWord (family : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool)
    (attempt : AggMacForgery (List Bool)) : Bool :=
  (key.length == n) && aggMacVerifyWith id (prfOracle family n key) n attempt

/-- Compute the individual MAC tag of `entry : Entry (Fin t) (List Bool)` from the `entry.key`-th
`n`-bit block of `keys` (`Cslib.Crypto.keyBlock`) with `prfOracle`. The tag has `n` bits when
`keys` has `t * n` bits, `entry.msg` has `n` bits and `family` preserves the key length on
messages of that length; for a message of another length it is `[]`. -/
def aggMacMultiTagWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (entry : Entry (Fin t) (List Bool)) : List Bool :=
  prfOracle family n (keyBlock n entry.key keys) entry.msg

/-- Verify a fixed-width `t`-sender XOR aggregate MAC `attempt` at positive width `n`: `keys` must
have length `t * n`, `attempt.batch` must be non-empty and duplicate-free, all entry messages and
`attempt.tag` must have length `n`, and the fixed-width XOR (`Cslib.BitString.listXor`) of
per-entry tags must equal `attempt.tag`. -/
def aggMacMultiVerifyWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (attempt : AggMacForgery (Entry (Fin t) (List Bool))) : Bool :=
  (keys.length == t * n) &&
    aggMacVerifyWith (fun e => e.msg) (aggMacMultiTagWord family n keys) n attempt

/-- Computable list-batch odd-multiplicity freshness predicate: `batch` contains at least one
entry that was never queried (`e ∉ queried`) and appears an odd number of times in `batch`.
Unlike [KatzLindell2008], Definition 2 (pp. 4–5), which uses sets of distinct sender/message
pairs, this predicate accepts list batches and rejects even-multiplicity cancellation of unqueried
entries. -/
def hasOddFreshEntry {α : Type} [DecidableEq α] (queried batch : List α) : Bool :=
  batch.any fun e => decide (e ∉ queried) && decide (batch.countP (fun x => decide (x = e)) % 2 = 1)

/-! ### Polynomial-time certificates -/

/-- `aggMacVerifyWith` is computable in deterministic polynomial time when the message and tag
maps of an entry, the width and the attempt are, uniformly in the input. Both word verifiers get
their certificates from it. -/
theorem computableInPolyTime_aggMacVerifyWith {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encα : α ↪ List Bool} {msgOf tagOf : γ → α → List Bool}
    {n : γ → ℕ} {attempt : γ → AggMacForgery α}
    (hmsg : ComputableInPolyTime (fun p : γ × α => msgOf p.1 p.2) (encProd encIn encα) encBits)
    (htag : ComputableInPolyTime (fun p : γ × α => tagOf p.1 p.2) (encProd encIn encα) encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hattempt : ComputableInPolyTime attempt encIn (encAggMacForgery encα)) :
    ComputableInPolyTime
      (fun a => aggMacVerifyWith (msgOf a) (tagOf a) (n a) (attempt a)) encIn encBool := by
  have hnodup : ComputableInPolyTime (fun a => decide (attempt a).batch.Nodup) encIn encBool :=
    ComputableInPolyTime.decide_nodup (encA := encα) (by realize_ppt)
  realize_ppt [aggMacVerifyWith]

/-- `aggMacVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacVerifyWord
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : AggVerifyInput => aggMacVerifyWord family p.param p.key p.attempt)
      encAggVerifyInput encBool := by
  have hwith := computableInPolyTime_aggMacVerifyWith (encIn := encAggVerifyInput)
    (encα := encBits) (msgOf := fun _ msg => msg)
    (tagOf := fun p : AggVerifyInput => prfOracle family p.param p.key)
    (n := fun p => p.param) (attempt := fun p => p.attempt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [aggMacVerifyWord]

/-- `aggMacMultiTagWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiTagWord {γ : Type} {encIn : γ ↪ List Bool}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {t : ℕ} {n : γ → ℕ} {keys : γ → List Bool} {entry : γ → Entry (Fin t) (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkeys : ComputableInPolyTime keys encIn encBits)
    (hentry : ComputableInPolyTime entry encIn (encMultiAggEntry t)) :
    ComputableInPolyTime
      (fun a => aggMacMultiTagWord family (n a) (keys a) (entry a)) encIn encBits := by
  have _ := ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin t)) (encOut := encUnary)
    Fin.val
  exact computableInPolyTime_prfOracle_comp hfamily hn (by realize_ppt [keyBlock]) (by realize_ppt)

/-- `aggMacMultiVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiVerifyWord {t : ℕ}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        aggMacMultiVerifyWord family p.param p.keys p.attempt)
      (encMultiAggVerifyInput t) encBool := by
  have hwith := computableInPolyTime_aggMacVerifyWith
    (encIn := encMultiAggVerifyInput t) (encα := encMultiAggEntry t)
    (msgOf := fun (_ : MultiAggVerifyInput t) (e : Entry (Fin t) (List Bool)) => e.msg)
    (tagOf := fun p : MultiAggVerifyInput t => aggMacMultiTagWord family p.param p.keys)
    (n := fun p => p.param) (attempt := fun p => p.attempt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [aggMacMultiVerifyWord]

/-- `hasOddFreshEntry` is computable in deterministic polynomial time for any encoded entry
type `encA : α ↪ List Bool`. -/
@[program_certificate]
theorem computableInPolyTime_hasOddFreshEntry {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {queried batch : γ → List α}
    (hqueried : ComputableInPolyTime queried encIn (encList encA))
    (hbatch : ComputableInPolyTime batch encIn (encList encA)) :
    ComputableInPolyTime (fun a => hasOddFreshEntry (queried a) (batch a)) encIn encBool := by
  realize_ppt [hasOddFreshEntry]

/-! ### Completeness and correspondence with `Primitives.AggregateMAC` -/

/-- Characterization of `hasOddFreshEntry` as existential unqueried odd multiplicity. -/
theorem hasOddFreshEntry_iff {α : Type} [DecidableEq α] (queried batch : List α) :
    hasOddFreshEntry queried batch = true ↔
      ∃ e ∈ batch, e ∉ queried ∧ batch.countP (fun x => decide (x = e)) % 2 = 1 := by
  simp [hasOddFreshEntry, List.any_eq_true, Bool.and_eq_true]

/-- Any batch with no duplicate entries (`batch.Nodup`) containing an unqueried entry
satisfies `hasOddFreshEntry`. -/
theorem hasOddFreshEntry_of_nodup {α : Type} [DecidableEq α] {queried batch : List α}
    (hnodup : batch.Nodup) {e : α} (he : e ∈ batch) (hfresh : e ∉ queried) :
    hasOddFreshEntry queried batch = true := by
  refine (hasOddFreshEntry_iff queried batch).mpr ⟨e, he, hfresh, ?_⟩
  have hcount : batch.countP (fun x => decide (x = e)) = 1 := by
    simpa only [List.count_eq_countP, beq_eq_decide] using List.count_eq_one_of_mem hnodup he
  rw [hcount]

/-- **Word verification is `aggVerify` on non-empty duplicate-free bit-string batches at positive
width.** If every message of the batch and the candidate tag have `n` bits, and the `n`-bit view
`BitString.ofList n (tagOf e)` of every entry's tag word agrees with
`eval ⟨keyOf e, BitString.ofList n (msgOf e)⟩`, then `aggMacVerifyWith` accepts iff `0 < n`,
`attempt.batch ≠ []`, `attempt.batch.Nodup`, and `Primitives.AggregateMAC.aggVerify eval` accepts
the batch and tag read as `n`-bit strings. -/
theorem aggMacVerifyWith_iff_aggVerify {K α : Type} [DecidableEq α] {n : ℕ}
    {msgOf tagOf : α → List Bool} (keyOf : α → K)
    (eval : Entry K (BitString n) → BitString n) {attempt : AggMacForgery α}
    (hbatch : ∀ e ∈ attempt.batch, (msgOf e).length = n) (htag : attempt.tag.length = n)
    (htagOf : ∀ e ∈ attempt.batch,
      BitString.ofList n (tagOf e) = eval ⟨keyOf e, BitString.ofList n (msgOf e)⟩) :
    aggMacVerifyWith msgOf tagOf n attempt = true ↔
      0 < n ∧ attempt.batch ≠ [] ∧ attempt.batch.Nodup ∧
        aggVerify eval
          (fun i : Fin attempt.batch.length =>
            ⟨keyOf attempt.batch[i], BitString.ofList n (msgOf attempt.batch[i])⟩)
          (BitString.ofList n attempt.tag) := by
  have hall : attempt.batch.all (fun e => (msgOf e).length == n) = true :=
    List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
  have htagb : (attempt.tag.length == n) = true := beq_iff_eq.mpr htag
  have hmap : attempt.batch.map tagOf =
      List.ofFn fun i : Fin attempt.batch.length => tagOf attempt.batch[i] := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  have hsum : (∑ i : Fin attempt.batch.length, BitString.ofList n (tagOf attempt.batch[i])) =
      aggMac eval fun i : Fin attempt.batch.length =>
        ⟨keyOf attempt.batch[i], BitString.ofList n (msgOf attempt.batch[i])⟩ := by
    unfold aggMac
    exact Finset.sum_congr rfl fun i _ => htagOf attempt.batch[i] (List.getElem_mem i.isLt)
  simp only [aggMacVerifyWith, hall, htagb, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, beq_iff_eq, hmap, and_assoc]
  rw [Cslib.BitString.listXor_eq_ofFn_sum, hsum]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_,
    fun h => ?_⟩
  · have h' := congrArg (BitString.ofList n) h
    rw [BitString.ofList_ofFn] at h'
    exact h'
  · rw [aggVerify] at h
    rw [h, BitString.ofFn_ofList htag]

/-- Word-level verification of a multi-key batch coincides with positive width `0 < n`,
non-emptiness, `Nodup`, and `Primitives.AggregateMAC.aggVerify` for `PRF.atLevel family n` when
keys, messages, and candidate tag have the declared bit widths. -/
theorem aggMacMultiVerifyWord_eq_aggVerify
    {family : List Bool → List Bool → List Bool} {t n : ℕ} {keys : List Bool}
    (hkeys : keys.length = t * n)
    {attempt : AggMacForgery (Entry (Fin t) (List Bool))}
    (hbatch : ∀ e ∈ attempt.batch, e.msg.length = n) (htag : attempt.tag.length = n) :
    aggMacMultiVerifyWord family n keys attempt = true ↔
      0 < n ∧ attempt.batch ≠ [] ∧ attempt.batch.Nodup ∧
        aggVerify
          (fun e : Entry (Fin t) (BitString n) =>
            PRF.atLevel family n (BitString.ofList n (keyBlock n e.key keys)) e.msg)
          (fun i : Fin attempt.batch.length =>
            ⟨attempt.batch[i].key, BitString.ofList n attempt.batch[i].msg⟩)
          (BitString.ofList n attempt.tag) := by
  simp only [aggMacMultiVerifyWord, hkeys, beq_self_eq_true, Bool.true_and]
  refine aggMacVerifyWith_iff_aggVerify (msgOf := fun e => e.msg)
    (tagOf := aggMacMultiTagWord family n keys) (fun e => e.key)
    (fun e : Entry (Fin t) (BitString n) =>
      PRF.atLevel family n (BitString.ofList n (keyBlock n e.key keys)) e.msg)
    hbatch htag fun e he => ?_
  have hm := hbatch e he
  have hkl : (keyBlock n e.key keys).length = n := length_keyBlock hkeys e.key.isLt
  dsimp only [aggMacMultiTagWord, prfOracle, PRF.atLevel]
  rw [ite_eq_left hm, BitString.ofFn_ofList hkl, BitString.ofFn_ofList hm]

/-- Combining the individual tags of a non-empty, duplicate-free batch of `n`-bit messages at
positive width `n` passes verification (`aggVerify_sum_of_valid` word counterpart). -/
theorem aggMacVerifyWith_combine_tags {α : Type} [DecidableEq α]
    {msgOf tagOf : α → List Bool} {n : ℕ} (hn : 0 < n) {batch : List α}
    (hne : batch ≠ []) (hnodup : batch.Nodup)
    (hbatch : ∀ e ∈ batch, (msgOf e).length = n) :
    aggMacVerifyWith msgOf tagOf n ⟨batch, Cslib.BitString.listXor n (batch.map tagOf)⟩ = true := by
  have hall : batch.all (fun e => (msgOf e).length == n) = true :=
    List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
  have hne' : batch.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp [aggMacVerifyWith, hn, hne', hnodup, hall]

/-- Combining the `prfOracle` tags of a non-empty, duplicate-free batch of `n`-bit messages under
an `n`-bit key at positive width `n` passes `aggMacVerifyWord`. -/
theorem aggMacVerifyWord_combine_tags {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n) {key : List Bool} (hkey : key.length = n)
    {batch : List (List Bool)} (hne : batch ≠ []) (hnodup : batch.Nodup)
    (hbatch : ∀ m ∈ batch, m.length = n) :
    aggMacVerifyWord family n key
      ⟨batch, Cslib.BitString.listXor n (batch.map (prfOracle family n key))⟩ = true := by
  simp only [aggMacVerifyWord, hkey, beq_self_eq_true, Bool.true_and]
  exact aggMacVerifyWith_combine_tags hn hne hnodup hbatch

/-- Combining the `aggMacMultiTagWord` tags of a non-empty, duplicate-free `t`-sender batch of
`n`-bit messages under `t * n`-bit `keys` at positive width `n` passes
`aggMacMultiVerifyWord`. -/
theorem aggMacMultiVerifyWord_combine_tags {family : List Bool → List Bool → List Bool}
    {t n : ℕ} (hn : 0 < n) {keys : List Bool} (hkeys : keys.length = t * n)
    {batch : List (Entry (Fin t) (List Bool))} (hne : batch ≠ []) (hnodup : batch.Nodup)
    (hbatch : ∀ e ∈ batch, e.msg.length = n) :
    aggMacMultiVerifyWord family n keys
      ⟨batch, Cslib.BitString.listXor n (batch.map (aggMacMultiTagWord family n keys))⟩ =
        true := by
  simp only [aggMacMultiVerifyWord, hkeys, beq_self_eq_true, Bool.true_and]
  exact aggMacVerifyWith_combine_tags hn hne hnodup hbatch

/-- On a singleton batch `[msg]` at positive width `0 < n`, `aggMacVerifyWord` coincides with
`prfMAC`'s verifier for any message and candidate tag whenever the key has width `n` and `family`
preserves key width. -/
theorem aggMacVerifyWord_singleton {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 0 < n) {key msg tag : List Bool} (hkey : key.length = n) :
    aggMacVerifyWord family n key ⟨[msg], tag⟩ = (prfMAC family hpoly).verify key msg tag := by
  by_cases hmsg : msg.length = n
  · have hfl : (family key msg).length = n := by
      simpa only [hkey] using hlen key msg (hmsg.trans hkey.symm)
    have hxor : Cslib.BitString.listXor n [prfOracle family n key msg] = family key msg := by
      simp only [prfOracle, hmsg, ↓reduceIte]
      have h1 : [family key msg] = List.ofFn (fun _ : Fin 1 => family key msg) := rfl
      rw [h1, Cslib.BitString.listXor_eq_ofFn_sum]
      simpa only [Fin.sum_univ_one] using BitString.ofFn_ofList hfl
    by_cases htag : tag.length = n
    · simp [aggMacVerifyWord, aggMacVerifyWith, hn, hkey, hmsg, htag, hxor, prfMAC, prfMACOver]
    · have hne : family key msg ≠ tag := fun h => htag (h ▸ hfl)
      simp [aggMacVerifyWord, aggMacVerifyWith, hn, hkey, hmsg, beq_false_of_ne htag,
        beq_false_of_ne hne, prfMAC, prfMACOver]
  · simp [aggMacVerifyWord, aggMacVerifyWith, hn, hkey, beq_false_of_ne hmsg, prfMAC, prfMACOver]

end Cslib.Crypto.AggregateMAC
