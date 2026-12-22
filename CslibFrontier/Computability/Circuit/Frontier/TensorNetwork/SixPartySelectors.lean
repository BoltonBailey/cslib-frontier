/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype

/-!
# Selector tapes of the six-party conversion

The fixed base maps of a conversion have finitely many labelled entries. A repeated
conversion puts the same sequence of selectors in every supply header, followed by
that edge's concatenated payload. A local map checks its copies and the announced
payload widths. A passing entry is a monomial with one base-map entry per repetition.
The same selector sequence is forced on every supply wire by connectivity of the motif.

## Main definitions

`SelectorField` pairs the selector header with the payload. `localEntry` verifies a party's
incident fields and `evalEntry` evaluates the result.

## Main results

`sliceFields_apply` computes the offset of a bit in a variable-width slice.
`sliceAtWidth_apply` preserves this offset when the total width is given separately.

`localEntry_packSequence` recovers the original per-copy indices. Conversely,
`validPacked_of_localEntries` recovers the common sequence from all six checks.
`headers_agree_iff` expresses the connectivity argument. `SelectorField.equivBits`
and `sliceFields` identify the literal strings, and `targetSlices_injective` gives
the capacity condition for recovering the input. `evalEntry_eq_monomial` groups
factors by label, with total degree given by `sum_exponent`. The labels can also
index a shared table. Then `prod_evalEntry_eq_monomial` adds the exponents across
a family of local checks, each with its own copy count.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  §12.1, Figure 6 (p. 61) for the motif, and “Conversion of a fixed motif” for selector grouping.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib

/-- The two demand edges. -/
inductive Demand
  | ab | cd
  deriving DecidableEq, Fintype

/-- At most one demand wire ends at each party. The two auxiliaries have a zero-width
exterior argument. -/
def targetWidth (width : Demand → ℕ) : Party → ℕ
  | .a | .b => width .ab
  | .c | .d => width .cd
  | .m | .n => 0

/-- The demand half-wire arguments at all six parties. -/
abbrev TargetFields (width : Demand → ℕ) := (v : Party) → BitString (targetWidth width v)

/-- The designated supply edge holding the locally read header at each party. -/
def anchor (v : Party) : Incident v :=
  match v with
  | .a => ⟨.ac, Or.inl rfl⟩
  | .b => ⟨.bc, Or.inl rfl⟩
  | .c => ⟨.ac, Or.inr rfl⟩
  | .d => ⟨.dn, Or.inl rfl⟩
  | .m => ⟨.am, Or.inr rfl⟩
  | .n => ⟨.dn, Or.inr rfl⟩

/-- The same local header is read on all incident wires. -/
def HeadersAgree {A : Type*} (v : Party) (h : Incident v → A) : Prop :=
  ∀ e, h e = h (anchor v)

instance {A : Type*} [DecidableEq A] (v : Party) (h : Incident v → A) :
    Decidable (HeadersAgree v h) := inferInstanceAs (Decidable (∀ e, h e = h (anchor v)))

/-- The six-party graph is connected for selector propagation. Agreement of all local
copies is equivalent to agreement with the designated global copy on `AC`. -/
theorem headers_agree_iff {A : Type*} (z : Supply → A) :
    (∀ v, HeadersAgree v (fun e => z e.val)) ↔ ∀ e, z e = z .ac := by
  constructor
  · intro h
    have am : z .am = z .ac := h .a ⟨.am, Or.inl rfl⟩
    have cm : z .cm = z .ac := h .c ⟨.cm, Or.inl rfl⟩
    have bc : z .bc = z .ac := h .c ⟨.bc, Or.inr rfl⟩
    have cn : z .cn = z .ac := h .c ⟨.cn, Or.inl rfl⟩
    have dn : z .dn = z .ac := (h .n ⟨.cn, Or.inr rfl⟩).symm.trans cn
    have bn : z .bn = z .ac := (h .b ⟨.bn, Or.inl rfl⟩).trans bc
    have dm : z .dm = z .ac := (h .m ⟨.dm, Or.inr rfl⟩).trans am
    intro e
    cases e <;> first | rfl | assumption
  · intro h v e
    exact (h e.val).trans (h (anchor v).val).symm

/-- A supply field consists of `u` selectors of `s` bits, followed by its payload. -/
structure SelectorField (u s payload : ℕ) where
  /-- The header, in copy order. -/
  header : Fin u → BitString s
  /-- The concatenation of the selected payload slices. -/
  bits : BitString payload
  deriving DecidableEq

/-- Flatten the header and payload into `u*s + payload` physical bits. -/
def SelectorField.equivBits (u s payload : ℕ) : SelectorField u s payload ≃
    BitString (u * s + payload) where
  toFun x j := (finSumFinEquiv.symm j).elim
    (fun i => let p := finProdFinEquiv.symm i; x.header p.1 p.2) x.bits
  invFun x := ⟨fun i j => x (finSumFinEquiv (.inl (finProdFinEquiv (i, j)))),
    fun j => x (finSumFinEquiv (.inr j))⟩
  left_inv x := by
    cases x
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  right_inv x := by
    funext j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl, Prod.eta, Equiv.apply_symm_apply]
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]

instance (u s payload : ℕ) : Fintype (SelectorField u s payload) :=
  Fintype.ofEquiv _ (SelectorField.equivBits u s payload).symm

/-- The concatenation of an ordered width vector is in bijection with its literal slices. -/
def sliceFields {u : ℕ} (width : Fin u → ℕ) :
    BitString (∑ i, width i) ≃ ((i : Fin u) → BitString (width i)) where
  toFun x i j := x (finSigmaFinEquiv (n := width) ⟨i, j⟩)
  invFun x j := let p := (finSigmaFinEquiv (n := width)).symm j; x p.1 p.2
  left_inv x := by
    funext j
    let e := finSigmaFinEquiv (n := width)
    obtain ⟨a, rfl⟩ := e.surjective j
    exact congrArg (fun t => x (e t)) (e.symm_apply_apply a)
  right_inv x := by
    funext i j
    let e := finSigmaFinEquiv (n := width)
    exact congrArg (fun t => x t.1 t.2) (e.symm_apply_apply ⟨i, j⟩)

open Cslib.Packing in
/-- A slice starts after the sum of the widths of all preceding slices. -/
theorem sliceFields_apply {u : ℕ} (width : Fin u → ℕ) (bits : BitString (∑ i, width i))
    (i : Fin u) (j : Fin (width i)) :
    sliceFields width bits i j = bits ⟨offset width id i + j.val,
      (Nat.add_lt_add_left j.isLt _).trans_le (offset_add_le_sum width id i)⟩ := by
  change bits (finSigmaFinEquiv (n := width) ⟨i, j⟩) = _
  rw [← pack_id_eq_finSigmaFinEquiv]
  exact congrArg bits (Fin.ext (val_pack_apply _ ⟨i, j⟩))

/-- Reshape a field with a declared width justified by its selected slice widths. -/
def sliceAtWidth {u b : ℕ} (width : Fin u → ℕ) (h : (∑ i, width i) = b) :
    BitString b ≃ ((i : Fin u) → BitString (width i)) :=
  (Equiv.cast (congrArg BitString h.symm)).trans (sliceFields width)

open Cslib.Packing in
/-- A width cast preserves the physical offset of each slice. -/
theorem sliceAtWidth_apply {u n : ℕ} (width : Fin u → ℕ) (h : (∑ i, width i) = n)
    (bits : BitString n) (i : Fin u) (j : Fin (width i)) :
    sliceAtWidth width h bits i j = bits ⟨offset width id i + j.val,
      (Nat.add_lt_add_left j.isLt _).trans_le ((offset_add_le_sum width id i).trans_eq h)⟩ := by
  subst n
  exact sliceFields_apply width bits i j

/-- Split one party's demand field across the copies, extending by zero or truncating to fit. -/
def targetSlicesAt {u : ℕ} (old base : Demand → ℕ) (v : Party)
    (x : BitString (targetWidth old v)) : Fin u → BitString (targetWidth base v) :=
  sliceFields (fun _ => targetWidth base v) (BitString.zeroExtend x)

/-- Read the demand fields across the copies, extending by zero or truncating to fit.
The two auxiliary parties have zero-width fields. -/
def targetSlices {u : ℕ} (old base : Demand → ℕ) (x : TargetFields old)
    (v : Party) : Fin u → BitString (targetWidth base v) :=
  targetSlicesAt old base v (x v)

/-- With enough total capacity the slices recover every demand field. -/
theorem targetSlices_injective {u : ℕ} {old base : Demand → ℕ}
    (fits : ∀ d, old d ≤ u * base d) :
    Function.Injective (targetSlices (u := u) old base) := by
  intro x y h
  funext v
  have hv : targetWidth old v ≤ ∑ _i : Fin u, targetWidth base v := by
    cases v <;> simp [targetWidth, fits]
  exact BitString.zeroExtend_injective hv
    ((sliceFields (fun _ : Fin u => targetWidth base v)).injective (congrFun h v))

/-- The payload width announced for each edge is the sum of its selected widths. -/
def payloadWidth {E : Type*} {N u : ℕ} (width : Fin N → E → ℕ) (selector : Fin u → Fin N)
    (e : E) : ℕ := ∑ i, width (selector i) e

/-- Canonically encode each actual selector in an `s`-bit header. -/
def encodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s) (selector : Fin u → Fin N) :
    Fin u → BitString s :=
  fun i => (BitString.equivFin s).symm ⟨(selector i).val, (selector i).isLt.trans_le hN⟩

/-- Read the `u` selectors and reject any unused `s`-bit code. -/
def decodeSelectors {u s : ℕ} (N : ℕ) (header : Fin u → BitString s) :
    Option (Fin u → Fin N) :=
  if allowed : ∀ i, (BitString.equivFin s (header i)).val < N then
    some (fun i => ⟨_, allowed i⟩)
  else none

/-- The two selector operations agree on every typed sequence. -/
@[simp] theorem decode_encodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s)
    (selector : Fin u → Fin N) :
    decodeSelectors N (encodeSelectors hN selector) = some selector := by
  have h (i : Fin u) : (BitString.equivFin s (encodeSelectors hN selector i)).val =
      (selector i).val := by simp only [encodeSelectors, Equiv.apply_symm_apply]
  have ha : ∀ i, (BitString.equivFin s (encodeSelectors hN selector i)).val < N :=
    fun i => (h i).symm ▸ (selector i).isLt
  rw [decodeSelectors, dite_eq_left ha]
  congr 1
  funext i
  exact Fin.ext (h i)

/-- A passing header has one canonical representation of exactly the decoded sequence. -/
theorem encode_of_decodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s)
    {header : Fin u → BitString s} {selector : Fin u → Fin N}
    (h : decodeSelectors N header = some selector) : encodeSelectors hN selector = header := by
  unfold decodeSelectors at h
  split at h
  · obtain rfl := Option.some.inj h
    funext i
    apply (BitString.equivFin s).injective
    rw [encodeSelectors, Equiv.apply_symm_apply]
  · contradiction

/-- Sequences in a single outer term, indexed by their announced total payload. -/
abbrev Sequences {E : Type*} {N u : ℕ} (width : Fin N → E → ℕ) (payload : E → ℕ) :=
  {selector : Fin u → Fin N // payloadWidth width selector = payload}

/-- Check all incident headers against the anchor and all announced edge widths. -/
def readSequence {E : Type*} [Fintype E] {I : E → Prop} [Fintype (Subtype I)]
    {N u s : ℕ} (width : Fin N → E → ℕ) (payload : E → ℕ) (anchor : Subtype I)
    (x : (e : Subtype I) → SelectorField u s (payload e.val)) :
    Option (Sequences (u := u) width payload) :=
  if ∀ e, (x e).header = (x anchor).header then
    (decodeSelectors N (x anchor).header).bind fun seq =>
      if h : payloadWidth width seq = payload then some ⟨seq, h⟩ else none
  else none

section

variable {E : Type*} [Fintype E] {I : E → Prop} [Fintype (Subtype I)] {N u s : ℕ}
    (width : Fin N → E → ℕ) (payload : E → ℕ) (a : Subtype I)
    (x : (e : Subtype I) → SelectorField u s (payload e.val))

/-- A checked sequence is returned exactly when the headers agree and decode to its terms. -/
theorem readSequence_eq_some_iff (seq : Sequences (u := u) width payload) :
    readSequence width payload a x = some seq ↔
      (∀ e, (x e).header = (x a).header) ∧ decodeSelectors N (x a).header = some seq.val := by
  unfold readSequence
  split
  next agree =>
    rw [and_iff_right agree]
    constructor
    · intro h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases Option.some.inj h
        exact ht
      · contradiction
    · intro h
      rw [h, Option.bind_some, dite_eq_left seq.property]
  next disagree => simp only [disagree, false_and, reduceCtorEq]

/-- Success requires agreement, a valid anchor and the announced total for every payload. -/
theorem readSequence_isSome_iff :
    (readSequence width payload a x).isSome ↔ (∀ e, (x e).header = (x a).header) ∧
      ∃ t, decodeSelectors N (x a).header = some t ∧ payloadWidth width t = payload := by
  simp only [Option.isSome_iff_exists, readSequence_eq_some_iff]
  exact ⟨fun ⟨t, agree, eq⟩ => ⟨agree, t.val, eq, t.property⟩,
    fun ⟨agree, t, eq, valid⟩ => ⟨⟨t, valid⟩, agree, eq⟩⟩

end

/-- Slice the incident payloads of one copy using a checked sequence. -/
def sequenceSlice {E : Type*} {I : E → Prop} {N u : ℕ}
    (width : Fin N → E → ℕ) (payload : E → ℕ) (seq : Sequences (u := u) width payload)
    (bits : (e : Subtype I) → BitString (payload e.val)) (i : Fin u) (e : Subtype I) :
    BitString (width (seq.val i) e.val) :=
  sliceAtWidth (fun j => width (seq.val j) e.val) (congrFun seq.property e.val) (bits e) i

/-- Label a scalar by its base selector, party and exact source and target coordinates. -/
structure EntryIndex {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) where
  /-- The chosen base term. -/
  selector : Fin N
  /-- Party at which the local map acts. -/
  party : Party
  /-- Its incident supply fields. -/
  source : SourceFields (width selector) party
  /-- Its demand half-wire, with a zero-width field at an auxiliary party. -/
  output : BitString (targetWidth target party)
  deriving DecidableEq

instance {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) :
    Fintype (EntryIndex width target) :=
  let e : (Σ s : Fin N, Σ v : Party, SourceFields (width s) v ×
      BitString (targetWidth target v)) ≃ EntryIndex width target :=
    ⟨fun ⟨s, v, x, y⟩ => ⟨s, v, x, y⟩, fun ⟨s, v, x, y⟩ => ⟨s, v, x, y⟩,
      fun _ => rfl, fun _ => rfl⟩
  Fintype.ofEquiv _ e

/-- The entry label in each repetition, using the actual selected slices of the payloads. -/
def readEntries {N u : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (selector : Fin u → Fin N) (payload : Supply → ℕ)
    (hwidth : payloadWidth width selector = payload)
    (bits : (e : Incident v) → BitString (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (i : Fin u) : EntryIndex width target :=
  ⟨selector i, v, sequenceSlice width payload ⟨selector, hwidth⟩ bits i, output i⟩

/-- Check the local copies, the fixed selector range and the declared total payload.
A valid map entry returns its `u` scalar labels in copy order. -/
def localEntry {N u s : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (payload : Supply → ℕ)
    (x : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) :
    Option (Fin u → EntryIndex width target) :=
  (readSequence width payload (anchor v) x).map fun seq =>
    readEntries width target v seq.val payload seq.property (fun e => (x e).bits) output

/-- A checked local entry evaluates to its scalar monomial. Rejection evaluates to zero. -/
def evalEntry {R α : Type*} [CommMonoid R] [Zero R] {u : ℕ}
    (scalar : α → R) (labels : Option (Fin u → α)) : R :=
  labels.elim 0 (fun indices => ∏ i, scalar (indices i))

section

variable {N u s : ℕ}

section

variable {E : Type*}

/-- An assignment in the uncoupled sequence expansion, grouped by its chosen payload. -/
abbrev SequenceFields (width : Fin N → E → ℕ) (payload : E → ℕ) :=
  Σ selector : Sequences (u := u) width payload,
    (e : E) → (i : Fin u) → BitString (width (selector.val i) e)

/-- Copy the canonical selectors to all supply headers and concatenate each edge's payload. -/
def packSequence (width : Fin N → E → ℕ) (payload : E → ℕ) (hN : N ≤ 2 ^ s)
    (x : SequenceFields (u := u) width payload) (e : E) : SelectorField u s (payload e) :=
  ⟨encodeSelectors hN x.1.val,
    (sliceAtWidth (fun i => width (x.1.val i) e) (congrFun x.1.property e)).symm (x.2 e)⟩

/-- A physical assignment is admitted when it comes from one sequence of the stated width. -/
def ValidPacked (width : Fin N → E → ℕ) (payload : E → ℕ) (hN : N ≤ 2 ^ s)
    (x : (e : E) → SelectorField u s (payload e)) : Prop :=
  ∃ seq : Sequences (u := u) width payload, ∀ e, (x e).header = encodeSelectors hN seq.val

end

/-- Reading the incident fields of a packed assignment recovers its checked sequence. -/
theorem readSequence_packSequence {E : Type*} [Fintype E] {I : E → Prop} [Fintype (Subtype I)]
    (width : Fin N → E → ℕ) (payload : E → ℕ) (a : Subtype I) (hN : N ≤ 2 ^ s)
    (x : SequenceFields (u := u) width payload) :
    readSequence width payload a (fun e => packSequence width payload hN x e.val) = some x.1 :=
  (readSequence_eq_some_iff ..).mpr ⟨fun _ => rfl, decode_encodeSelectors hN _⟩

/-- The labels obtained from a packed term are exactly its base entries. -/
theorem localEntry_packSequence (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (hN : N ≤ 2 ^ s) (x : SequenceFields (u := u) width payload)
    (v : Party) (output : Fin u → BitString (targetWidth target v)) :
    localEntry width target v payload (fun e => packSequence width payload hN x e.val) output =
      some (fun i => ⟨x.1.val i, v, fun e => x.2 e.val i, output i⟩) := by
  rw [localEntry, readSequence_packSequence, Option.map_some]
  congr 1
  funext i
  unfold readEntries sequenceSlice packSequence
  congr 1
  funext e
  exact congrFun ((sliceAtWidth (fun j => width (x.1.val j) e.val)
    (congrFun x.1.property e.val)).apply_symm_apply (x.2 e.val)) i

/-- Any assignment passing the checks at every party decodes a single canonical sequence. -/
theorem validPacked_of_localEntries (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (hN : N ≤ 2 ^ s) (x : (e : Supply) → SelectorField u s (payload e))
    (output : (v : Party) → Fin u → BitString (targetWidth target v))
    (h : ∀ v, (localEntry width target v payload (fun e => x e.val) (output v)).isSome) :
    ValidPacked width payload hN x := by
  simp only [localEntry, Option.isSome_map, readSequence_isSome_iff] at h
  have common := (headers_agree_iff (fun e => (x e).header)).mp (fun v => (h v).1)
  obtain ⟨seq, decoded, hWidth⟩ := (h .a).2
  have hCanonical : encodeSelectors hN seq = (x .ac).header := encode_of_decodeSelectors hN decoded
  exact ⟨⟨seq, hWidth⟩, fun e => (common e).trans hCanonical.symm⟩

/-- The canonical sequence is unique because decoding its header recovers every selector. -/
theorem ValidPacked.unique {E : Type*} [Nonempty E] {width : Fin N → E → ℕ} {payload : E → ℕ}
    {hN : N ≤ 2 ^ s} {x : (e : E) → SelectorField u s (payload e)}
    (h : ValidPacked width payload hN x) :
    ∃! seq : Sequences (u := u) width payload, ∀ e, (x e).header = encodeSelectors hN seq.val := by
  obtain ⟨seq, hs⟩ := h
  refine ⟨seq, hs, fun t ht => ?_⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  have he := congrArg (decodeSelectors N) ((ht e).symm.trans (hs e))
  exact Subtype.ext (by simpa only [decode_encodeSelectors, Option.some.injEq] using he)

/-- A rejected local assignment contributes zero to the contraction. -/
theorem evalEntry_of_rejected {R α : Type*} [CommMonoid R] [Zero R]
    (scalar : α → R) {labels : Option (Fin u → α)} (h : ¬ labels.isSome) :
    evalEntry scalar labels = 0 := by
  cases labels <;> simp_all [evalEntry]

end

/-- The exponent of a scalar is the number of its occurrences in the checked entry. -/
def exponent {α : Type*} [DecidableEq α] {u : ℕ} (labels : Fin u → α) (scalar : α) : ℕ :=
  (Finset.univ.filter fun i => labels i = scalar).card

/-- No scalar exponent in a successful entry exceeds the number of copies. -/
theorem exponent_le {α : Type*} [DecidableEq α] {u : ℕ} (labels : Fin u → α) (scalar : α) :
    exponent labels scalar ≤ u := by
  exact (Finset.card_filter_le ..).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

/-- The product of the selected entries is exactly the monomial represented by its
exponent vector. This holds even when some prime-field scalars specialize to zero. -/
theorem evalEntry_eq_monomial {R α : Type*} [CommMonoid R] [Zero R] [Fintype α] [DecidableEq α]
    {u : ℕ} (scalar : α → R) (labels : Fin u → α) :
    evalEntry scalar (some labels) = ∏ k, scalar k ^ exponent labels k := by
  change (∏ i, scalar (labels i)) = _
  simpa only [Finset.prod_const, exponent] using
    (Finset.prod_fiberwise' Finset.univ labels scalar).symm

/-- The total degree of an admitted selector entry is the number of selected copies. -/
theorem sum_exponent {α : Type*} [Fintype α] [DecidableEq α] {u : ℕ}
    (labels : Fin u → α) : (∑ k, exponent labels k) = u := by
  have h := Fintype.sum_fiberwise labels (fun _ => (1 : ℕ))
  simpa only [exponent, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_subtype, Fintype.card_fin] using h

/-- When several local checks use the same scalar table, their product is a single monomial.
A rejected check kills the product. Repeated labels contribute their full multiplicities,
including repetitions across checks of different lengths. -/
theorem prod_evalEntry_eq_monomial {R α M : Type*} [CommMonoidWithZero R] [Fintype α]
    [DecidableEq α] [Fintype M] {u : M → ℕ} (scalar : α → R)
    (labels : (m : M) → Option (Fin (u m) → α)) :
    (∏ m, evalEntry scalar (labels m)) =
      if ∀ m, (labels m).isSome then
        ∏ k, scalar k ^ ∑ m, (labels m).elim 0 (fun l => exponent l k)
      else 0 := by
  classical
  split_ifs with h
  · simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun m _ => ?_
    cases he : labels m with
    | none => simpa [he] using h m
    | some l => exact evalEntry_eq_monomial scalar l
  · obtain ⟨m, hm⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ m) (evalEntry_of_rejected scalar hm)

end Cslib.Circuits.Frontier.SixPartyLayout

end
