/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.List.Sort
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PolyTime

/-!
# Word-level Diffie–Hellman private set intersection over decodable groups

Formalizes executable word-level algorithms, polynomial-time and uniform strict-(oracle-)PPT
certificates, and algebraic/random-oracle bridges for commutative Diffie–Hellman private set
intersection (`DHPSI.lean`, classically attributed to Meadows (1986) and Huberman–Franklin–Hogg
(1999), primary papers not consulted at source) over a `DecodablePrimeOrderGroupFamily` `F`.

Input sets of arbitrary bit strings `List Bool` and sets of encoded group elements are normalized
into strictly lexicographically sorted duplicate-free lists (`dhpsiCanonWords`), making wire
messages permutation- and duplicate-invariant representations of `Finset` messages in polynomial
time. Blinding keys are sampled with `PrimeOrderGroupFamily.sampleNonzeroExp` (from
`CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp`), within `1 / 2 ^ n` of uniform
units modulo `F.order d`.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonDiff`: canonical lexicographic set normalization,
  intersection, and set difference on lists of bit strings.
* `Cslib.Crypto.Protocols.DHPSI.DHPSIDoubleBlindedWord`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServerResponseWord`,
  `Cslib.Crypto.Protocols.DHPSI.encDHPSIOptWordList`: word-level message structures and silent
  optional word-list encoding.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiIsValidElemWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWords`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiDoubleBlindWords`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiQueryHashes`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientRound1Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServerRound2Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiFinalizeWords`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientFinalizeWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientRound3Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServerFinalizeWord`: executable 2-message and 3-message
  word-level `DH-PSI` algorithms with canonical non-identity subgroup validation (`Option` abort on
  malformed or identity elements).

## Main results

* `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_toFinset`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_eq_of_toFinset_eq`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_eq_self_of_pairwise`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_idem`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiCanonWords`: canonical word-set
  invariants and polynomial-time computability.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWord_eq_none_iff`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWords_eq_none_iff`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiDoubleBlindWords_eq_none_iff`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiFinalizeWords_eq_none_iff`: exact `Option` rejection
  characterizations.
* `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiClientRound1Word`,
  `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiServerRound2Word`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiClientFinalizeWord`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiClientRound3Word`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiServerFinalizeWord`: polynomial-time
  and uniform strict oracle-PPT certificates.
* `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiClientRound1Word_det`,
  `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiServerRound2Word_det`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiFinalizeWords_map_toFinset_encode`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientFinalizeWord_eq_inter`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServerFinalizeWord_eq_inter`: deterministic-RO execution
  and correctness bridges to `DHPSI.clientRound1`, `DHPSI.clientOutput`, and `DHPSI.serverOutput`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM OracleComp
open scoped NNReal

/-! ### Canonical lexicographic word-set normalization -/

/-- Insert a bit string into a strictly lexicographically sorted duplicate-free accumulator list. -/
private def insertSortedBits (acc : List (List Bool)) (x : List Bool) : List (List Bool) :=
  if x ∈ acc then acc
  else
    let k := acc.countP fun y => decide (y ≤ x) && !decide (y = x)
    acc.take k ++ x :: acc.drop k

private theorem countP_lt_eq_strict (acc : List (List Bool)) (x : List Bool) :
    (acc.countP fun y => decide (y ≤ x) && !decide (y = x)) = acc.countP (· < x) := by
  congr 1; funext y
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff,
    decide_eq_false_iff_not, decide_eq_true_iff, lt_iff_le_and_ne]

private theorem insertSortedBits_eq_insertSortedUnique {acc : List (List Bool)}
    (hacc : acc.Pairwise (· < ·)) (x : List Bool) :
    insertSortedBits acc x = List.insertSortedUnique x acc := by
  induction acc with
  | nil => simp [insertSortedBits, List.insertSortedUnique]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hacc
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hnx : x ∉ y :: ys := fun hmem => (List.mem_cons.mp hmem).elim
        (fun h => (ne_of_lt hxy) h) fun h => lt_irrefl x (hxy.trans (hy x h))
      have hcnt : ys.countP (· < x) = 0 := List.countP_eq_zero.mpr fun z hz => by
        rw [decide_eq_true_iff, not_lt]
        exact (hxy.trans (hy z hz)).le
      simp [insertSortedBits, List.insertSortedUnique, countP_lt_eq_strict, hnx, hcnt, hxy]
    · simp [insertSortedBits, List.insertSortedUnique]
    · have hih := ih hys
      have hnx : (x ∈ y :: ys ↔ x ∈ ys) := by simp [ne_of_gt hyx]
      simp only [insertSortedBits, List.insertSortedUnique, countP_lt_eq_strict, hnx,
        not_lt_of_gt hyx, ↓reduceIte, ne_of_gt hyx]
      by_cases hxys : x ∈ ys
      · have hys_eq : ys = List.insertSortedUnique x ys := by
          simpa only [insertSortedBits, hxys, ↓reduceIte] using hih
        simp only [hxys, ↓reduceIte]
        exact congrArg (y :: ·) hys_eq
      · have hys_eq : ys.take (ys.countP (· < x)) ++ x :: ys.drop (ys.countP (· < x)) =
            List.insertSortedUnique x ys := by
          simpa only [insertSortedBits, countP_lt_eq_strict, hxys, ↓reduceIte] using hih
        have hcnt' : (y :: ys).countP (· < x) = ys.countP (· < x) + 1 := by
          simp [hyx, Nat.add_comm]
        simp only [hxys, ↓reduceIte, hcnt', List.take_succ_cons, List.drop_succ_cons,
          List.cons_append, hys_eq]

/-- Canonical strictly lexicographically sorted duplicate-free representation of a list of bit
strings. Two lists yield the same canonical list if and only if they have the same `toFinset`. -/
@[expose] def dhpsiCanonWords (xs : List (List Bool)) : List (List Bool) :=
  xs.foldl (fun acc x =>
    if x ∈ acc then acc
    else
      let k := acc.countP fun y => decide (y ≤ x) && !decide (y = x)
      acc.take k ++ x :: acc.drop k) []

private theorem dhpsiCanonWords_eq_foldl (xs : List (List Bool)) :
    dhpsiCanonWords xs = xs.foldl insertSortedBits [] := rfl

private theorem dhpsiCanonWords_inv (xs : List (List Bool)) :
    (dhpsiCanonWords xs).Pairwise (· < ·) ∧ (∀ z, z ∈ dhpsiCanonWords xs ↔ z ∈ xs) ∧
      (∀ z ∈ dhpsiCanonWords xs, z ∈ xs) ∧ (dhpsiCanonWords xs).length ≤ xs.length := by
  suffices h : ∀ (l acc : List (List Bool)), acc.Pairwise (· < ·) →
      (l.foldl insertSortedBits acc).Pairwise (· < ·) ∧
        (∀ z, z ∈ l.foldl insertSortedBits acc ↔ z ∈ acc ∨ z ∈ l) ∧
        (l.foldl insertSortedBits acc).length ≤ acc.length + l.length by
    obtain ⟨hpw, hmem, hlen⟩ := h xs [] List.Pairwise.nil
    refine ⟨hpw, fun z => by simpa [dhpsiCanonWords_eq_foldl] using hmem z, ?_, ?_⟩
    · intro z hz
      rw [dhpsiCanonWords_eq_foldl] at hz
      exact ((hmem z).mp hz).resolve_left (by simp)
    · simpa [dhpsiCanonWords_eq_foldl] using hlen
  intro l
  induction l with
  | nil => intro acc hacc; exact ⟨hacc, fun _ => by simp, Nat.le_refl _⟩
  | cons a l ih =>
    intro acc hacc
    have heq := insertSortedBits_eq_insertSortedUnique hacc a
    have hacc' : (insertSortedBits acc a).Pairwise (· < ·) := heq ▸ hacc.insertSortedUnique a
    obtain ⟨hpw, hmem, hlen⟩ := ih (insertSortedBits acc a) hacc'
    refine ⟨hpw, fun z => ?_, ?_⟩
    · rw [List.foldl_cons, hmem z, heq, List.mem_insertSortedUnique, List.mem_cons]; tauto
    · have ha : (insertSortedBits acc a).length ≤ acc.length + 1 :=
        heq ▸ List.length_insertSortedUnique_le a acc
      simp only [List.foldl_cons, List.length_cons]
      omega

/-- The canonical list satisfies strict pairwise lexicographic order. -/
theorem pairwise_dhpsiCanonWords (xs : List (List Bool)) :
    (dhpsiCanonWords xs).Pairwise (· < ·) := (dhpsiCanonWords_inv xs).1

/-- Membership in `dhpsiCanonWords xs` agrees with membership in `xs`. -/
@[simp] theorem mem_dhpsiCanonWords {z : List Bool} {xs : List (List Bool)} :
    z ∈ dhpsiCanonWords xs ↔ z ∈ xs := (dhpsiCanonWords_inv xs).2.1 z

/-- The canonical list contains no duplicates. -/
theorem nodup_dhpsiCanonWords (xs : List (List Bool)) : (dhpsiCanonWords xs).Nodup :=
  (pairwise_dhpsiCanonWords xs).imp ne_of_lt

/-- The canonical list has length at most the input list length. -/
theorem length_dhpsiCanonWords_le (xs : List (List Bool)) :
    (dhpsiCanonWords xs).length ≤ xs.length := (dhpsiCanonWords_inv xs).2.2.2

/-- The `toFinset` of `dhpsiCanonWords xs` equals `xs.toFinset`. -/
@[simp] theorem dhpsiCanonWords_toFinset (xs : List (List Bool)) :
    (dhpsiCanonWords xs).toFinset = xs.toFinset := by
  ext z; simp only [List.mem_toFinset, mem_dhpsiCanonWords]

private theorem eq_of_pairwise_lt_mem_iff {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  (List.perm_of_nodup_nodup_toFinset_eq (hp₁.imp fun h => h.ne) (hp₂.imp fun h => h.ne)
    (Finset.ext fun x => by simpa using h x)).eq_of_pairwise'
    (hp₁.imp fun h => h.le) (hp₂.imp fun h => h.le)

/-- Two word lists with equal `toFinset` produce the exact same `dhpsiCanonWords` list. -/
theorem dhpsiCanonWords_eq_of_toFinset_eq {xs₁ xs₂ : List (List Bool)}
    (h : xs₁.toFinset = xs₂.toFinset) : dhpsiCanonWords xs₁ = dhpsiCanonWords xs₂ :=
  eq_of_pairwise_lt_mem_iff (pairwise_dhpsiCanonWords xs₁) (pairwise_dhpsiCanonWords xs₂)
    fun x => by
      rw [mem_dhpsiCanonWords, mem_dhpsiCanonWords, ← List.mem_toFinset,
        ← List.mem_toFinset (a := x), h]

/-- Canonical sorting leaves any strictly sorted word list unchanged. -/
theorem dhpsiCanonWords_eq_self_of_pairwise {xs : List (List Bool)} (h : xs.Pairwise (· < ·)) :
    dhpsiCanonWords xs = xs :=
  eq_of_pairwise_lt_mem_iff (pairwise_dhpsiCanonWords xs) h fun _ => mem_dhpsiCanonWords

/-- Canonical sorting is idempotent. -/
@[simp] theorem dhpsiCanonWords_idem (xs : List (List Bool)) :
    dhpsiCanonWords (dhpsiCanonWords xs) = dhpsiCanonWords xs :=
  dhpsiCanonWords_eq_self_of_pairwise (pairwise_dhpsiCanonWords xs)

private theorem computableInPolyTime_insertSortedBits :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insertSortedBits p.1 p.2)
      (encProd (encList encBits) encBits) (encList encBits) := by
  have hcnt : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool =>
        p.1.countP fun y => decide (y ≤ p.2) && !decide (y = p.2))
      (encProd (encList encBits) encBits) encUnary :=
    ComputableInPolyTime.countPWithInput (.fst _ _)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bits_lex_le.comp
          ((ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _))))
        (by polytime))
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_mem (.fst _ _) (.snd _ _))
    (.fst _ _)
    ((ComputableInPolyTime.listTakeWithInput (.fst _ _) hcnt).listAppend'
      ((ComputableInPolyTime.snd _ _).cons'
        (ComputableInPolyTime.listDropWithInput (.fst _ _) hcnt)))

/-- Canonical lexicographic set normalization is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiCanonWords {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List (List Bool)} (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiCanonWords (xs c)) encIn (encList encBits) := by
  let inv (c : γ) (acc : List (List Bool)) : Prop :=
    acc.Pairwise (· < ·) ∧ ∀ z ∈ acc, z ∈ xs c
  have hsize : PolyBounded (fun c => (encIn c).length)
      (fun c => (xs c).length * (2 * (encList encBits (xs c)).length + 1)) := by
    have hlen : PolyBounded (fun c => (encIn c).length) (fun c => (xs c).length) := by
      simpa only [encUnary_apply, List.length_replicate] using
        (ComputableInPolyTime.length_list' hxs).polyBounded_length
    exact hlen.mul (((PolyBounded.const 2).mul hxs.polyBounded_length).add (.const 1))
  refine ComputableInPolyTime.foldl_inv hxs (.const []) computableInPolyTime_insertSortedBits
    inv (fun _ => ⟨List.Pairwise.nil, fun _ h => by cases h⟩) ?_ hsize ?_
  · rintro c acc a ha ⟨hpw, hsub⟩
    have heq := insertSortedBits_eq_insertSortedUnique hpw a
    refine ⟨(show (insertSortedBits acc a).Pairwise (· < ·) from heq ▸ hpw.insertSortedUnique a),
      fun z hz => ?_⟩
    change z ∈ insertSortedBits acc a at hz
    rw [heq, List.mem_insertSortedUnique] at hz
    exact hz.elim (fun e => e ▸ ha) (hsub z)
  · rintro c acc ⟨hpw, hsub⟩
    have hcard : acc.length ≤ (xs c).length := by
      rw [← List.toFinset_card_of_nodup (hpw.imp ne_of_lt)]
      exact (Finset.card_le_card (Finset.subset_iff.mpr fun z hz =>
        List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz)))).trans (List.toFinset_card_le _)
    exact length_encList_le_mul encBits hcard fun z hz =>
      SizedListEncoding.length_elem_le (encA := encBits) (xs c) z (hsub z hz)

/-- Canonical strictly sorted intersection of two word lists. -/
@[expose] def dhpsiCanonInter (xs ys : List (List Bool)) : List (List Bool) :=
  dhpsiCanonWords (xs.filter fun x => decide (x ∈ ys))

/-- `dhpsiCanonInter xs ys` satisfies strict pairwise lexicographic order. -/
theorem pairwise_dhpsiCanonInter (xs ys : List (List Bool)) :
    (dhpsiCanonInter xs ys).Pairwise (· < ·) := pairwise_dhpsiCanonWords _

/-- Membership in `dhpsiCanonInter xs ys` characterizes the set intersection `x ∈ xs ∧ x ∈ ys`. -/
@[simp] theorem mem_dhpsiCanonInter {x : List Bool} {xs ys : List (List Bool)} :
    x ∈ dhpsiCanonInter xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  simp [dhpsiCanonInter, mem_dhpsiCanonWords]

/-- `dhpsiCanonInter xs ys` contains no duplicates. -/
theorem nodup_dhpsiCanonInter (xs ys : List (List Bool)) : (dhpsiCanonInter xs ys).Nodup :=
  nodup_dhpsiCanonWords _

/-- `dhpsiCanonInter` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiCanonInter {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List (List Bool)}
    (hx : ComputableInPolyTime xs encIn (encList encBits))
    (hy : ComputableInPolyTime ys encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiCanonInter (xs c) (ys c)) encIn (encList encBits) := by
  unfold dhpsiCanonInter
  exact computableInPolyTime_dhpsiCanonWords
    (ComputableInPolyTime.filterWithInput hx
      (ComputableInPolyTime.decide_mem (hy.comp (.fst _ _)) (.snd _ _)))

/-- Canonical strictly sorted set difference `xs \ ys` of two word lists. -/
@[expose] def dhpsiCanonDiff (xs ys : List (List Bool)) : List (List Bool) :=
  dhpsiCanonWords (xs.filter fun x => !decide (x ∈ ys))

/-- `dhpsiCanonDiff xs ys` satisfies strict pairwise lexicographic order. -/
theorem pairwise_dhpsiCanonDiff (xs ys : List (List Bool)) :
    (dhpsiCanonDiff xs ys).Pairwise (· < ·) := pairwise_dhpsiCanonWords _

/-- Membership in `dhpsiCanonDiff xs ys` characterizes `x ∈ xs ∧ x ∉ ys`. -/
@[simp] theorem mem_dhpsiCanonDiff {x : List Bool} {xs ys : List (List Bool)} :
    x ∈ dhpsiCanonDiff xs ys ↔ x ∈ xs ∧ x ∉ ys := by
  simp [dhpsiCanonDiff, mem_dhpsiCanonWords]

/-- `dhpsiCanonDiff xs ys` contains no duplicates. -/
theorem nodup_dhpsiCanonDiff (xs ys : List (List Bool)) : (dhpsiCanonDiff xs ys).Nodup :=
  nodup_dhpsiCanonWords _

/-- `dhpsiCanonDiff` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiCanonDiff {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List (List Bool)}
    (hx : ComputableInPolyTime xs encIn (encList encBits))
    (hy : ComputableInPolyTime ys encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiCanonDiff (xs c) (ys c)) encIn (encList encBits) := by
  unfold dhpsiCanonDiff
  have hpred : ComputableInPolyTime
      (fun p : γ × List Bool => !decide (p.2 ∈ ys p.1)) (encProd encIn encBits) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_mem (hy.comp (.fst _ _)) (.snd _ _))
  exact computableInPolyTime_dhpsiCanonWords (ComputableInPolyTime.filterWithInput hx hpred)

/-! ### Word-level protocol structures -/

/-- Word-level double-blinded input/output pair matching `DHPSI.DoubleBlindedPair`. -/
@[ext] structure DHPSIDoubleBlindedWord where
  /-- Single-blinded element word. -/
  inputWord : List Bool
  /-- Double-blinded element word. -/
  outputWord : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIDoubleBlindedWord`. -/
enc_structure encDHPSIDoubleBlindedWord : DHPSIDoubleBlindedWord where
  inputWord : encBits, outputWord : encBits

/-- Word-level Round 2 server response matching `DHPSI.ServerResponse`. -/
@[ext] structure DHPSIServerResponseWord where
  /-- Double-blinded client pairs in canonical input order. -/
  echoed : List DHPSIDoubleBlindedWord
  /-- Server's blinded set elements in canonical order. -/
  serverBlinded : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIServerResponseWord`. -/
enc_structure encDHPSIServerResponseWord : DHPSIServerResponseWord where
  echoed : (encList encDHPSIDoubleBlindedWord), serverBlinded : (encList encBits)

/-- Silent optional encoding of a list of bit-strings (`encSilentOption (encList encBits)`). -/
abbrev encDHPSIOptWordList : Option (List (List Bool)) ↪ List Bool :=
  encSilentOption (encList encBits)

private theorem computableInPolyTime_silentIte {γ α : Type} {encIn : γ ↪ List Bool}
    {encOut : α ↪ List Bool} {p : γ → Bool} {f : γ → α}
    (hp : ComputableInPolyTime p encIn encBool) (hf : ComputableInPolyTime f encIn encOut) :
    ComputableInPolyTime (fun c => if p c then some (f c) else none)
      encIn (encSilentOption encOut) :=
  hp.ite ((ComputableInPolyTime.optionSome encOut).comp hf) (.const none)

/-! ### Word-level algorithms and uniform strict PPT certificates -/

section WordAlgorithms

variable (F : DecodablePrimeOrderGroupFamily)

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_smul_comp
  PrimeOrderGroupFamily.computableInPolyTime_encode_zero
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app

/-- Canonical non-identity prime-order subgroup element predicate: `F.isElem (d, w)` holds and `w`
is not the group identity `F.encode d 0`. -/
@[expose] def dhpsiIsValidElemWord (d : F.Desc) (w : List Bool) : Bool :=
  F.isElem (d, w) && (w != F.encode d 0)

/-- `dhpsiIsValidElemWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiIsValidElemWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiIsValidElemWord F (d c) (w c)) encIn encBool := by
  polytime [dhpsiIsValidElemWord]

/-- On an encoded group element `F.encode d x`, `dhpsiIsValidElemWord` holds iff `x ≠ 0`. -/
@[simp] theorem dhpsiIsValidElemWord_encode (d : F.Desc) (x : F.Carrier d) :
    dhpsiIsValidElemWord F d (F.encode d x) = decide (x ≠ 0) := by
  rw [Bool.eq_iff_iff]
  simp [dhpsiIsValidElemWord, (F.encode_injective d).eq_iff]

/-- Word-level blinding of one encoded element `w` by exponent `e`: validates canonical
non-identity subgroup membership `dhpsiIsValidElemWord F d w` and non-identity blinded output
`F.smul (d, e, w) != F.encode d 0`, returning `some (F.smul (d, e, w))` or `none`. -/
@[expose] def dhpsiBlindWord (d : F.Desc) (e : ℕ) (w : List Bool) : Option (List Bool) :=
  if dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0) then
    some (F.smul (d, e, w))
  else
    none

/-- `dhpsiBlindWord` is computable in polynomial time under `encSilentOption encBits`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiBlindWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiBlindWord F (d c) (e c) (w c))
      encIn (encSilentOption encBits) :=
  computableInPolyTime_silentIte (by polytime) (F.computableInPolyTime_smul_comp hd he hw)

/-- `dhpsiBlindWord` rejects with `none` iff `w` fails canonical subgroup membership, equals
`F.encode d 0`, or blinds to `F.encode d 0`. -/
theorem dhpsiBlindWord_eq_none_iff (d : F.Desc) (e : ℕ) (w : List Bool) :
    dhpsiBlindWord F d e w = none ↔
      F.isElem (d, w) = false ∨ w = F.encode d 0 ∨ F.smul (d, e, w) = F.encode d 0 := by
  simp only [dhpsiBlindWord, dhpsiIsValidElemWord, ite_eq_right_iff, reduceCtorEq, imp_false,
    Bool.and_eq_true, bne_iff_ne]
  rcases F.isElem (d, w) <;> simp
  tauto

/-- Word-level set blinding: validate and blind every word in `ws`, returning `some` of the
canonically sorted and deduplicated list when every word in `ws` succeeds under `dhpsiBlindWord`,
or `none` if any word fails subgroup or non-identity validation. -/
@[expose] def dhpsiBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    Option (List (List Bool)) :=
  if ws.all (fun w => dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0)) then
    some (dhpsiCanonWords (ws.map fun w => F.smul (d, e, w)))
  else
    none

/-- `dhpsiBlindWords` is computable in polynomial time under `encDHPSIOptWordList`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiBlindWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiBlindWords F (d c) (e c) (ws c))
      encIn encDHPSIOptWordList :=
  computableInPolyTime_silentIte (by polytime) (by polytime)

/-- `dhpsiBlindWords` rejects with `none` iff some word in `ws` fails `dhpsiBlindWord`. -/
theorem dhpsiBlindWords_eq_none_iff (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    dhpsiBlindWords F d e ws = none ↔ ∃ w ∈ ws, dhpsiBlindWord F d e w = none := by
  simp [dhpsiBlindWords, dhpsiBlindWord]

/-- Word-level double-blinding of a set `ws` under exponent `e`, returning `some` of the pairs
sorted by their canonical input word when every word in `ws` succeeds under `dhpsiBlindWord`, or
`none` if any word fails subgroup or non-identity validation. -/
@[expose] def dhpsiDoubleBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    Option (List DHPSIDoubleBlindedWord) :=
  if ws.all (fun u => dhpsiIsValidElemWord F d u && (F.smul (d, e, u) != F.encode d 0)) then
    some ((dhpsiCanonWords ws).map fun u => ⟨u, F.smul (d, e, u)⟩)
  else
    none

/-- `dhpsiDoubleBlindWords` is computable in polynomial time under
`encSilentOption (encList encDHPSIDoubleBlindedWord)`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiDoubleBlindWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiDoubleBlindWords F (d c) (e c) (ws c))
      encIn (encSilentOption (encList encDHPSIDoubleBlindedWord)) :=
  computableInPolyTime_silentIte (by polytime) (by polytime)

/-- `dhpsiDoubleBlindWords` rejects with `none` iff some word in `ws` fails `dhpsiBlindWord`. -/
theorem dhpsiDoubleBlindWords_eq_none_iff (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    dhpsiDoubleBlindWords F d e ws = none ↔ ∃ u ∈ ws, dhpsiBlindWord F d e u = none := by
  simp [dhpsiDoubleBlindWords, dhpsiBlindWord]

end WordAlgorithms

/-- Framed bit-string encoding of queried `(word, hash)` pairs `(x, H(x))`. -/
abbrev encDHPSIHashPairs : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Query the word random oracle `H` on each canonical item of `xs`, truncating each reply to
`limit` bits and returning `(x, H(x))` pairs. -/
@[expose] def dhpsiQueryHashes (limit : ℕ) (xs : List (List Bool)) :
    FunctionOracleComp Unit (List (List Bool × List Bool)) :=
  (dhpsiCanonWords xs).mapM fun x => (x, ·) <$> (List.take limit <$> ProbOracleComp.query ((), x))

private theorem map_zip_mapM_eq {Operation α β : Type} (f : α → FunctionOracleComp Operation β) :
    ∀ l : List α,
      (fun r => l.zip r) <$> l.mapM f = l.mapM fun x => (x, ·) <$> f x
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      List.zip_cons_cons]
    congr 1; funext b
    have ih := map_zip_mapM_eq f l
    simp only [map_eq_bind_pure_comp] at ih
    rw [← ih, bind_assoc]
    simp only [pure_bind, Function.comp_apply]

section WordAlgorithmsCont

variable (F : DecodablePrimeOrderGroupFamily)

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_smul_comp
  PrimeOrderGroupFamily.computableInPolyTime_encode_zero
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app

/-- Querying the word random oracle on canonical items is uniform strict oracle PPT. -/
theorem isOraclePPTOn_dhpsiQueryHashes {γ : Type} {encIn : γ ↪ List Bool}
    {limit : γ → ℕ} {xs : γ → List (List Bool)}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    IsOraclePPTOn encIn encDHPSIHashPairs
      (fun c => dhpsiQueryHashes (limit c) (xs c)) := by
  have hq : IsOraclePPTOn encIn (encList encBits) fun c =>
      (dhpsiCanonWords (xs c)).mapM fun x =>
        List.take (limit c) <$> ProbOracleComp.query ((), x) :=
    IsOraclePPTOn.mapM_query_take () (computableInPolyTime_dhpsiCanonWords hxs) hlim
  have hzip : IsOraclePPTOn encIn (encList (encProd encBits encBits)) fun c =>
      (fun p : List (List Bool) × List (List Bool) => p.1.zip p.2) <$>
        ((fun b => (dhpsiCanonWords (xs c), b)) <$>
          (dhpsiCanonWords (xs c)).mapM fun x =>
            List.take (limit c) <$> ProbOracleComp.query ((), x)) :=
    (hq.pair' (computableInPolyTime_dhpsiCanonWords hxs)).map
      (ComputableInPolyTime.zip encBits encBits)
  refine hzip.congr fun c Store oracle s => ?_
  have heq : (fun p : List (List Bool) × List (List Bool) => p.1.zip p.2) <$>
      ((fun b => (dhpsiCanonWords (xs c), b)) <$>
        (dhpsiCanonWords (xs c)).mapM fun x =>
          List.take (limit c) <$> ProbOracleComp.query ((), x)) =
      dhpsiQueryHashes (limit c) (xs c) := by
    simp only [Functor.map_map, dhpsiQueryHashes]
    exact map_zip_mapM_eq _ (dhpsiCanonWords (xs c))
  rw [heq]

/-- Word-level client Round 1: query `H` on `dhpsiCanonWords A`, validate and blind by `α`, and
sort canonically (returning `none` if any hash fails validation). -/
@[expose] def dhpsiClientRound1Word (limit : ℕ) (d : F.Desc) (α : ℕ)
    (A : List (List Bool)) : FunctionOracleComp Unit (Option (List (List Bool))) := do
  let hA ← dhpsiQueryHashes limit A
  return dhpsiBlindWords F d α (hA.map Prod.snd)

/-- Word-level server Round 2: validate and double-blind `msg₁` by `β` and validate and blind
hashed `B` items by `β`, returning `none` if any element fails validation. -/
@[expose] def dhpsiServerRound2Word (limit : ℕ) (d : F.Desc) (β : ℕ)
    (msg₁ B : List (List Bool)) : FunctionOracleComp Unit (Option DHPSIServerResponseWord) := do
  let hB ← dhpsiQueryHashes limit B
  return (dhpsiDoubleBlindWords F d β msg₁).bind fun echoed =>
    (dhpsiBlindWords F d β (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)

/-- Shared word-level finalization matching `DHPSI.finalizeIntersection`: validates that every
element in `peerBlinded` and `hSelf` succeeds under `dhpsiBlindWord` and every pair in `echoed`
has valid non-identity subgroup `inputWord` and `outputWord`, returning `none` on any malformed or
identity word; otherwise keeps `p.1` from `hSelf` whose blinded hash `e • p.2` appears in `echoed`
paired with an output in `dhpsiBlindWords F d e peerBlinded`, canonically sorted. -/
@[expose] def dhpsiFinalizeWords (d : F.Desc) (e : ℕ) (hSelf : List (List Bool × List Bool))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool)) :
    Option (List (List Bool)) :=
  if peerBlinded.all (fun w => dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0)) &&
      hSelf.all (fun p => dhpsiIsValidElemWord F d p.2 && (F.smul (d, e, p.2) != F.encode d 0)) &&
      echoed.all (fun pair =>
        dhpsiIsValidElemWord F d pair.inputWord && dhpsiIsValidElemWord F d pair.outputWord) then
    let blindedPeer := dhpsiCanonWords (peerBlinded.map fun w => F.smul (d, e, w))
    some (dhpsiCanonWords ((hSelf.filter fun p =>
      let u := F.smul (d, e, p.2)
      echoed.any fun pair => pair.inputWord == u && decide (pair.outputWord ∈ blindedPeer)).map
      Prod.fst))
  else
    none

/-- `dhpsiFinalizeWords` rejects with `none` iff some element in `peerBlinded` or `hSelf` fails
`dhpsiBlindWord`, or some pair in `echoed` has `inputWord` or `outputWord` failing
`dhpsiIsValidElemWord`. -/
theorem dhpsiFinalizeWords_eq_none_iff (d : F.Desc) (e : ℕ)
    (hSelf : List (List Bool × List Bool)) (echoed : List DHPSIDoubleBlindedWord)
    (peerBlinded : List (List Bool)) :
    dhpsiFinalizeWords F d e hSelf echoed peerBlinded = none ↔
      (∃ w ∈ peerBlinded, dhpsiBlindWord F d e w = none) ∨
      (∃ p ∈ hSelf, dhpsiBlindWord F d e p.2 = none) ∨
      (∃ pair ∈ echoed,
        dhpsiIsValidElemWord F d pair.inputWord = false ∨
        dhpsiIsValidElemWord F d pair.outputWord = false) := by
  have hite {α : Type} {c : Bool} {x : α} : (if c then some x else none) = none ↔ c = false := by
    cases c <;> simp
  have h1 : (peerBlinded.all fun w =>
      dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0)) = false ↔
      ∃ w ∈ peerBlinded, dhpsiBlindWord F d e w = none := by
    simp [dhpsiBlindWord]
  have h2 : (hSelf.all fun p =>
      dhpsiIsValidElemWord F d p.2 && (F.smul (d, e, p.2) != F.encode d 0)) = false ↔
      ∃ p ∈ hSelf, dhpsiBlindWord F d e p.2 = none := by
    simp [dhpsiBlindWord]
  have h3 : (echoed.all fun pair =>
      dhpsiIsValidElemWord F d pair.inputWord && dhpsiIsValidElemWord F d pair.outputWord) = false ↔
      ∃ pair ∈ echoed,
        dhpsiIsValidElemWord F d pair.inputWord = false ∨
        dhpsiIsValidElemWord F d pair.outputWord = false := by
    simp only [← Bool.not_eq_true, List.all_eq_true, Bool.and_eq_true, not_forall, not_and_or,
      exists_prop]
  rw [dhpsiFinalizeWords, hite, Bool.and_eq_false_iff, Bool.and_eq_false_iff, or_assoc,
    h1, h2, h3]

/-- Word-level 2-message client intersection finalization, returning `none` if any peer response
word or local hash fails canonical non-identity subgroup validation. -/
@[expose] def dhpsiClientFinalizeWord (d : F.Desc) (α : ℕ)
    (hA : List (List Bool × List Bool)) (resp : DHPSIServerResponseWord) :
    Option (List (List Bool)) :=
  dhpsiFinalizeWords F d α hA resp.echoed resp.serverBlinded

/-- Word-level client Round 3 response for 3-message `DH-PSI`: validate and double-blind
`resp.serverBlinded` under `α`. -/
@[expose] def dhpsiClientRound3Word (d : F.Desc) (α : ℕ)
    (resp : DHPSIServerResponseWord) : Option (List DHPSIDoubleBlindedWord) :=
  dhpsiDoubleBlindWords F d α resp.serverBlinded

/-- Word-level 3-message server intersection finalization, returning `none` if any peer message
word or local hash fails canonical non-identity subgroup validation. -/
@[expose] def dhpsiServerFinalizeWord (d : F.Desc) (β : ℕ)
    (hB : List (List Bool × List Bool)) (echoed₂ : List DHPSIDoubleBlindedWord)
    (msg₁ : List (List Bool)) : Option (List (List Bool)) :=
  dhpsiFinalizeWords F d β hB echoed₂ msg₁

/-- `dhpsiClientRound1Word` runs in strict uniform oracle polynomial time. -/
theorem isOraclePPTOn_dhpsiClientRound1Word {γ : Type} {encIn : γ ↪ List Bool}
    {limit α : γ → ℕ} {d : γ → F.Desc} {A : γ → List (List Bool)}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hα : ComputableInPolyTime α encIn encNat)
    (hA : ComputableInPolyTime A encIn (encList encBits)) :
    IsOraclePPTOn encIn encDHPSIOptWordList
      (fun c => dhpsiClientRound1Word F (limit c) (d c) (α c) (A c)) := by
  refine ((isOraclePPTOn_dhpsiQueryHashes hlim hA).map_with
      (f := fun c h => dhpsiBlindWords F (d c) (α c) (h.map Prod.snd)) (by polytime)).congr
    fun _ _ _ _ => by simp [dhpsiClientRound1Word, bind_pure_comp]

/-- `dhpsiServerRound2Word` runs in strict uniform oracle polynomial time. -/
theorem isOraclePPTOn_dhpsiServerRound2Word {γ : Type} {encIn : γ ↪ List Bool}
    {limit β : γ → ℕ} {d : γ → F.Desc} {msg₁ B : γ → List (List Bool)}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hβ : ComputableInPolyTime β encIn encNat)
    (hmsg : ComputableInPolyTime msg₁ encIn (encList encBits))
    (hB : ComputableInPolyTime B encIn (encList encBits)) :
    IsOraclePPTOn encIn (encSilentOption encDHPSIServerResponseWord)
      (fun c => dhpsiServerRound2Word F (limit c) (d c) (β c) (msg₁ c) (B c)) := by
  let post (c : γ) (h : List (List Bool × List Bool)) : Option DHPSIServerResponseWord :=
    if (msg₁ c).all (fun u =>
          dhpsiIsValidElemWord F (d c) u &&
            (F.smul (d c, β c, u) != F.encode (d c) 0)) &&
        (h.map Prod.snd).all (fun w =>
          dhpsiIsValidElemWord F (d c) w &&
            (F.smul (d c, β c, w) != F.encode (d c) 0)) then
      some ⟨(dhpsiCanonWords (msg₁ c)).map fun u => ⟨u, F.smul (d c, β c, u)⟩,
        dhpsiCanonWords ((h.map Prod.snd).map fun w => F.smul (d c, β c, w))⟩
    else
      none
  have hpost : ComputableInPolyTime (fun p : γ × List (List Bool × List Bool) => post p.1 p.2)
      (encProd encIn encDHPSIHashPairs) (encSilentOption encDHPSIServerResponseWord) :=
    computableInPolyTime_silentIte (by polytime) (by polytime)
  refine ((isOraclePPTOn_dhpsiQueryHashes hlim hB).map_with (f := post) hpost).congr
    fun c _ oracle s => ?_
  simp only [dhpsiServerRound2Word, post, dhpsiDoubleBlindWords, dhpsiBlindWords, bind_pure_comp]
  refine congrArg
    (fun f => ProbOracleComp.runWith oracle (f <$> dhpsiQueryHashes (limit c) (B c)) s)
    (funext fun h => ?_)
  split_ifs <;> simp_all

/-- `dhpsiFinalizeWords` is computable in polynomial time under `encDHPSIOptWordList`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiFinalizeWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {hSelf : γ → List (List Bool × List Bool)}
    {echoed : γ → List DHPSIDoubleBlindedWord} {peerBlinded : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (he : ComputableInPolyTime e encIn encNat)
    (hh : ComputableInPolyTime hSelf encIn encDHPSIHashPairs)
    (hecho : ComputableInPolyTime echoed encIn (encList encDHPSIDoubleBlindedWord))
    (hpeer : ComputableInPolyTime peerBlinded encIn (encList encBits)) :
    ComputableInPolyTime
      (fun c => dhpsiFinalizeWords F (d c) (e c) (hSelf c) (echoed c) (peerBlinded c))
      encIn encDHPSIOptWordList :=
  computableInPolyTime_silentIte (by polytime) (by polytime)

/-- `dhpsiClientFinalizeWord` is computable in polynomial time under `encDHPSIOptWordList`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiClientFinalizeWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {α : γ → ℕ} {hA : γ → List (List Bool × List Bool)}
    {resp : γ → DHPSIServerResponseWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hα : ComputableInPolyTime α encIn encNat)
    (hh : ComputableInPolyTime hA encIn encDHPSIHashPairs)
    (hresp : ComputableInPolyTime resp encIn encDHPSIServerResponseWord) :
    ComputableInPolyTime (fun c => dhpsiClientFinalizeWord F (d c) (α c) (hA c) (resp c))
      encIn encDHPSIOptWordList := by
  unfold dhpsiClientFinalizeWord
  fun_prop

/-- `dhpsiClientRound3Word` is computable in polynomial time under
`encSilentOption (encList encDHPSIDoubleBlindedWord)`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiClientRound3Word {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {α : γ → ℕ} {resp : γ → DHPSIServerResponseWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hα : ComputableInPolyTime α encIn encNat)
    (hresp : ComputableInPolyTime resp encIn encDHPSIServerResponseWord) :
    ComputableInPolyTime (fun c => dhpsiClientRound3Word F (d c) (α c) (resp c))
      encIn (encSilentOption (encList encDHPSIDoubleBlindedWord)) := by
  unfold dhpsiClientRound3Word
  fun_prop

/-- `dhpsiServerFinalizeWord` is computable in polynomial time under `encDHPSIOptWordList`. -/
@[fun_prop] theorem computableInPolyTime_dhpsiServerFinalizeWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {β : γ → ℕ} {hB : γ → List (List Bool × List Bool)}
    {echoed₂ : γ → List DHPSIDoubleBlindedWord} {msg₁ : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hβ : ComputableInPolyTime β encIn encNat)
    (hh : ComputableInPolyTime hB encIn encDHPSIHashPairs)
    (hecho : ComputableInPolyTime echoed₂ encIn (encList encDHPSIDoubleBlindedWord))
    (hmsg : ComputableInPolyTime msg₁ encIn (encList encBits)) :
    ComputableInPolyTime
      (fun c => dhpsiServerFinalizeWord F (d c) (β c) (hB c) (echoed₂ c) (msg₁ c))
      encIn encDHPSIOptWordList := by
  unfold dhpsiServerFinalizeWord
  fun_prop

/-! ### Algebraic and random-oracle bridges to `DHPSI.lean` -/

private theorem unit_val_cast_ne_zero (d : F.Desc) (α : (ZMod (F.order d))ˣ) :
    (((α : ZMod (F.order d)).val : ℕ) : ZMod (F.order d)) ≠ 0 := by
  rw [ZMod.natCast_zmod_val]
  exact Units.ne_zero α

private theorem stateT_lift_pure {Store α : Type} (x : α) (s : Store) :
    StateT.lift (m := PMF) (PMF.pure x) s = PMF.pure (x, s) := by
  simp [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]

private theorem runWith_pure_mapM {Store : Type} (f : List Bool → List Bool)
    (ls : List (List Bool)) (limit : ℕ) (hlim : ∀ x ∈ ls, (f x).length ≤ limit) (s : Store) :
    ProbOracleComp.runWith (fun q => StateT.lift (PMF.pure (f q.2)))
      (ls.mapM fun x => (x, ·) <$> (List.take limit <$> ProbOracleComp.query ((), x))) s =
      PMF.pure (ls.map fun x => (x, f x), s) := by
  induction ls with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons a ls ih =>
    simp only [List.mapM_cons, List.map_cons, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, stateT_lift_pure, PMF.map,
      Function.comp_apply, Prod.map_apply, id_eq,
      List.take_of_length_le (hlim a List.mem_cons_self), PMF.pure_bind]
    rw [ih (fun x hx => hlim x (List.mem_cons_of_mem a hx))]
    simp [ProbOracleComp.runWith_pure]

/-- Running `dhpsiQueryHashes` against a deterministic group-valued oracle `H` returns exact
`(x, F.encode d (H x))` pairs whenever `limit` covers `F.encode d (H x)`. -/
theorem runWith_dhpsiQueryHashes_det {Store : Type} (d : F.Desc) (H : List Bool → F.Carrier d)
    (xs : List (List Bool)) (limit : ℕ)
    (hlim : ∀ x ∈ xs, (F.encode d (H x)).length ≤ limit) (s : Store) :
    ProbOracleComp.runWith
      (fun q : Unit × List Bool => StateT.lift (PMF.pure (F.encode d (H q.2))))
      (dhpsiQueryHashes limit xs) s =
      PMF.pure ((dhpsiCanonWords xs).map fun x => (x, F.encode d (H x)), s) :=
  runWith_pure_mapM (fun x => F.encode d (H x)) (dhpsiCanonWords xs) limit
    (fun x hx => hlim x (mem_dhpsiCanonWords.mp hx)) s

/-- On a canonical group encoding `F.encode d x`, `dhpsiBlindWord` returns `none` when `x = 0` or
`(e : ZMod (F.order d)) = 0`, and `some (F.encode d ((e : ZMod (F.order d)) • x))` otherwise. -/
theorem dhpsiBlindWord_encode (d : F.Desc) (e : ℕ) (x : F.Carrier d) :
    dhpsiBlindWord F d e (F.encode d x) =
      if x = 0 ∨ (e : ZMod (F.order d)) = 0 then none
      else some (F.encode d ((e : ZMod (F.order d)) • x)) := by
  simp only [dhpsiBlindWord, dhpsiIsValidElemWord_encode, F.smul_encode]
  have h0 : (F.encode d ((e : ZMod (F.order d)) • x) != F.encode d 0) =
      decide ((e : ZMod (F.order d)) ≠ 0 ∧ x ≠ 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, Ne, (F.encode_injective d).eq_iff,
      smul_eq_zero, not_or]
  rw [h0]
  by_cases hx : x = 0 <;> by_cases he : (e : ZMod (F.order d)) = 0 <;> simp [hx, he]

private theorem all_canBlind_iff_zero_notMem (d : F.Desc) (α : (ZMod (F.order d))ˣ)
    (S : Finset (F.Carrier d)) (ws : List (List Bool))
    (hws : ws.toFinset = S.image (F.encode d)) :
    (ws.all fun w =>
      dhpsiIsValidElemWord F d w &&
        (F.smul (d, (α : ZMod (F.order d)).val, w) != F.encode d 0)) = true ↔
      (0 : F.Carrier d) ∉ S := by
  rw [List.all_eq_true]
  constructor
  · intro hall h0
    have hw : F.encode d 0 ∈ ws :=
      List.mem_toFinset.mp (hws ▸ Finset.mem_image_of_mem (F.encode d) h0)
    simpa [dhpsiIsValidElemWord] using hall (F.encode d 0) hw
  · intro h0 w hw
    rcases Finset.mem_image.mp (hws ▸ List.mem_toFinset.mpr hw) with ⟨g, hgS, rfl⟩
    have hg0 : g ≠ 0 := fun h => h0 (h ▸ hgS)
    simp [dhpsiIsValidElemWord_encode, hg0, F.smul_encode, (F.encode_injective d).eq_iff]

/-- On any word list whose `toFinset` is `S.image (F.encode d)`, blinding by a unit exponent `α`
returns `none` if `0 ∈ S` and otherwise returns `some` of a canonical list with `toFinset` equal
to `(blindSet α S).image (F.encode d)`. -/
theorem dhpsiBlindWords_toFinset_encode (d : F.Desc) (α : (ZMod (F.order d))ˣ)
    (S : Finset (F.Carrier d)) (ws : List (List Bool))
    (hws : ws.toFinset = S.image (F.encode d)) :
    (dhpsiBlindWords F d (α : ZMod (F.order d)).val ws).map List.toFinset =
      if (0 : F.Carrier d) ∈ S then none else some ((blindSet α S).image (F.encode d)) := by
  have hall := all_canBlind_iff_zero_notMem F d α S ws hws
  unfold dhpsiBlindWords
  by_cases h0 : (0 : F.Carrier d) ∈ S
  · have hf : (ws.all fun w => dhpsiIsValidElemWord F d w &&
        (F.smul (d, (α : ZMod (F.order d)).val, w) != F.encode d 0)) = false :=
      Bool.eq_false_iff.mpr fun ht => hall.mp ht h0
    simp [hf, h0]
  · simp only [hall.mpr h0, ↓reduceIte, h0, Option.map_some, Option.some.injEq]
    ext w
    simp only [dhpsiCanonWords_toFinset, List.mem_map, Finset.mem_image, List.mem_toFinset,
      blindSet] at hws ⊢
    constructor
    · rintro ⟨w', hw', rfl⟩
      rcases Finset.mem_image.mp (hws ▸ List.mem_toFinset.mpr hw') with ⟨g, hgS, rfl⟩
      exact ⟨α • g, ⟨g, hgS, rfl⟩, by simp [F.smul_encode, Units.smul_def]⟩
    · rintro ⟨_, ⟨g, hgS, rfl⟩, rfl⟩
      refine ⟨F.encode d g, List.mem_toFinset.mp (hws ▸ Finset.mem_image_of_mem _ hgS), ?_⟩
      simp [F.smul_encode, Units.smul_def]

private theorem dhpsiDoubleBlindWords_eq_some_of_zero_notMem (d : F.Desc)
    (β : (ZMod (F.order d))ˣ) (S : Finset (F.Carrier d)) (ws : List (List Bool))
    (hws : ws.toFinset = S.image (F.encode d)) (h0 : (0 : F.Carrier d) ∉ S) :
    ∃ echoed, dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val ws = some echoed ∧
      ∀ e, e ∈ echoed ↔ ∃ p ∈ doubleBlind β S,
        e.inputWord = F.encode d p.input ∧ e.outputWord = F.encode d p.output := by
  have hall := (all_canBlind_iff_zero_notMem F d β S ws hws).mpr h0
  refine ⟨(dhpsiCanonWords ws).map fun u => ⟨u, F.smul (d, (β : ZMod (F.order d)).val, u)⟩,
    ?_, fun e => ?_⟩
  · simp [dhpsiDoubleBlindWords, hall]
  · simp only [List.mem_map, mem_dhpsiCanonWords, doubleBlind, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (hws ▸ List.mem_toFinset.mpr hu) with ⟨g, hgS, rfl⟩
      exact ⟨⟨g, β • g⟩, ⟨g, hgS, rfl⟩, rfl, by simp [F.smul_encode, Units.smul_def]⟩
    · rintro ⟨p, ⟨g, hgS, rfl⟩, hin, hout⟩
      refine ⟨F.encode d g, List.mem_toFinset.mp (hws ▸ Finset.mem_image_of_mem _ hgS), ?_⟩
      exact DHPSIDoubleBlindedWord.ext (by simp [hin])
        (by simp [hout, F.smul_encode, Units.smul_def])

private theorem dhpsiBlindWords_eq_canon_clientRound1 (d : F.Desc)
    (H : List Bool → F.Carrier d) (α : (ZMod (F.order d))ˣ) (A : List (List Bool)) :
    (dhpsiBlindWords F d (α : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => F.encode d (H x))).map List.toFinset =
      if ∃ x ∈ A, H x = 0 then none
      else some ((clientRound1 H α A.toFinset).image (F.encode d)) := by
  have hmem0 : (0 : F.Carrier d) ∈ A.toFinset.image H ↔ ∃ x ∈ A, H x = 0 := by simp
  simpa only [hmem0, clientRound1] using
    dhpsiBlindWords_toFinset_encode F d α (A.toFinset.image H) _ (by ext w; simp)

/-- Against any deterministic oracle `H`, `dhpsiClientRound1Word` produces `none` if some `x ∈ A`
hashes to `0`, and `some` of the encoded canonical image of `DHPSI.clientRound1 H α A.toFinset`
otherwise. -/
theorem runWith_dhpsiClientRound1Word_det {Store : Type} (d : F.Desc)
    (H : List Bool → F.Carrier d) (α : (ZMod (F.order d))ˣ) (A : List (List Bool))
    (limit : ℕ) (hlim : ∀ x ∈ A, (F.encode d (H x)).length ≤ limit) (s : Store) :
    (ProbOracleComp.runWith
      (fun q : Unit × List Bool => StateT.lift (PMF.pure (F.encode d (H q.2))))
      (dhpsiClientRound1Word F limit d (α : ZMod (F.order d)).val A) s).map
      (fun r => (r.1.map List.toFinset, r.2)) =
      PMF.pure (if ∃ x ∈ A, H x = 0 then none
        else some ((clientRound1 H α A.toFinset).image (F.encode d)), s) := by
  simp only [dhpsiClientRound1Word, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [runWith_dhpsiQueryHashes_det F d H A limit hlim s]
  simp only [PMF.pure_bind, PMF.map, List.map_map, Function.comp_def]
  exact congrArg PMF.pure (Prod.ext (dhpsiBlindWords_eq_canon_clientRound1 F d H α A) rfl)

/-- Against any deterministic oracle `H`, `dhpsiServerRound2Word` deterministically computes the
validated double-blinded client words and blinded server hashes (or `none` if either step rejects).
-/
theorem runWith_dhpsiServerRound2Word_det {Store : Type} (d : F.Desc)
    (H : List Bool → F.Carrier d) (β : (ZMod (F.order d))ˣ)
    (msg₁ B : List (List Bool))
    (limit : ℕ) (hlim : ∀ y ∈ B, (F.encode d (H y)).length ≤ limit) (s : Store) :
    ProbOracleComp.runWith
      (fun q : Unit × List Bool => StateT.lift (PMF.pure (F.encode d (H q.2))))
      (dhpsiServerRound2Word F limit d (β : ZMod (F.order d)).val msg₁ B) s =
      PMF.pure
        ((dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val msg₁).bind fun echoed =>
          (dhpsiBlindWords F d (β : ZMod (F.order d)).val
            ((dhpsiCanonWords B).map fun y => F.encode d (H y))).map
            (DHPSIServerResponseWord.mk echoed), s) := by
  simp only [dhpsiServerRound2Word, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [runWith_dhpsiQueryHashes_det F d H B limit hlim s]
  simp [List.map_map, Function.comp_def, PMF.pure_bind]

private theorem dhpsiFinalizeWords_guard_encode_iff (d : F.Desc) (H : List Bool → F.Carrier d)
    (e : (ZMod (F.order d))ˣ) (A : List (List Bool))
    (S₁ : Finset (DoubleBlindedPair (F.Carrier d))) (S₂ : Finset (F.Carrier d))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool))
    (hecho : ∀ pair, pair ∈ echoed ↔ ∃ p ∈ S₁,
      pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output)
    (hpeer : peerBlinded.toFinset = S₂.image (F.encode d)) :
    (peerBlinded.all (fun w =>
        dhpsiIsValidElemWord F d w &&
          (F.smul (d, (e : ZMod (F.order d)).val, w) != F.encode d 0)) &&
      (((dhpsiCanonWords A).map fun x => (x, F.encode d (H x))).all fun p =>
        dhpsiIsValidElemWord F d p.2 &&
          (F.smul (d, (e : ZMod (F.order d)).val, p.2) != F.encode d 0)) &&
      echoed.all (fun pair =>
        dhpsiIsValidElemWord F d pair.inputWord &&
          dhpsiIsValidElemWord F d pair.outputWord)) = true ↔
      (0 : F.Carrier d) ∉ S₂ ∧ (∀ x ∈ A, H x ≠ 0) ∧
        (∀ p ∈ S₁, p.input ≠ 0 ∧ p.output ≠ 0) := by
  have he0 := unit_val_cast_ne_zero F d e
  have hp2 : ((((dhpsiCanonWords A).map fun x => (x, F.encode d (H x))).all fun p =>
      dhpsiIsValidElemWord F d p.2 &&
        (F.smul (d, (e : ZMod (F.order d)).val, p.2) != F.encode d 0)) = true) ↔
      ∀ x ∈ A, H x ≠ 0 := by
    simp only [List.all_eq_true, List.mem_map, mem_dhpsiCanonWords, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, dhpsiIsValidElemWord_encode, F.smul_encode, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, Ne, (F.encode_injective d).eq_iff]
    exact forall₂_congr fun x _ => ⟨fun h => h.1, fun hx => ⟨hx, smul_ne_zero he0 hx⟩⟩
  have hp3 : (echoed.all (fun pair =>
      dhpsiIsValidElemWord F d pair.inputWord &&
        dhpsiIsValidElemWord F d pair.outputWord) = true) ↔
      ∀ p ∈ S₁, p.input ≠ 0 ∧ p.output ≠ 0 := by
    rw [List.all_eq_true]
    refine ⟨fun hall p hp => by
      simpa using hall _ ((hecho ⟨F.encode d p.input, F.encode d p.output⟩).mpr ⟨p, hp, rfl, rfl⟩),
      fun hS pair hpair => ?_⟩
    obtain ⟨p, hp, hin, hout⟩ := (hecho pair).mp hpair
    simp [hin, hout, (hS p hp).1, (hS p hp).2]
  rw [Bool.and_eq_true, Bool.and_eq_true, all_canBlind_iff_zero_notMem F d e S₂ peerBlinded hpeer,
    hp2, hp3, and_assoc]

/-- Word-level finalization agrees with `DHPSI.finalizeIntersection` when all local hashes and
encoded peer group elements are non-identity, and returns `none` if any is `0`. -/
theorem dhpsiFinalizeWords_map_toFinset_encode (d : F.Desc) (H : List Bool → F.Carrier d)
    (e : (ZMod (F.order d))ˣ) (A : List (List Bool))
    (S₁ : Finset (DoubleBlindedPair (F.Carrier d))) (S₂ : Finset (F.Carrier d))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool))
    (hecho : ∀ pair, pair ∈ echoed ↔ ∃ p ∈ S₁,
      pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output)
    (hpeer : peerBlinded.toFinset = S₂.image (F.encode d)) :
    (dhpsiFinalizeWords F d (e : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => (x, F.encode d (H x))) echoed peerBlinded).map
      List.toFinset =
      if (0 : F.Carrier d) ∈ S₂ ∨ (∃ x ∈ A, H x = 0) ∨
          (∃ p ∈ S₁, p.input = 0 ∨ p.output = 0) then
        none
      else
        some (finalizeIntersection H e A.toFinset S₂ S₁) := by
  have hg := dhpsiFinalizeWords_guard_encode_iff F d H e A S₁ S₂ echoed peerBlinded hecho hpeer
  have hbad_iff : ((0 : F.Carrier d) ∈ S₂ ∨ (∃ x ∈ A, H x = 0) ∨
      (∃ p ∈ S₁, p.input = 0 ∨ p.output = 0)) ↔
      ¬ ((0 : F.Carrier d) ∉ S₂ ∧ (∀ x ∈ A, H x ≠ 0) ∧
        (∀ p ∈ S₁, p.input ≠ 0 ∧ p.output ≠ 0)) := by
    simp only [not_and_or, not_forall, not_not, exists_prop]
  rw [dhpsiFinalizeWords]
  by_cases hgood : (0 : F.Carrier d) ∉ S₂ ∧ (∀ x ∈ A, H x ≠ 0) ∧
      (∀ p ∈ S₁, p.input ≠ 0 ∧ p.output ≠ 0)
  · have hbl := dhpsiBlindWords_toFinset_encode F d e S₂ peerBlinded hpeer
    simp only [hgood.1, ↓reduceIte, dhpsiBlindWords,
      (all_canBlind_iff_zero_notMem F d e S₂ peerBlinded hpeer).mpr hgood.1,
      Option.map_some, Option.some.injEq] at hbl
    simp only [hg.mpr hgood, ↓reduceIte, mt hbad_iff.mp (not_not.mpr hgood), Option.map_some,
      Option.some.injEq]
    ext x
    simp only [dhpsiCanonWords_toFinset, List.mem_toFinset, List.mem_map, List.mem_filter,
      mem_dhpsiCanonWords, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff,
      finalizeIntersection, Finset.mem_filter]
    refine ⟨?_, fun ⟨hxA, p, hpS₁, hpin, hpout⟩ =>
      ⟨(x, F.encode d (H x)), ⟨⟨x, hxA, rfl⟩, ⟨F.encode d p.input, F.encode d p.output⟩,
        (hecho _).mpr ⟨p, hpS₁, rfl, rfl⟩,
        by rw [F.smul_encode, ZMod.natCast_zmod_val, ← Units.smul_def, ← hpin],
        List.mem_map.mp (mem_dhpsiCanonWords.mp
          (List.mem_toFinset.mp (hbl ▸ Finset.mem_image_of_mem _ hpout)))⟩, rfl⟩⟩
    rintro ⟨⟨x', h'⟩, ⟨⟨x'', hxA, heqx'⟩, pair, hpair, hin, hout⟩, rfl⟩
    rcases Prod.mk.inj heqx' with ⟨rfl, rfl⟩
    obtain ⟨p, hpS₁, hpin, hpout⟩ := (hecho pair).mp hpair
    rw [hpin, F.smul_encode, ZMod.natCast_zmod_val, ← Units.smul_def] at hin
    rcases Finset.mem_image.mp
      (hbl ▸ List.mem_toFinset.mpr (mem_dhpsiCanonWords.mpr (List.mem_map.mpr hout))) with
      ⟨g, hg, hgw⟩
    exact ⟨hxA, p, hpS₁, F.encode_injective d hin, F.encode_injective d (hpout ▸ hgw) ▸ hg⟩
  · simp only [Bool.eq_false_iff.mpr (mt hg.mp hgood), Bool.false_eq_true, ↓reduceIte,
      Option.map_none, hbad_iff.mpr hgood]

private theorem dhpsiFinalizeWords_pairwise_of_eq_some {d : F.Desc} {e : ℕ}
    {hSelf : List (List Bool × List Bool)} {echoed : List DHPSIDoubleBlindedWord}
    {peerBlinded out : List (List Bool)}
    (h : dhpsiFinalizeWords F d e hSelf echoed peerBlinded = some out) :
    out.Pairwise (· < ·) := by
  unfold dhpsiFinalizeWords at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  exact h ▸ pairwise_dhpsiCanonWords _

private theorem zero_notMem_blindSet_image (d : F.Desc) (H : List Bool → F.Carrier d)
    (α : (ZMod (F.order d))ˣ) (X : List (List Bool)) (hX : ∀ x ∈ X, H x ≠ 0) :
    (0 : F.Carrier d) ∉ X.toFinset.image H ∧
      (0 : F.Carrier d) ∉ blindSet α (X.toFinset.image H) ∧
      ∀ β : (ZMod (F.order d))ˣ,
        ∀ p ∈ doubleBlind β (blindSet α (X.toFinset.image H)), p.input ≠ 0 ∧ p.output ≠ 0 := by
  have h1 : (0 : F.Carrier d) ∉ X.toFinset.image H := by
    simp only [Finset.mem_image, List.mem_toFinset, not_exists, not_and]
    exact fun x hx => hX x hx
  have h2 : (0 : F.Carrier d) ∉ blindSet α (X.toFinset.image H) := fun h0 => by
    rcases Finset.mem_image.mp h0 with ⟨g, hg, hαg⟩
    exact h1 ((by simpa using congrArg (α⁻¹ • ·) hαg : g = 0) ▸ hg)
  refine ⟨h1, h2, fun β p hp => ?_⟩
  rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
  have hu0 : u ≠ 0 := fun h => h2 (h ▸ hu)
  exact ⟨hu0, fun hβu => hu0 (by simpa using congrArg (β⁻¹ • ·) hβu)⟩

private theorem dhpsiBlindWords_hash_eq_none (d : F.Desc) (H : List Bool → F.Carrier d)
    (e : ℕ) {X : List (List Bool)} {x : List Bool} (hx : x ∈ X) (h0 : H x = 0) :
    dhpsiBlindWords F d e ((dhpsiCanonWords X).map fun z => F.encode d (H z)) = none :=
  (dhpsiBlindWords_eq_none_iff F d _ _).mpr
    ⟨F.encode d 0, List.mem_map.mpr ⟨x, mem_dhpsiCanonWords.mpr hx, by simp [h0]⟩,
      by simp [dhpsiBlindWord, dhpsiIsValidElemWord]⟩

private theorem dhpsiBlindWords_hash_eq_some (d : F.Desc) (H : List Bool → F.Carrier d)
    (α : (ZMod (F.order d))ˣ) {X : List (List Bool)} (hX0 : ∀ x ∈ X, H x ≠ 0) :
    ∃ ws, dhpsiBlindWords F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords X).map fun x => F.encode d (H x)) = some ws ∧
      ws.toFinset = (clientRound1 H α X.toFinset).image (F.encode d) := by
  have h0 : (0 : F.Carrier d) ∉ X.toFinset.image H := by
    simp only [Finset.mem_image, List.mem_toFinset, not_exists, not_and]
    exact hX0
  have hr := dhpsiBlindWords_toFinset_encode F d α (X.toFinset.image H)
    ((dhpsiCanonWords X).map fun x => F.encode d (H x)) (by ext w; simp)
  simp only [h0, ↓reduceIte] at hr
  exact Option.map_eq_some_iff.mp hr

private theorem dhpsiThreeStep_eq_none_of_bad {γ : Type} (d : F.Desc)
    (H : List Bool → F.Carrier d) (e₁ e₂ : ℕ) {A B : List (List Bool)}
    (hbad : (∃ x ∈ A, H x = 0) ∨ (∃ y ∈ B, H y = 0))
    (k : List (List Bool) → List DHPSIDoubleBlindedWord → List (List Bool) → Option γ) :
    (do
      let msg₁ ← dhpsiBlindWords F d e₁ ((dhpsiCanonWords A).map fun x => F.encode d (H x))
      let echoed ← dhpsiDoubleBlindWords F d e₂ msg₁
      let srvB ← dhpsiBlindWords F d e₂ ((dhpsiCanonWords B).map fun y => F.encode d (H y))
      k msg₁ echoed srvB) = none := by
  simp only [Option.bind_eq_bind]
  rcases hbad with ⟨x, hxA, hx0⟩ | ⟨y, hyB, hy0⟩
  · simp [dhpsiBlindWords_hash_eq_none F d H _ hxA hx0]
  · have hnone := dhpsiBlindWords_hash_eq_none F d H e₂ hyB hy0
    rcases dhpsiBlindWords F d e₁ ((dhpsiCanonWords A).map fun x => F.encode d (H x)) with _ | msg₁
    · rfl
    · simp only [Option.bind_some]
      rcases dhpsiDoubleBlindWords F d e₂ msg₁ with _ | echoed
      · rfl
      · simp [hnone]

private theorem dhpsiFinalizeWords_eq_canonInter_of_finset (d : F.Desc)
    (H : List Bool → F.Carrier d) (e : (ZMod (F.order d))ˣ) (Self A B : List (List Bool))
    (S₁ : Finset (DoubleBlindedPair (F.Carrier d))) (S₂ : Finset (F.Carrier d))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool))
    (hecho : ∀ pair, pair ∈ echoed ↔ ∃ p ∈ S₁,
      pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output)
    (hpeer : peerBlinded.toFinset = S₂.image (F.encode d))
    (h0S₂ : (0 : F.Carrier d) ∉ S₂) (h0Self : ∀ z ∈ Self, H z ≠ 0)
    (h0S₁ : ∀ p ∈ S₁, p.input ≠ 0 ∧ p.output ≠ 0)
    (hinter : finalizeIntersection H e Self.toFinset S₂ S₁ = A.toFinset ∩ B.toFinset) :
    dhpsiFinalizeWords F d (e : ZMod (F.order d)).val
      ((dhpsiCanonWords Self).map fun z => (z, F.encode d (H z))) echoed peerBlinded =
      some (dhpsiCanonInter A B) := by
  have hfin := dhpsiFinalizeWords_map_toFinset_encode F d H e Self S₁ S₂ echoed peerBlinded
    hecho hpeer
  have hng : ¬ ((0 : F.Carrier d) ∈ S₂ ∨ (∃ z ∈ Self, H z = 0) ∨
      (∃ p ∈ S₁, p.input = 0 ∨ p.output = 0)) := by
    rintro (h1 | ⟨z, hz, h0⟩ | ⟨p, hp, h0⟩)
    · exact h0S₂ h1
    · exact h0Self z hz h0
    · exact h0.elim (h0S₁ p hp).1 (h0S₁ p hp).2
  simp only [hng, ↓reduceIte] at hfin
  rcases Option.map_eq_some_iff.mp hfin with ⟨out, hout, hout_fin⟩
  rw [hout, Option.some.injEq]
  refine eq_of_pairwise_lt_mem_iff (dhpsiFinalizeWords_pairwise_of_eq_some F hout)
    (pairwise_dhpsiCanonInter A B) fun z => ?_
  rw [← List.mem_toFinset, hout_fin, hinter]
  simp [mem_dhpsiCanonInter]

private theorem dhpsiRoundWords_of_nonzero (d : F.Desc) (H : List Bool → F.Carrier d)
    (α β : (ZMod (F.order d))ˣ) {X : List (List Bool)} (hX0 : ∀ x ∈ X, H x ≠ 0) :
    (0 : F.Carrier d) ∉ clientRound1 H α X.toFinset ∧
      (∀ p ∈ doubleBlind β (clientRound1 H α X.toFinset), p.input ≠ 0 ∧ p.output ≠ 0) ∧
      ∃ ws echoed,
        dhpsiBlindWords F d (α : ZMod (F.order d)).val
          ((dhpsiCanonWords X).map fun x => F.encode d (H x)) = some ws ∧
        ws.toFinset = (clientRound1 H α X.toFinset).image (F.encode d) ∧
        dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val ws = some echoed ∧
        ∀ e, e ∈ echoed ↔ ∃ p ∈ doubleBlind β (clientRound1 H α X.toFinset),
          e.inputWord = F.encode d p.input ∧ e.outputWord = F.encode d p.output := by
  obtain ⟨_, h0R, h0E⟩ := zero_notMem_blindSet_image F d H α X hX0
  obtain ⟨ws, hws, hws_fin⟩ := dhpsiBlindWords_hash_eq_some F d H α hX0
  obtain ⟨echoed, hecho, hecho_mem⟩ :=
    dhpsiDoubleBlindWords_eq_some_of_zero_notMem F d β _ ws hws_fin h0R
  exact ⟨h0R, h0E β, ws, echoed, hws, hws_fin, hecho, hecho_mem⟩

/-- Exact 2-message client correctness at the word level: when `H` has no cross-set collisions
between `A` and `B`, the 2-message word pipeline returns `none` if some item of `A` or `B` hashes
to `0`, and `some (dhpsiCanonInter A B)` otherwise. -/
theorem dhpsiClientFinalizeWord_eq_inter (d : F.Desc) (H : List Bool → F.Carrier d)
    (α β : (ZMod (F.order d))ˣ) (A B : List (List Bool))
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    (do
      let msg₁ ← dhpsiBlindWords F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x => F.encode d (H x))
      let echoed ← dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val msg₁
      let serverBlinded ← dhpsiBlindWords F d (β : ZMod (F.order d)).val
        ((dhpsiCanonWords B).map fun y => F.encode d (H y))
      dhpsiClientFinalizeWord F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x => (x, F.encode d (H x)))
        ⟨echoed, serverBlinded⟩) =
      if (∃ x ∈ A, H x = 0) ∨ (∃ y ∈ B, H y = 0) then none
      else some (dhpsiCanonInter A B) := by
  by_cases hbad : (∃ x ∈ A, H x = 0) ∨ (∃ y ∈ B, H y = 0)
  · simpa only [hbad, ↓reduceIte] using dhpsiThreeStep_eq_none_of_bad F d H _ _ hbad _
  · simp only [hbad, ↓reduceIte, Option.bind_eq_bind]
    have hA0 : ∀ x ∈ A, H x ≠ 0 := fun x hx h0 => hbad (Or.inl ⟨x, hx, h0⟩)
    have hB0 : ∀ y ∈ B, H y ≠ 0 := fun y hy h0 => hbad (Or.inr ⟨y, hy, h0⟩)
    obtain ⟨_, h0E1, msg₁, echoed, hmsg₁, _, hecho_eq, hecho_mem⟩ :=
      dhpsiRoundWords_of_nonzero F d H α β hA0
    obtain ⟨h0R2, _, srvB, _, hsrvB, hsrvB_fin, _, _⟩ :=
      dhpsiRoundWords_of_nonzero F d H β α hB0
    simp only [hmsg₁, hecho_eq, hsrvB, Option.bind_some, dhpsiClientFinalizeWord]
    exact dhpsiFinalizeWords_eq_canonInter_of_finset F d H α A A B _ _ echoed srvB
      hecho_mem hsrvB_fin h0R2 hA0 h0E1
      (clientOutput_eq_inter H α β fun a ha b hb =>
        hH a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))

/-- Exact 3-message server correctness at the word level: when `H` has no cross-set collisions
between `A` and `B`, the 3-message word pipeline returns `none` if some item of `A` or `B` hashes
to `0`, and `some (dhpsiCanonInter A B)` otherwise. -/
theorem dhpsiServerFinalizeWord_eq_inter (d : F.Desc) (H : List Bool → F.Carrier d)
    (α β : (ZMod (F.order d))ˣ) (A B : List (List Bool))
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    (do
      let msg₁ ← dhpsiBlindWords F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x => F.encode d (H x))
      let echoed ← dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val msg₁
      let serverBlinded ← dhpsiBlindWords F d (β : ZMod (F.order d)).val
        ((dhpsiCanonWords B).map fun y => F.encode d (H y))
      let echoed₂ ← dhpsiClientRound3Word F d (α : ZMod (F.order d)).val ⟨echoed, serverBlinded⟩
      dhpsiServerFinalizeWord F d (β : ZMod (F.order d)).val
        ((dhpsiCanonWords B).map fun y => (y, F.encode d (H y))) echoed₂ msg₁) =
      if (∃ x ∈ A, H x = 0) ∨ (∃ y ∈ B, H y = 0) then none
      else some (dhpsiCanonInter A B) := by
  by_cases hbad : (∃ x ∈ A, H x = 0) ∨ (∃ y ∈ B, H y = 0)
  · simpa only [hbad, ↓reduceIte] using dhpsiThreeStep_eq_none_of_bad F d H _ _ hbad _
  · simp only [hbad, ↓reduceIte, Option.bind_eq_bind]
    have hA0 : ∀ x ∈ A, H x ≠ 0 := fun x hx h0 => hbad (Or.inl ⟨x, hx, h0⟩)
    have hB0 : ∀ y ∈ B, H y ≠ 0 := fun y hy h0 => hbad (Or.inr ⟨y, hy, h0⟩)
    obtain ⟨h0R1, _, msg₁, echoed, hmsg₁, hmsg₁_fin, hecho_eq, _⟩ :=
      dhpsiRoundWords_of_nonzero F d H α β hA0
    obtain ⟨_, h0E2, srvB, echoed₂, hsrvB, _, hecho₂_eq, hecho₂_mem⟩ :=
      dhpsiRoundWords_of_nonzero F d H β α hB0
    simp only [hmsg₁, hecho_eq, hsrvB, dhpsiClientRound3Word, hecho₂_eq, Option.bind_some,
      dhpsiServerFinalizeWord]
    exact dhpsiFinalizeWords_eq_canonInter_of_finset F d H β B A B _ _ echoed₂ msg₁
      hecho₂_mem hmsg₁_fin h0R1 hB0 h0E2
      (serverOutput_eq_inter H α β fun a ha b hb =>
        hH a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))

end WordAlgorithmsCont

end Cslib.Crypto.Protocols.DHPSI
