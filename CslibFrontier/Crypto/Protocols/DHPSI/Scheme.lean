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
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServerResponseWord`: word-level message structures using
  `enc_structure`.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiQueryHashes`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientRound1Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServerRound2Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientFinalizeWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClientRound3Word`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServerFinalizeWord`: executable 2-message and 3-message
  word-level `DH-PSI` algorithms.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_toFinset`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_eq_of_toFinset_eq`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_eq_self_of_pairwise`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_idem`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiCanonWords`: canonical word-set
  invariants and polynomial-time computability.
* `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiClientRound1Word`,
  `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiServerRound2Word`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiClientFinalizeWord`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiClientRound3Word`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiServerFinalizeWord`: polynomial-time
  and uniform strict oracle-PPT certificates.
* `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiClientRound1Word_det`,
  `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiServerRound2Word_det`,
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

/-! ### Word-level algorithms and uniform strict PPT certificates -/

section WordAlgorithms

variable (F : DecodablePrimeOrderGroupFamily)

/-- Word-level blinding of one encoded element `w` by exponent `e`: applies `F.smul (d, e, w)` on
canonical elements and maps invalid words to `F.encode d 0`. -/
@[expose] def dhpsiBlindWord (d : F.Desc) (e : ℕ) (w : List Bool) : List Bool :=
  if F.isElem (d, w) then F.smul (d, e, w) else F.encode d 0

@[fun_prop] theorem computableInPolyTime_dhpsiBlindWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiBlindWord F (d c) (e c) (w c)) encIn encBits := by
  unfold dhpsiBlindWord
  exact (DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw).ite
    (F.computableInPolyTime_smul_comp hd he hw)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)

/-- Word-level set blinding: blind every word in `ws` and canonically sort/deduplicate. -/
@[expose] def dhpsiBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) : List (List Bool) :=
  dhpsiCanonWords (ws.map (dhpsiBlindWord F d e))

@[fun_prop] theorem computableInPolyTime_dhpsiBlindWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiBlindWords F (d c) (e c) (ws c))
      encIn (encList encBits) := by
  polytime [dhpsiBlindWords]

/-- Word-level double-blinding of a set `ws` under exponent `e`, returning pairs sorted by their
canonical input word. -/
@[expose] def dhpsiDoubleBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    List DHPSIDoubleBlindedWord :=
  (dhpsiCanonWords ws).map fun u => ⟨u, dhpsiBlindWord F d e u⟩

@[fun_prop] theorem computableInPolyTime_dhpsiDoubleBlindWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiDoubleBlindWords F (d c) (e c) (ws c))
      encIn (encList encDHPSIDoubleBlindedWord) := by
  polytime [dhpsiDoubleBlindWords]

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

/-- Word-level client Round 1: query `H` on `dhpsiCanonWords A`, blind by `α`, and sort
canonically. -/
@[expose] def dhpsiClientRound1Word (limit : ℕ) (d : F.Desc) (α : ℕ)
    (A : List (List Bool)) : FunctionOracleComp Unit (List (List Bool)) := do
  let hA ← dhpsiQueryHashes limit A
  return dhpsiBlindWords F d α (hA.map Prod.snd)

/-- Word-level server Round 2: double-blind `msg₁` by `β` and blind hashed `B` items by `β`. -/
@[expose] def dhpsiServerRound2Word (limit : ℕ) (d : F.Desc) (β : ℕ)
    (msg₁ B : List (List Bool)) : FunctionOracleComp Unit DHPSIServerResponseWord := do
  let hB ← dhpsiQueryHashes limit B
  return ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (hB.map Prod.snd)⟩

/-- Shared word-level finalization matching `DHPSI.finalizeIntersection`: keep `p.1` from
`hSelf` whose blinded hash `e • p.2` appears in `echoed` paired with an output in
`dhpsiBlindWords F d e peerBlinded`, canonically sorted. -/
@[expose] def dhpsiFinalizeWords (d : F.Desc) (e : ℕ) (hSelf : List (List Bool × List Bool))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool)) : List (List Bool) :=
  let blindedPeer := dhpsiBlindWords F d e peerBlinded
  dhpsiCanonWords ((hSelf.filter fun p =>
    let u := dhpsiBlindWord F d e p.2
    echoed.any fun pair => pair.inputWord == u && decide (pair.outputWord ∈ blindedPeer)).map
    Prod.fst)

/-- Word-level 2-message client intersection finalization. -/
@[expose] def dhpsiClientFinalizeWord (d : F.Desc) (α : ℕ)
    (hA : List (List Bool × List Bool)) (resp : DHPSIServerResponseWord) : List (List Bool) :=
  dhpsiFinalizeWords F d α hA resp.echoed resp.serverBlinded

/-- Word-level client Round 3 response for 3-message `DH-PSI`: double-blind
`resp.serverBlinded` under `α`. -/
@[expose] def dhpsiClientRound3Word (d : F.Desc) (α : ℕ)
    (resp : DHPSIServerResponseWord) : List DHPSIDoubleBlindedWord :=
  dhpsiDoubleBlindWords F d α resp.serverBlinded

/-- Word-level 3-message server intersection finalization. -/
@[expose] def dhpsiServerFinalizeWord (d : F.Desc) (β : ℕ)
    (hB : List (List Bool × List Bool)) (echoed₂ : List DHPSIDoubleBlindedWord)
    (msg₁ : List (List Bool)) : List (List Bool) :=
  dhpsiFinalizeWords F d β hB echoed₂ msg₁

theorem isOraclePPTOn_dhpsiClientRound1Word {γ : Type} {encIn : γ ↪ List Bool}
    {limit α : γ → ℕ} {d : γ → F.Desc} {A : γ → List (List Bool)}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hα : ComputableInPolyTime α encIn encNat)
    (hA : ComputableInPolyTime A encIn (encList encBits)) :
    IsOraclePPTOn encIn (encList encBits)
      (fun c => dhpsiClientRound1Word F (limit c) (d c) (α c) (A c)) := by
  refine ((isOraclePPTOn_dhpsiQueryHashes hlim hA).map_with
      (f := fun c h => dhpsiBlindWords F (d c) (α c) (h.map Prod.snd)) (by polytime)).congr
    fun _ _ _ _ => by simp [dhpsiClientRound1Word, bind_pure_comp]

theorem isOraclePPTOn_dhpsiServerRound2Word {γ : Type} {encIn : γ ↪ List Bool}
    {limit β : γ → ℕ} {d : γ → F.Desc} {msg₁ B : γ → List (List Bool)}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hβ : ComputableInPolyTime β encIn encNat)
    (hmsg : ComputableInPolyTime msg₁ encIn (encList encBits))
    (hB : ComputableInPolyTime B encIn (encList encBits)) :
    IsOraclePPTOn encIn encDHPSIServerResponseWord
      (fun c => dhpsiServerRound2Word F (limit c) (d c) (β c) (msg₁ c) (B c)) := by
  refine ((isOraclePPTOn_dhpsiQueryHashes hlim hB).map_with (f := fun c h =>
      (⟨dhpsiDoubleBlindWords F (d c) (β c) (msg₁ c),
        dhpsiBlindWords F (d c) (β c) (h.map Prod.snd)⟩ : DHPSIServerResponseWord))
      (by polytime)).congr fun _ _ _ _ => by simp [dhpsiServerRound2Word, bind_pure_comp]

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
      encIn (encList encBits) := by
  polytime [dhpsiFinalizeWords]

@[fun_prop] theorem computableInPolyTime_dhpsiClientFinalizeWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {α : γ → ℕ} {hA : γ → List (List Bool × List Bool)}
    {resp : γ → DHPSIServerResponseWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hα : ComputableInPolyTime α encIn encNat)
    (hh : ComputableInPolyTime hA encIn encDHPSIHashPairs)
    (hresp : ComputableInPolyTime resp encIn encDHPSIServerResponseWord) :
    ComputableInPolyTime (fun c => dhpsiClientFinalizeWord F (d c) (α c) (hA c) (resp c))
      encIn (encList encBits) := by
  unfold dhpsiClientFinalizeWord
  fun_prop

@[fun_prop] theorem computableInPolyTime_dhpsiClientRound3Word {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {α : γ → ℕ} {resp : γ → DHPSIServerResponseWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hα : ComputableInPolyTime α encIn encNat)
    (hresp : ComputableInPolyTime resp encIn encDHPSIServerResponseWord) :
    ComputableInPolyTime (fun c => dhpsiClientRound3Word F (d c) (α c) (resp c))
      encIn (encList encDHPSIDoubleBlindedWord) := by
  unfold dhpsiClientRound3Word
  fun_prop

@[fun_prop] theorem computableInPolyTime_dhpsiServerFinalizeWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {β : γ → ℕ} {hB : γ → List (List Bool × List Bool)}
    {echoed₂ : γ → List DHPSIDoubleBlindedWord} {msg₁ : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hβ : ComputableInPolyTime β encIn encNat)
    (hh : ComputableInPolyTime hB encIn encDHPSIHashPairs)
    (hecho : ComputableInPolyTime echoed₂ encIn (encList encDHPSIDoubleBlindedWord))
    (hmsg : ComputableInPolyTime msg₁ encIn (encList encBits)) :
    ComputableInPolyTime
      (fun c => dhpsiServerFinalizeWord F (d c) (β c) (hB c) (echoed₂ c) (msg₁ c))
      encIn (encList encBits) := by
  unfold dhpsiServerFinalizeWord
  fun_prop

/-! ### Algebraic and random-oracle bridges to `DHPSI.lean` -/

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

theorem dhpsiBlindWord_encode (d : F.Desc) (e : ℕ) (x : F.Carrier d) :
    dhpsiBlindWord F d e (F.encode d x) = F.encode d ((e : ZMod (F.order d)) • x) := by
  simp [dhpsiBlindWord, F.smul_encode]

theorem dhpsiBlindWords_toFinset_encode (d : F.Desc) (α : (ZMod (F.order d))ˣ)
    (S : Finset (F.Carrier d)) (ws : List (List Bool))
    (hws : ws.toFinset = S.image (F.encode d)) :
    (dhpsiBlindWords F d (α : ZMod (F.order d)).val ws).toFinset =
      (blindSet α S).image (F.encode d) := by
  ext w
  simp only [dhpsiBlindWords, dhpsiCanonWords_toFinset, List.mem_map, Finset.mem_image,
    List.mem_toFinset, blindSet] at hws ⊢
  constructor
  · rintro ⟨w', hw', rfl⟩
    have hmem : w' ∈ (S.image (F.encode d) : Finset (List Bool)) := by
      rw [← hws]; exact List.mem_toFinset.mpr hw'
    rcases Finset.mem_image.mp hmem with ⟨g, hgS, rfl⟩
    refine ⟨(α : ZMod (F.order d)) • g, ⟨g, hgS, rfl⟩, ?_⟩
    simp [dhpsiBlindWord_encode]
  · rintro ⟨_, ⟨g, hgS, rfl⟩, rfl⟩
    have hmem : F.encode d g ∈ ws.toFinset := hws ▸ Finset.mem_image_of_mem _ hgS
    refine ⟨F.encode d g, List.mem_toFinset.mp hmem, ?_⟩
    simp [dhpsiBlindWord_encode, ← Units.smul_def]

private theorem dhpsiDoubleBlindWords_mem_iff (d : F.Desc) (β : (ZMod (F.order d))ˣ)
    (S : Finset (F.Carrier d)) (ws : List (List Bool))
    (hws : ws.toFinset = S.image (F.encode d)) (e : DHPSIDoubleBlindedWord) :
    e ∈ dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val ws ↔
      ∃ p ∈ doubleBlind β S, e.inputWord = F.encode d p.input ∧
        e.outputWord = F.encode d p.output := by
  simp only [dhpsiDoubleBlindWords, List.mem_map, mem_dhpsiCanonWords, doubleBlind,
    Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmem : u ∈ (S.image (F.encode d) : Finset (List Bool)) := hws ▸ List.mem_toFinset.mpr hu
    rcases Finset.mem_image.mp hmem with ⟨g, hgS, rfl⟩
    refine ⟨⟨g, (β : ZMod (F.order d)) • g⟩, ⟨g, hgS, rfl⟩, rfl, ?_⟩
    simp [dhpsiBlindWord_encode]
  · rintro ⟨p, ⟨g, hgS, rfl⟩, hin, hout⟩
    have hmem : F.encode d g ∈ ws := List.mem_toFinset.mp (hws ▸ Finset.mem_image_of_mem _ hgS)
    refine ⟨F.encode d g, hmem, ?_⟩
    exact DHPSIDoubleBlindedWord.ext
      (by simp [hin]) (by simp [hout, dhpsiBlindWord_encode, ← Units.smul_def])

private theorem dhpsiBlindWords_eq_canon_clientRound1 (d : F.Desc)
    (H : List Bool → F.Carrier d) (α : (ZMod (F.order d))ˣ) (A : List (List Bool)) :
    (dhpsiBlindWords F d (α : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => F.encode d (H x))).toFinset =
      (clientRound1 H α A.toFinset).image (F.encode d) := by
  refine dhpsiBlindWords_toFinset_encode F d α (A.toFinset.image H) _ ?_
  ext w; simp

/-- Against any deterministic oracle `H`, `dhpsiClientRound1Word` produces the encoded canonical
image of `DHPSI.clientRound1 H α A.toFinset`. -/
theorem runWith_dhpsiClientRound1Word_det {Store : Type} (d : F.Desc)
    (H : List Bool → F.Carrier d) (α : (ZMod (F.order d))ˣ) (A : List (List Bool))
    (limit : ℕ) (hlim : ∀ x ∈ A, (F.encode d (H x)).length ≤ limit) (s : Store) :
    (ProbOracleComp.runWith
      (fun q : Unit × List Bool => StateT.lift (PMF.pure (F.encode d (H q.2))))
      (dhpsiClientRound1Word F limit d (α : ZMod (F.order d)).val A) s).map
      (fun r => (r.1.toFinset, r.2)) =
      PMF.pure ((clientRound1 H α A.toFinset).image (F.encode d), s) := by
  simp only [dhpsiClientRound1Word, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [runWith_dhpsiQueryHashes_det F d H A limit hlim s]
  simp only [PMF.pure_bind, PMF.map, List.map_map, Function.comp_def]
  exact congrArg PMF.pure (Prod.ext (dhpsiBlindWords_eq_canon_clientRound1 F d H α A) rfl)

/-- Against any deterministic oracle `H`, `dhpsiServerRound2Word` deterministically computes the
double-blinded client words and blinded server hashes. -/
theorem runWith_dhpsiServerRound2Word_det {Store : Type} (d : F.Desc)
    (H : List Bool → F.Carrier d) (β : (ZMod (F.order d))ˣ)
    (msg₁ B : List (List Bool))
    (limit : ℕ) (hlim : ∀ y ∈ B, (F.encode d (H y)).length ≤ limit) (s : Store) :
    ProbOracleComp.runWith
      (fun q : Unit × List Bool => StateT.lift (PMF.pure (F.encode d (H q.2))))
      (dhpsiServerRound2Word F limit d (β : ZMod (F.order d)).val msg₁ B) s =
      PMF.pure
        (⟨dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val msg₁,
          dhpsiBlindWords F d (β : ZMod (F.order d)).val
            ((dhpsiCanonWords B).map fun y => F.encode d (H y))⟩, s) := by
  simp only [dhpsiServerRound2Word, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [runWith_dhpsiQueryHashes_det F d H B limit hlim s]
  simp [List.map_map, Function.comp_def, PMF.pure_bind]

/-- Word-level finalization agrees with `DHPSI.finalizeIntersection` on membership when inputs
faithfully encode typed peer messages. -/
theorem mem_dhpsiFinalizeWords_iff (d : F.Desc) (H : List Bool → F.Carrier d)
    (e : (ZMod (F.order d))ˣ) (A : List (List Bool))
    (S₁ : Finset (DoubleBlindedPair (F.Carrier d))) (S₂ : Finset (F.Carrier d))
    (echoed : List DHPSIDoubleBlindedWord) (peerBlinded : List (List Bool))
    (hecho : ∀ pair, pair ∈ echoed ↔ ∃ p ∈ S₁,
      pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output)
    (hpeer : peerBlinded.toFinset = S₂.image (F.encode d)) (x : List Bool) :
    x ∈ dhpsiFinalizeWords F d (e : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => (x, F.encode d (H x))) echoed peerBlinded ↔
      x ∈ finalizeIntersection H e A.toFinset S₂ S₁ := by
  have hbl := dhpsiBlindWords_toFinset_encode F d e S₂ peerBlinded hpeer
  simp only [dhpsiFinalizeWords, mem_dhpsiCanonWords, List.mem_map, List.mem_filter,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, finalizeIntersection,
    Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨⟨x', h'⟩, ⟨⟨x'', hxA, heqx'⟩, pair, hpair, hin, hout⟩, rfl⟩
    have hx'' : x'' = x' := (Prod.mk.inj heqx').1
    have hhw : h' = F.encode d (H x'') := (Prod.mk.inj heqx').2.symm
    subst hx'' hhw
    refine ⟨hxA, ?_⟩
    obtain ⟨p, hpS₁, hpin, hpout⟩ := (hecho pair).mp hpair
    refine ⟨p, hpS₁, ?_, ?_⟩
    · rw [hpin, dhpsiBlindWord_encode, ZMod.natCast_zmod_val, ← Units.smul_def] at hin
      exact F.encode_injective d hin
    · have hm : pair.outputWord ∈ ((blindSet e S₂).image (F.encode d)) :=
        hbl ▸ List.mem_toFinset.mpr hout
      rcases Finset.mem_image.mp hm with ⟨g, hg, hgw⟩
      rw [hpout] at hgw
      exact F.encode_injective d hgw ▸ hg
  · rintro ⟨hxA, p, hpS₁, hpin, hpout⟩
    refine ⟨(x, F.encode d (H x)), ⟨⟨x, hxA, rfl⟩, ?_⟩, rfl⟩
    refine ⟨⟨F.encode d p.input, F.encode d p.output⟩,
      (hecho _).mpr ⟨p, hpS₁, rfl, rfl⟩, ?_, ?_⟩
    · rw [dhpsiBlindWord_encode, ZMod.natCast_zmod_val, ← Units.smul_def, ← hpin]
    · have hm : F.encode d p.output ∈ (dhpsiBlindWords F d (e : ZMod (F.order d)).val
          peerBlinded).toFinset := hbl ▸ Finset.mem_image_of_mem _ hpout
      exact List.mem_toFinset.mp hm

/-- Exact 2-message client correctness at the word level: when `H` has no cross-set collisions
between `A` and `B`, `dhpsiClientFinalizeWord` returns `dhpsiCanonInter A B`. -/
theorem dhpsiClientFinalizeWord_eq_inter (d : F.Desc) (H : List Bool → F.Carrier d)
    (α β : (ZMod (F.order d))ˣ) (A B : List (List Bool))
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    dhpsiClientFinalizeWord F d (α : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => (x, F.encode d (H x)))
      ⟨dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
          ((dhpsiCanonWords A).map fun x => dhpsiBlindWord F d (α : ZMod (F.order d)).val
            (F.encode d (H x))),
        dhpsiBlindWords F d (β : ZMod (F.order d)).val
          ((dhpsiCanonWords B).map fun y => F.encode d (H y))⟩ =
      dhpsiCanonInter A B := by
  refine eq_of_pairwise_lt_mem_iff (pairwise_dhpsiCanonWords _) (pairwise_dhpsiCanonInter A B)
    fun x => ?_
  have hr1 := dhpsiBlindWords_eq_canon_clientRound1 F d H α A
  have hr2 : (dhpsiBlindWords F d (β : ZMod (F.order d)).val
      ((dhpsiCanonWords B).map fun y => F.encode d (H y))).toFinset =
      (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded.image
        (F.encode d) := by
    refine dhpsiBlindWords_toFinset_encode F d β (B.toFinset.image H) _ ?_
    ext w; simp
  have hecho : ∀ pair, pair ∈ dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
      ((dhpsiCanonWords A).map fun x => dhpsiBlindWord F d (α : ZMod (F.order d)).val
        (F.encode d (H x))) ↔
      ∃ p ∈ (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).echoed,
        pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output := by
    intro pair
    refine dhpsiDoubleBlindWords_mem_iff F d β (clientRound1 H α A.toFinset) _ ?_ pair
    ext w
    simp only [dhpsiBlindWords_eq_canon_clientRound1, List.mem_toFinset, List.mem_map,
      mem_dhpsiCanonWords, Finset.mem_image, clientRound1, blindSet] at hr1 ⊢
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(α : ZMod (F.order d)) • H a, ⟨H a, ⟨a, ha, rfl⟩, Units.smul_def _ _⟩, ?_⟩
      simp [dhpsiBlindWord_encode, ← Units.smul_def]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      simp [dhpsiBlindWord_encode, ← Units.smul_def]
  rw [dhpsiClientFinalizeWord, mem_dhpsiFinalizeWords_iff F d H α A
    (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).echoed
    (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded _ _ hecho hr2]
  change x ∈ clientOutput H α β A.toFinset B.toFinset ↔ _
  rw [clientOutput_eq_inter H α β fun a ha b hb =>
    hH a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)]
  simp only [Finset.mem_inter, List.mem_toFinset, mem_dhpsiCanonInter]

/-- Exact 3-message server correctness at the word level: when `H` has no cross-set collisions
between `A` and `B`, `dhpsiServerFinalizeWord` returns `dhpsiCanonInter A B`. -/
theorem dhpsiServerFinalizeWord_eq_inter (d : F.Desc) (H : List Bool → F.Carrier d)
    (α β : (ZMod (F.order d))ˣ) (A B : List (List Bool))
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    dhpsiServerFinalizeWord F d (β : ZMod (F.order d)).val
      ((dhpsiCanonWords B).map fun y => (y, F.encode d (H y)))
      (dhpsiClientRound3Word F d (α : ZMod (F.order d)).val
        ⟨dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
            (dhpsiBlindWords F d (α : ZMod (F.order d)).val
              ((dhpsiCanonWords A).map fun x => F.encode d (H x))),
          dhpsiBlindWords F d (β : ZMod (F.order d)).val
            ((dhpsiCanonWords B).map fun y => F.encode d (H y))⟩)
      (dhpsiBlindWords F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x => F.encode d (H x))) =
      dhpsiCanonInter A B := by
  refine eq_of_pairwise_lt_mem_iff (pairwise_dhpsiCanonWords _) (pairwise_dhpsiCanonInter A B)
    fun y => ?_
  have hr2 : (dhpsiBlindWords F d (β : ZMod (F.order d)).val
      ((dhpsiCanonWords B).map fun y => F.encode d (H y))).toFinset =
      (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded.image
        (F.encode d) := by
    refine dhpsiBlindWords_toFinset_encode F d β (B.toFinset.image H) _ ?_
    ext w; simp
  have hecho : ∀ pair, pair ∈ dhpsiClientRound3Word F d (α : ZMod (F.order d)).val
      ⟨dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
          (dhpsiBlindWords F d (α : ZMod (F.order d)).val
            ((dhpsiCanonWords A).map fun x => F.encode d (H x))),
        dhpsiBlindWords F d (β : ZMod (F.order d)).val
          ((dhpsiCanonWords B).map fun y => F.encode d (H y))⟩ ↔
      ∃ p ∈ doubleBlind α (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded,
        pair.inputWord = F.encode d p.input ∧ pair.outputWord = F.encode d p.output := by
    intro pair
    exact dhpsiDoubleBlindWords_mem_iff F d α
      (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded _ hr2 pair
  rw [dhpsiServerFinalizeWord, mem_dhpsiFinalizeWords_iff F d H β B
    (doubleBlind α (serverRound2 H β (clientRound1 H α A.toFinset) B.toFinset).serverBlinded)
    (clientRound1 H α A.toFinset) _ _ hecho (dhpsiBlindWords_eq_canon_clientRound1 F d H α A)]
  change y ∈ serverOutput H α β A.toFinset B.toFinset ↔ _
  rw [serverOutput_eq_inter H α β fun a ha b hb =>
    hH a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)]
  simp only [Finset.mem_inter, List.mem_toFinset, mem_dhpsiCanonInter]

end WordAlgorithmsCont

end Cslib.Crypto.Protocols.DHPSI
