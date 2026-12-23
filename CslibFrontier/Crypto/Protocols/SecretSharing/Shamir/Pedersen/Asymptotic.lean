/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Pedersen VSS: word-level asymptotic discrete-logarithm binding reduction

This module complements `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen` and
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Concrete` with a computable,
uniform strict probabilistic polynomial-time (`IsPPTOn`) reduction from word-level Pedersen VSS
binding to `PrimeOrderGroupFamily.DiscreteLog setup`.

## Wire model and reduction

A dealer in `bindingGame` receives public group parameters `d ← setup n` and a uniformly random
second base encoded as `F.encode d (α • F.generator d)`, and outputs a `WordEquivocation`
consisting of encoded commitments `[C_0, ..., C_t]` and two lists of `WordShare` entries
`(node, value, blinding)`. The equivocation is valid (`WordEquivocation.Valid`) when the commitment
words encode a vector `C : Fin (t + 1) → F.Carrier d`, both openings contain at least `t + 1`
shares at distinct evaluation points modulo `F.order d` satisfying the Pedersen verification
equation `value • g + blinding • h = Feldman.evalCommit C node`, and their Lagrange-reconstructed
secrets at `0` (`lagrangeReconstructNat`) disagree modulo `F.order d`. Nonzero evaluation points
are not required for extraction, because Lagrange interpolation at `0` recovers `C 0` even if `0`
is among the nodes.

Given any word-level equivocator `A`, the discrete-logarithm adversary `vssToDLWord F A` forwards
`(d, hWord)` to `A`, reconstructs the two constant-term openings `(s₁, r₁)` and `(s₂, r₂)` in
polynomial time using `PrimeOrderGroupFamily.lagrangeWeightNat`, and outputs the binary word of
`PrimeOrderGroupFamily.extractNat q r₂ s₁ r₁ s₂`. Because every valid equivocation yields two
distinct openings of `C 0 = F.pedersenCommit d h sᵢ rᵢ`, `extractNat_eq_of_pedersenCommit_eq`
extracts `α` with zero loss.

Every valid typed `Pedersen.Equivocation` from `Shamir.Pedersen.Concrete` encodes to a valid
`WordEquivocation` via `encodeEquivocation` (`encodeEquivocation_valid`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encWordShare`: labeled binary share record
  `(node, value, blinding)` and its `enc_structure` encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordEquivocation`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encWordEquivocation`: word-level dealer
  equivocation record and its `enc_structure` encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.lagrangeReconstructNat`: constant-term
  Lagrange reconstruction modulo `q` on natural numbers via `lagrangeWeightNat`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordEquivocation.Valid`: validity predicate
  for word-level Pedersen VSS equivocations.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encodeEquivocation`: choice-free wire
  encoding of a typed `Pedersen.Equivocation`, sorting shares by `(params.point i).val`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.bindingGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.vssToDLWord`: the asymptotic word-level
  binding game and the explicit discrete-logarithm reduction.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.lagrangeReconstructNat_cast`: `ZMod q`
  characterization of `lagrangeReconstructNat`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encodeEquivocation_eq_of_pairwise`:
  explicit share-list characterization of `encodeEquivocation` for point-sorted party lists.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encodeEquivocation_valid`: valid typed
  `Pedersen.Equivocation` values encode to valid `WordEquivocation` values.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.isPPTOn_vssToDLWord`: explicit uniform
  strict-PPT certificate for `vssToDLWord F A`.
* `succProbability_bindingGame_le_discreteLogGame`: tight per-parameter binding reduction to
  `PrimeOrderGroupFamily.discreteLogGame`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.negligible_bindingGame_of_discreteLog`:
  asymptotic computational binding under `PrimeOrderGroupFamily.DiscreteLog`.

## References

This word-level asymptotic binding game (`bindingGame`, drawing `α` uniformly via
`PMF.uniformOfFintype (ZMod (F.order d))` over an arbitrary `setup`, rather than fair-coin
`sampleExp` as in `PedersenCommitment.ProbComp`) and strict-PPT reduction are an **original**
asymptotic formulation extending `Shamir.Pedersen.Concrete` (relates to #5684), not a registered
formalization of a cited theorem from [Pedersen1991], Sections 4–6.

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 10.5
  (Attack Game 10.4 / Definition 10.6, p. 409; Section 10.5.2, pp. 413–414) for `DiscreteLog`, and
  Section 10.6.1, Fact 10.3 (pp. 414–415) for Pedersen commitment extraction.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1 (via `extractNat_eq_of_pedersenCommit_eq`);
  Sections 4–6 are cited only as historical context for threshold VSS.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-! ### Wire records and encodings -/

/-- A labeled Pedersen VSS share on the wire: evaluation node, secret share, and blinding share,
represented as natural numbers (read modulo the group order `F.order d`). -/
structure WordShare where
  /-- The party's evaluation point modulo the group order. -/
  node : ℕ
  /-- The share of the secret polynomial. -/
  value : ℕ
  /-- The share of the blinding polynomial. -/
  blinding : ℕ
  deriving DecidableEq

/-- Multi-tape encoding of `WordShare` in field order `(node, value, blinding)`, with all three
natural numbers encoded in binary (`encNat`); `enc_structure` frames `node` and `value` and leaves
the trailing `blinding` field unframed. -/
enc_structure encWordShare : WordShare where
  node : encNat, value : encNat, blinding : encNat

/-- A word-level Pedersen VSS equivocation: encoded commitments `[C_0, ..., C_t]` together with two
coalitions' lists of labeled `WordShare` entries. -/
structure WordEquivocation where
  /-- Encoded group commitments `C_0, ..., C_t`. -/
  commitments : List (List Bool)
  /-- First coalition's labeled shares. -/
  first : List WordShare
  /-- Second coalition's labeled shares. -/
  second : List WordShare
  deriving DecidableEq

/-- Multi-tape encoding of `WordEquivocation` in field order `(commitments, first, second)`, using
`encList encBits` for `commitments` and `encList encWordShare` (binary `encNat` fields) for `first`
and `second`; `enc_structure` frames `commitments` and `first` and leaves the trailing `second`
field unframed. -/
enc_structure encWordEquivocation : WordEquivocation where
  commitments : (encList encBits),
  first : (encList encWordShare),
  second : (encList encWordShare)

/-! ### Constant-term Lagrange reconstruction on natural numbers -/

/-- Lagrange reconstruction of a polynomial's constant term (`x = 0`) modulo `q` from a list of
`(node, value)` pairs, computed directly on natural numbers via `lagrangeWeightNat`. -/
@[expose] def lagrangeReconstructNat (q : ℕ) (pts : List (ℕ × ℕ)) : ℕ :=
  let nodes := pts.map Prod.fst
  pts.foldl (fun acc p =>
    (acc + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q) 0

private theorem foldl_lagrangeReconstruct_cast {q : ℕ} [Fact q.Prime]
    (nodes : List ℕ) (pts : List (ℕ × ℕ)) (acc : ℕ) :
    ((pts.foldl (fun a p =>
        (a + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q)
        acc : ℕ) : ZMod q) =
      acc + (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  induction pts generalizing acc with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul]
    ring

/-- Modulo a prime `q`, `lagrangeReconstructNat` equals the Lagrange linear combination at `0`. -/
theorem lagrangeReconstructNat_cast {q : ℕ} [Fact q.Prime] (pts : List (ℕ × ℕ)) :
    (lagrangeReconstructNat q pts : ZMod q) =
      (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.map Prod.fst) p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  rw [lagrangeReconstructNat, foldl_lagrangeReconstruct_cast, Nat.cast_zero, zero_add]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeReconstructNat (F : PrimeOrderGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {pts : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hpts : ComputableInPolyTime pts input (encList (encProd encNat encNat))) :
    ComputableInPolyTime
      (fun a => lagrangeReconstructNat (F.order (d a)) (pts a)) input encNat := by
  have _ := F.computableInPolyTime_order
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd F.encDesc (encList encNat))
    (par := fun a => (d a, (pts a).map Prod.fst)) (list := pts) (init := fun _ => 0)
    (step := fun p acc entry =>
      (acc + PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2 entry.1 0 *
        (entry.2 % F.order p.1)) % F.order p.1)
    (by realize_ppt) hpts (.const 0) (by realize_ppt)
    (growth := fun a => (encNat (F.order (d a))).length)
    (F.computableInPolyTime_order.comp hd).polyBounded_length fun a _ _ _ => ?_
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact (Nat.size_le_size (Nat.mod_lt _ (F.prime_order (d a)).pos).le).trans (Nat.le_add_left _ _)

private theorem lagrangeReconstructNat_pedersen_eq_commit_zero (F : PrimeOrderGroupFamily)
    (d : F.Desc) (t : ℕ) (h : F.Carrier d) (C : Fin (t + 1) → F.Carrier d)
    (shares : List WordShare) (hlen : t + 1 ≤ shares.length)
    (hnodup : (shares.map fun s => (s.node : ZMod (F.order d))).Nodup)
    (hver : ∀ s ∈ shares,
      (s.value : ZMod (F.order d)) • F.generator d +
        (s.blinding : ZMod (F.order d)) • h =
          Feldman.evalCommit C (s.node : ZMod (F.order d))) :
    (lagrangeReconstructNat (F.order d) (shares.map fun s => (s.node, s.value)) :
        ZMod (F.order d)) • F.generator d +
      (lagrangeReconstructNat (F.order d) (shares.map fun s => (s.node, s.blinding)) :
        ZMod (F.order d)) • h = C 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let nodes := shares.map WordShare.node
  have hcomm (l : List WordShare) (f : WordShare → Fin (t + 1) → F.Carrier d) :
      (l.map fun s => ∑ j, f s j).sum = ∑ j, (l.map fun s => f s j).sum := by
    induction l <;> simp [Finset.sum_add_distrib, *]
  simp only [lagrangeReconstructNat_cast, List.map_map, Function.comp_def, List.sum_smul,
    ← List.sum_map_add]
  rw [show (shares.map fun s => _).sum = (shares.map fun s => ∑ j : Fin (t + 1),
      ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes s.node 0 : ZMod q) *
        (s.node : ZMod q) ^ (j : ℕ)) • C j).sum from
    congrArg List.sum (List.map_congr_left fun s hs => by
      rw [mul_smul, mul_smul, ← smul_add, hver s hs, Feldman.evalCommit, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _),
    hcomm]
  trans ∑ j : Fin (t + 1), if j = 0 then C 0 else 0
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hdeg : ((_root_.Polynomial.X : _root_.Polynomial (ZMod q)) ^ (j : ℕ)).degree <
        nodes.length := by
      rw [_root_.Polynomial.degree_X_pow]
      exact_mod_cast j.isLt.trans_le (by simpa [nodes] using hlen)
    have heval := congrArg (· • C j) <| PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval
      (by simpa [nodes, List.map_map, Function.comp_def] using hnodup) hdeg 0
    simp only [nodes, List.sum_smul, List.map_map, Function.comp_def, _root_.Polynomial.eval_pow,
      _root_.Polynomial.eval_X, Nat.cast_zero] at heval
    rw [← heval]
    rcases eq_or_ne j 0 with rfl | hj <;> simp [zero_pow, *]
  · simp

/-! ### Validity and bridge to typed `Pedersen.Equivocation` -/

/-- A word-level opening verifies against `C` at threshold `t`: it has at least `t + 1` shares at
distinct evaluation points modulo `F.order d`, each satisfying the Pedersen verification equation.
Zero evaluation points are permitted because Lagrange reconstruction at `0` still holds. -/
@[expose] def wordOpeningVerifies (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (h : F.Carrier d) (C : Fin (t + 1) → F.Carrier d) (shares : List WordShare) : Prop :=
  t + 1 ≤ shares.length ∧
    (shares.map fun s => (s.node : ZMod (F.order d))).Nodup ∧
    ∀ s ∈ shares,
      (s.value : ZMod (F.order d)) • F.generator d +
        (s.blinding : ZMod (F.order d)) • h =
          Feldman.evalCommit C (s.node : ZMod (F.order d))

/-- Propositional validity of a word-level threshold-`t` Pedersen VSS equivocation at `(d, h)`:
the commitment words encode `C : Fin (t + 1) → F.Carrier d`, both openings satisfy
`wordOpeningVerifies`, and their Lagrange-reconstructed secrets at `0` differ modulo `F.order d`. -/
@[expose] def WordEquivocation.Valid (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (h : F.Carrier d) (e : WordEquivocation) : Prop :=
  (∃ C : Fin (t + 1) → F.Carrier d,
    e.commitments = List.ofFn (fun j => F.encode d (C j)) ∧
    wordOpeningVerifies F d t h C e.first ∧
    wordOpeningVerifies F d t h C e.second) ∧
  (lagrangeReconstructNat (F.order d) (e.first.map fun s => (s.node, s.value)) :
      ZMod (F.order d)) ≠
    (lagrangeReconstructNat (F.order d) (e.second.map fun s => (s.node, s.value)) :
      ZMod (F.order d))

/-- Encode a typed `Pedersen.Equivocation` under `params` as a `WordEquivocation`, sorting each
coalition's shares canonically in ascending order of `(params.point i).val` (choice-free). -/
@[expose] def encodeEquivocation (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party)
    (e : Equivocation (ZMod (F.order d)) (F.Carrier d) Party params.threshold) :
    WordEquivocation :=
  letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let r : Party → Party → Prop := fun i j => (params.point i).val ≤ (params.point j).val
  haveI : IsTrans Party r := ⟨fun _ _ _ => Nat.le_trans⟩
  haveI : Std.Total r := ⟨fun _ _ => Nat.le_total _ _⟩
  haveI : Std.Antisymm r := ⟨fun _ _ h₁ h₂ =>
    params.point_injective (ZMod.val_injective (F.order d) (Nat.le_antisymm h₁ h₂))⟩
  { commitments := List.ofFn fun j => F.encode d (e.commitments j)
    first := (e.first.parties.sort r).map fun i =>
      { node := (params.point i).val
        value := (e.first.value i).val
        blinding := (e.first.blinding i).val }
    second := (e.second.parties.sort r).map fun i =>
      { node := (params.point i).val
        value := (e.second.value i).val
        blinding := (e.second.blinding i).val } }

private def sortedParties (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party] (params : Params (ZMod (F.order d)) Party) (S : Finset Party) :
    List Party :=
  letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let r : Party → Party → Prop := fun i j => (params.point i).val ≤ (params.point j).val
  haveI : IsTrans Party r := ⟨fun _ _ _ => Nat.le_trans⟩
  haveI : Std.Total r := ⟨fun _ _ => Nat.le_total _ _⟩
  haveI : Std.Antisymm r := ⟨fun _ _ h₁ h₂ =>
    params.point_injective (ZMod.val_injective (F.order d) (Nat.le_antisymm h₁ h₂))⟩
  S.sort r

private theorem sortedParties_spec (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party] (params : Params (ZMod (F.order d)) Party) (S : Finset Party) :
    (sortedParties F d params S).Nodup ∧
    (∀ i, i ∈ sortedParties F d params S ↔ i ∈ S) ∧
    ((sortedParties F d params S : Multiset Party) = S.val) ∧
    (sortedParties F d params S).Pairwise
      (fun i j => (params.point i).val ≤ (params.point j).val) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let r : Party → Party → Prop := fun i j => (params.point i).val ≤ (params.point j).val
  have : IsTrans Party r := ⟨fun _ _ _ => Nat.le_trans⟩
  have : Std.Total r := ⟨fun _ _ => Nat.le_total _ _⟩
  have : Std.Antisymm r := ⟨fun _ _ h₁ h₂ =>
    params.point_injective (ZMod.val_injective (F.order d) (Nat.le_antisymm h₁ h₂))⟩
  exact ⟨S.sort_nodup r, fun _ => Finset.mem_sort r, S.sort_eq r, S.pairwise_sort r⟩

private def encodeOpening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) (o : Opening (ZMod (F.order d)) Party) :
    List WordShare :=
  (sortedParties F d params o.parties).map fun i =>
    { node := (params.point i).val
      value := (o.value i).val
      blinding := (o.blinding i).val }

private theorem sortedParties_eq_of_pairwise (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party] (params : Params (ZMod (F.order d)) Party) (S : Finset Party)
    (l : List Party) (hl : l.Pairwise fun i j => (params.point i).val < (params.point j).val)
    (hmem : ∀ i, i ∈ l ↔ i ∈ S) :
    sortedParties F d params S = l := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have : Std.Antisymm (fun i j : Party => (params.point i).val ≤ (params.point j).val) :=
    ⟨fun _ _ h₁ h₂ =>
      params.point_injective (ZMod.val_injective (F.order d) (Nat.le_antisymm h₁ h₂))⟩
  have hspec := sortedParties_spec F d params S
  have hl_nodup : l.Nodup := hl.imp fun h => by rintro rfl; exact Nat.lt_irrefl _ h
  have hperm : (sortedParties F d params S).Perm l :=
    (List.perm_ext_iff_of_nodup hspec.1 hl_nodup).mpr fun i => (hspec.2.1 i).trans (hmem i).symm
  exact hperm.eq_of_pairwise' hspec.2.2.2 (hl.imp Nat.le_of_lt)

/-- When strictly point-sorted lists `l₁` and `l₂` enumerate `e.first.parties` and
`e.second.parties`, `encodeEquivocation F d params e` equals the explicit `WordEquivocation` built
by mapping over `l₁` and `l₂`. -/
theorem encodeEquivocation_eq_of_pairwise (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party)
    (e : Equivocation (ZMod (F.order d)) (F.Carrier d) Party params.threshold)
    (l₁ l₂ : List Party)
    (hl₁ : l₁.Pairwise fun i j => (params.point i).val < (params.point j).val)
    (hmem₁ : ∀ i, i ∈ l₁ ↔ i ∈ e.first.parties)
    (hl₂ : l₂.Pairwise fun i j => (params.point i).val < (params.point j).val)
    (hmem₂ : ∀ i, i ∈ l₂ ↔ i ∈ e.second.parties) :
    encodeEquivocation F d params e =
      { commitments := List.ofFn fun j => F.encode d (e.commitments j)
        first := l₁.map fun i =>
          { node := (params.point i).val
            value := (e.first.value i).val
            blinding := (e.first.blinding i).val }
        second := l₂.map fun i =>
          { node := (params.point i).val
            value := (e.second.value i).val
            blinding := (e.second.blinding i).val } } :=
  congrArg₂ (WordEquivocation.mk _)
    (congrArg (List.map _) (sortedParties_eq_of_pairwise F d params e.first.parties l₁ hl₁ hmem₁))
    (congrArg (List.map _) (sortedParties_eq_of_pairwise F d params e.second.parties l₂ hl₂ hmem₂))

private theorem lagrangeReconstructNat_encodeOpening_eq_secret (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) (o : Opening (ZMod (F.order d)) Party) :
    (lagrangeReconstructNat (F.order d)
      ((encodeOpening F d params o).map fun s => (s.node, s.value)) : ZMod (F.order d)) =
        o.secret params := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let _ : DecidableEq o.parties := Classical.decEq o.parties
  let q := F.order d
  have hspec := sortedParties_spec F d params o.parties
  let nodes := (sortedParties F d params o.parties).map fun j => (params.point j).val
  have hnodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
    simpa [nodes, List.map_map, Function.comp_def] using hspec.1.map params.point_injective
  let f : o.parties → ℕ := fun j => (params.point j.val).val
  have hfinj : Function.Injective f := fun _ _ h => Subtype.ext (params.point_injective
    (by simpa [f, ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod q) h))
  have htoFinset : nodes.toFinset = (Finset.univ : Finset o.parties).image f := by
    ext x
    simp [nodes, f, hspec.2.1]
  simp only [lagrangeReconstructNat_cast, encodeOpening, List.map_map, Function.comp_def,
    ZMod.natCast_zmod_val, Opening.secret, Shamir.reconstruct,
    Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, hspec.2.2.1]
  change ∑ x ∈ o.parties, _ = _
  rw [← Finset.sum_coe_sort o.parties]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodup
    (List.mem_map.mpr ⟨i.val, (hspec.2.1 i.val).mpr i.property, rfl⟩) 0]
  congr 1
  simp only [Nat.cast_zero, Lagrange.eval_basis]
  rw [htoFinset, show (params.point i.val).val = f i from rfl, ← Finset.image_erase hfinj,
    Finset.prod_image fun _ _ _ _ h => hfinj h]
  simp [f]

private theorem wordOpeningVerifies_encodeOpening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party] (params : Params (ZMod (F.order d)) Party)
    {h : F.Carrier d} {C : Fin (params.threshold + 1) → F.Carrier d}
    {o : Opening (ZMod (F.order d)) Party}
    (ho : o.Verifies params (F.generator d) h C) :
    wordOpeningVerifies F d params.threshold h C (encodeOpening F d params o) := by
  have hspec := sortedParties_spec F d params o.parties
  refine ⟨by simpa [encodeOpening, Shamir.authorized, sortedParties] using ho.1, ?_, fun s hs => ?_⟩
  · simpa [encodeOpening, List.map_map, Function.comp_def] using hspec.1.map params.point_injective
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩
    simpa [verifyShare] using ho.2 i ((hspec.2.1 i).mp hi)

/-- Every valid typed `Pedersen.Equivocation` encodes to a valid `WordEquivocation`. -/
theorem encodeEquivocation_valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) {h : F.Carrier d}
    {e : Equivocation (ZMod (F.order d)) (F.Carrier d) Party params.threshold}
    (he : e.Valid params (F.generator d) h) :
    (encodeEquivocation F d params e).Valid F d params.threshold h :=
  ⟨⟨e.commitments, rfl, wordOpeningVerifies_encodeOpening F d params he.1,
      wordOpeningVerifies_encodeOpening F d params he.2.1⟩,
    (lagrangeReconstructNat_encodeOpening_eq_secret F d params e.first).trans_ne
      (he.2.2.trans_eq (lagrangeReconstructNat_encodeOpening_eq_secret F d params e.second).symm)⟩

/-! ### Asymptotic word-level binding game and strict-PPT reduction -/

/-- Word-level family Pedersen VSS binding game: draw group parameters `d ← setup n` and a uniform
exponent `α ← ZMod (F.order d)`, give the adversary `(d, F.encode d (α • F.generator d))`, and
accept when it outputs a valid threshold-`threshold d` `WordEquivocation`. -/
@[expose] noncomputable def bindingGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation) (n : ℕ) : Game :=
  open scoped Classical in do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := α • F.generator d
  let e ← ProbComp.eval (A n (d, F.encode d h))
  return decide (e.Valid F d (threshold d) h)

/-- Computable word-level discrete-logarithm adversary built from a word-level Pedersen VSS
equivocator `A`: forward `(d, hWord)` directly to `A`, reconstruct both coalitions' constant-term
secret and blinding values via `lagrangeReconstructNat`, and output the binary word of
`extractNat (F.order d) r₂ s₁ r₁ s₂`. -/
@[expose] def vssToDLWord (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let e ← A n input
  let q := F.order input.1
  let s₁ := lagrangeReconstructNat q (e.first.map fun s => (s.node, s.value))
  let r₁ := lagrangeReconstructNat q (e.first.map fun s => (s.node, s.blinding))
  let s₂ := lagrangeReconstructNat q (e.second.map fun s => (s.node, s.value))
  let r₂ := lagrangeReconstructNat q (e.second.map fun s => (s.node, s.blinding))
  return (PrimeOrderGroupFamily.extractNat q r₂ s₁ r₁ s₂).bits

/-- `vssToDLWord F A` is uniform strict PPT whenever the word-level Pedersen VSS equivocator `A`
is uniform strict PPT. -/
theorem isPPTOn_vssToDLWord (F : PrimeOrderGroupFamily)
    {A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation}
    (hA : IsPPTOn F.encDiscreteLogInput encWordEquivocation (fun input => A input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits (fun input => vssToDLWord F A input.1 input.2) := by
  dsimp only [vssToDLWord]
  unfold PrimeOrderGroupFamily.encDiscreteLogInput at hA ⊢
  realize_ppt

/-- Tight per-parameter binding reduction for Pedersen VSS: at every security parameter `n`, the
success probability of `A` in `bindingGame` is at most the discrete-logarithm success probability
of `vssToDLWord F A`. -/
theorem succProbability_bindingGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation) (n : ℕ) :
    Game.succProbability (bindingGame F setup threshold A n) ≤
      Game.succProbability (F.discreteLogGame setup (vssToDLWord F A) n) := by
  unfold bindingGame PrimeOrderGroupFamily.discreteLogGame vssToDLWord
  refine Game.succProbability_bind_mono_on_support (setup n) fun d _ =>
    Game.succProbability_bind_mono_on_support _ fun α _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
  refine Game.succProbability_bind_mono_on_support _ fun e _ => ?_
  classical
  by_cases he : e.Valid F d (threshold d) (α • F.generator d)
  · obtain ⟨⟨C, -, ⟨hl₁, hn₁, hv₁⟩, ⟨hl₂, hn₂, hv₂⟩⟩, hne⟩ := id he
    have hextract := F.extractNat_eq_of_pedersenCommit_eq d α
      (fun h => hne (congrArg Prod.fst h))
      ((lagrangeReconstructNat_pedersen_eq_commit_zero F d _ _ C e.first hl₁ hn₁ hv₁).trans
        (lagrangeReconstructNat_pedersen_eq_commit_zero F d _ _ C e.second hl₂ hn₂ hv₂).symm)
    simp [Game.succProbability, he, hextract]
  · simp [Game.succProbability, he]

/-- Original word-level asymptotic computational binding formulation for Pedersen VSS extending
`Shamir.Pedersen.Concrete` (relates to #5684; not a registered formalization of a cited theorem
from [Pedersen1991], Sections 4–6): under `PrimeOrderGroupFamily.DiscreteLog` ([BonehShoup2023],
Section 10.5), every uniform strict-PPT word-level equivocator `A` succeeds in `bindingGame`
(which draws `α` uniformly via `PMF.uniformOfFintype (ZMod (F.order d))` over an arbitrary `setup`)
with negligible probability. -/
theorem negligible_bindingGame_of_discreteLog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setup)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation)
    (hA : IsPPTOn F.encDiscreteLogInput encWordEquivocation (fun input => A input.1 input.2)) :
    Negligible fun n => Game.succProbability (bindingGame F setup threshold A n) := by
  have hdl := hDL (vssToDLWord F A) (isPPTOn_vssToDLWord F hA)
  negligible using succProbability_bindingGame_le_discreteLogGame F setup threshold A

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen
