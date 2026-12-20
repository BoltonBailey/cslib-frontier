/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatDegree

/-!
# Conditional Reconstruction for Shamir Shares under a Dispute and Accusation Interface (`n > 3t`)

This module formalizes deterministic conditional reconstruction and weak-binding properties for
`(t, n)` Shamir shares over any field `F` for `3 * t < n` given a supplied dispute set, a supplied
common broadcast vector, and a supplied peer-accusation matrix. It reuses Shamir threshold secret
sharing (`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`) [Shamir1979], Reed–Solomon
polynomial agreement bounds (`CslibFrontier.Foundations.Data.Code.ReedSolomon`), and the
Berlekamp–Welch decoder (`CslibFrontier.Foundations.Data.Code.BerlekampWelch`)
[WelchBerlekamp1986], [BenOrGoldwasserWigderson1988].

In `Shamir.Params F Party`, the degree bound `t = params.threshold` is the maximum coalition size
that learns nothing, so `t + 1` shares reconstruct a degree-`≤ t` polynomial and the threshold
condition `n > 3t` is `3 * params.threshold < Fintype.card Party`.

## Overview

1. **Dispute-set acceptance, honest core, and unique committed secret (`acceptsSharing`,
   `honestCore`, `MatchesPolyOn`, `HasConsistentCore`, `existsUnique_corePoly`,
   `committedSecret`):**
   Given a share vector `v : Party → F` and a supplied public dispute set `disputed : Finset Party`,
   acceptance holds iff `disputed.card ≤ params.threshold`. When `3 * t < n` and `corrupt.card ≤ t`,
   the non-disputed honest core `honestCore corrupt disputed = (Finset.univ \ corrupt) \ disputed`
   has size at least `t + 1` (`card_honestCore_ge`), so any degree-`≤ t` polynomial matching `v` on
   `honestCore` is unique (`existsUnique_corePoly`) and its constant term equals `committedSecret`
   (computed via `Shamir.reconstruct` without `Classical.choose`, `committedSecret_eq_eval_zero`).

2. **Accusation-filtered reconstruction (`accuserCount`, `acceptedParties`, `reconstructFiltered`,
   `wssReconstruct`, `matchesCoeffs`):**
   Given a supplied common broadcast `w : Party → F` and Boolean accusation matrix
   `accuse : Party → Party → Bool`, a party enters `acceptedParties params accuse` iff at most `t`
   parties accuse it. `wssReconstruct` checks that at least `2 * t + 1` parties are accepted and
   their entries in `w` lie on a single degree-`≤ t` polynomial, returning `some (p.eval 0)` or
   `none`. `matchesCoeffs` gives a decidable coefficient-vector equivalent
   (`matchesCoeffs_iff_matchesPolyOn`) for executable boundary tests.

3. **Conditional reconstruction, weak binding, and Shamir-share privacy (`wss_valid`,
   `wss_weak_binding`, `wss_weak_binding_can_output_some_and_none`,
   `wss_sharingView_eq`):**
   - **Conditional validity (`wss_valid`):** for an honest Shamir sharing `(s, r)` with
     `disputed ⊆ corrupt`, `acceptsSharing` holds and `wssReconstruct` outputs `some s` whenever
     `corrupt.card ≤ t`, `w` matches honest shares outside `corrupt`, honest peers do not accuse
     each other (`hquiet`), and honest peers accuse any corrupt party whose broadcast disagrees with
     its Shamir share (`hcatch`).
   - **Conditional weak binding (`wss_weak_binding`):** assuming
     `acceptsSharing params disputed` (including for an arbitrary corrupt-dealer vector `v`),
     `wssReconstruct` returns *either* `some (committedSecret params corrupt v disputed)` *or*
     `none` for every broadcast `w` agreeing with `v` on `honestCore` (`hw`) and every accusation
     matrix quiet on `honestCore` (`hquiet`).
   - **Both `some s` and `none` are reachable (`wss_weak_binding_can_output_some_and_none`):** for
     `1 ≤ t` and `3 * t < n`, an explicit corrupt-dealer vector `v` passing `acceptsSharing` and
     `HasConsistentCore` (with one party `d ∈ disputed` receiving `share + 1`) yields `some s` under
     one admissible accusation matrix and `none` under another (both quiet on `honestCore`).
   - **Shamir-share privacy (`wss_sharingView_eq`):** for an honest Shamir dealing and any
     `corrupt` with `corrupt.card ≤ t`, the joint `PMF` of `corrupt`'s Shamir shares paired with
     any deterministic `corruptDispute` function of those corrupt shares (with no interactive
     verification transcript) is identical for any two secrets `s₀, s₁ : F`, by postprocessing
     Shamir privacy (`Shamir.uniformOfFintype_map_restrict_share`).

4. **Unfiltered Berlekamp–Welch comparison and tightness bounds
   (`berlekampWelch_weak_binding_of_core`, `not_valid_with_t_plus_one_corrupt`,
   `core_ambiguous_at_three_mul_threshold`):**
   - Without the accusation filter, `Cslib.Code.berlekampWelch` achieves weak binding when at least
     `2 * t + 1` parties in a core `G` match a degree-`≤ t` polynomial (honest-dealer validity is
     already provided by `Shamir.robustReconstruct_bgw_eq_some`); under the accusation interface,
     the required consistent core
     drops to `t + 1`. (The companion test file exhibits a concrete `n = 4, t = 1` non-collinear
     dealing where unfiltered `berlekampWelch` flips between `some 0` and `some 3`.)
   - **`t + 1` corruptions break validity (`not_valid_with_t_plus_one_corrupt`):** for `1 ≤ t`, a
     coalition of size `t + 1` can falsely accuse every honest party so `wssReconstruct` returns
     `none` on any broadcast (in particular an honest sharing and honest broadcast).
   - **`n = 3t` breaks core commitment (`core_ambiguous_at_three_mul_threshold`):** when
     `Fintype.card Party = 3 * t`, disjoint `corrupt` and `disputed` of size `t` leave only `t`
     parties in `honestCore`, so for any two secrets `s₁ ≠ s₂`, `Shamir.interpCoeffs` produces
     degree-`≤ t` sharings agreeing everywhere on `honestCore` yet reconstructing to `s₁` and `s₂`.

## Scope

* **Relationship to Rabin–Ben-Or (STOC 1989):** The full Rabin–Ben-Or weak secret sharing (WSS)
  protocol operates at the honest-majority threshold `n ≥ 2t + 1` using broadcast and randomized
  information-checking (IC) vectors with tunable failure probability, and **remains open** (tracked
  under #5684; not formalized here). This module formalizes only the deterministic `n > 3t`
  conditional reconstruction layer for Shamir shares under a supplied dispute set `disputed`,
  supplied common
  broadcast `w`, supplied accusation matrix `accuse`, and assumed hypotheses (`hw`, `hquiet`,
  `hcatch`). Rabin–Ben-Or (STOC 1989) is cited below solely as background
  motivation (no local PDF was inspected, so no theorem or page locators are claimed).
* **Supplied dispute/accusation interface (no interactive verification transcript):** Neither a
  sharing-phase verification subprotocol nor an interactive reconstruction transcript is modeled
  here; bivariate polynomial sharing and IC-vector checking are left out of scope (either mechanism
  would need to be composed separately to discharge `disputed`, `hquiet`, and `hcatch`).
  Likewise, `wss_sharingView_eq` covers only `corrupt`'s raw Shamir shares paired with a
  deterministic function `corruptDispute : (corrupt → F) → Finset Party`, omitting any interactive
  verification messages.
* **Reuse note on Berlekamp–Welch:** Standalone `Shamir.robustReconstruct` and honest-dealer
  validity (`Shamir.robustReconstruct_bgw_eq_some`) are provided by `Shamir.Robust` on
  `upstream/main` and are not duplicated here; this module keeps only the separate consistent-core
  comparison `berlekampWelch_weak_binding_of_core`.
* **Computability:** `reconstructFiltered` and `wssReconstruct` are `noncomputable` (selecting a
  decidable existence test via `Classical` and evaluating `Shamir.reconstruct`); `acceptsSharing`,
  `honestCore`, `accuserCount`, `acceptedParties`, and `matchesCoeffs` are computable.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.WSS.acceptsSharing`: dispute-set acceptance predicate
  `disputed.card ≤ params.threshold`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.honestCore`: non-disputed honest parties
  `(Finset.univ \ corrupt) \ disputed`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.MatchesPolyOn`: degree-`≤ t` polynomial agreement on a
  subset `S`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.HasConsistentCore`: existence of a degree-`≤ t`
  polynomial matching `v` on `honestCore`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.committedSecret`: secret fixed by `v` on `honestCore`
  via `Shamir.reconstruct`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.accuserCount`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.acceptedParties`: accusation counts and the set of
  parties accused by at most `params.threshold` peers.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.reconstructFiltered`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.wssReconstruct`: `Option F` degree-checked
  reconstruction returning `some s` or `none`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.matchesCoeffs`: decidable monomial-coefficient
  agreement predicate equivalent to `MatchesPolyOn`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.WSS.card_honestCore_ge`: `t + 1 ≤ (honestCore C D).card`
  when `3 * t < n`, `C.card ≤ t`, and `acceptsSharing params D`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.existsUnique_corePoly`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.committedSecret_eq_eval_zero`: unique degree-`≤ t`
  polynomial and constant term determined by `honestCore`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.reconstructFiltered_eq_some_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.matchesCoeffs_iff_matchesPolyOn`: exact
  characterization of `reconstructFiltered` and equivalence with decidable `matchesCoeffs`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_valid`: conditional honest-dealer validity for
  `3 * t < n` under `corrupt.card ≤ t`, `disputed ⊆ corrupt`, and supplied `hw`/`hquiet`/`hcatch`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_weak_binding`: conditional weak binding
  (`some (committedSecret ...)` or `none`) assuming `acceptsSharing`, `hw`, and `hquiet`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_weak_binding_can_output_some_and_none`: under the
  dispute/accusation interface, an accepted corrupt-dealer vector can yield either `some s` or
  `none` depending on the accusation matrix.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_sharingView_eq`: exact `t`-threshold privacy for
  the Shamir shares paired with a deterministic `corruptDispute` function of those shares (without
  an interactive verification transcript), as postprocessing of
  `Shamir.uniformOfFintype_map_restrict_share`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.berlekampWelch_weak_binding_of_core`: unfiltered
  Berlekamp–Welch weak binding under a `2 * t + 1` consistent core.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.not_valid_with_t_plus_one_corrupt`: `t + 1` corrupt
  parties force `wssReconstruct = none` on any broadcast (in particular an honest sharing).
* `Cslib.Crypto.Protocols.SecretSharing.WSS.core_ambiguous_at_three_mul_threshold`: at `n = 3t`,
  `honestCore` leaves the secret undetermined across any `s₁ ≠ s₂`.

## References

* T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest Majority*,
  STOC 1989 (background motivation for the weak-binding output interface; their `n ≥ 2t + 1`
  check-vector WSS protocol is not formalized here, and no local PDF was inspected).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*][BenOrGoldwasserWigderson1988].
* [L. R. Welch, E. R. Berlekamp, *Error correction for algebraic block codes*][WelchBerlekamp1986].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.WSS

open Cslib.Code
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open Finset

/-! ### Sharing-Phase Acceptance, Honest Core, and Unique Committed Secret -/

section Core

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Sharing-phase acceptance predicate: the public set `disputed` of unresolved complainants has
size at most `params.threshold`. -/
@[expose] def acceptsSharing (params : Params F Party) (disputed : Finset Party) : Prop :=
  disputed.card ≤ params.threshold

instance (params : Params F Party) (disputed : Finset Party) :
    Decidable (acceptsSharing params disputed) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The non-disputed honest parties remaining after removing both `corrupt` and `disputed`. -/
@[expose] def honestCore [DecidableEq Party] (corrupt disputed : Finset Party) : Finset Party :=
  (Finset.univ \ corrupt) \ disputed

/-- For `3 * t < n`, `corrupt.card ≤ t`, and an accepted dispute set (`disputed.card ≤ t`), the
non-disputed honest core has size at least `t + 1`. -/
theorem card_honestCore_ge [DecidableEq Party] (params : Params F Party)
    (hn : 3 * params.threshold < Fintype.card Party) {corrupt disputed : Finset Party}
    (hc : corrupt.card ≤ params.threshold) (hd : acceptsSharing params disputed) :
    params.threshold + 1 ≤ (honestCore corrupt disputed).card := by
  finset_card [honestCore, acceptsSharing]

/-- A polynomial `p` of degree strictly below `params.threshold + 1` matches `v` on `S`. -/
@[expose] def MatchesPolyOn (params : Params F Party) (S : Finset Party) (v : Party → F)
    (p : _root_.Polynomial F) : Prop :=
  p.degree < (params.threshold + 1 : ℕ) ∧ ∀ i ∈ S, p.eval (params.point i) = v i

/-- Sharing-phase core consistency: all non-disputed honest parties hold shares lying on a common
degree-`≤ params.threshold` polynomial. -/
@[expose] def HasConsistentCore [DecidableEq Party] (params : Params F Party)
    (corrupt : Finset Party) (v : Party → F) (disputed : Finset Party) : Prop :=
  ∃ p : _root_.Polynomial F, MatchesPolyOn params (honestCore corrupt disputed) v p

/-- Any two degree-`≤ params.threshold` polynomials agreeing with `v` on at least
`params.threshold + 1` parties are equal. -/
theorem eq_of_matchesPolyOn (params : Params F Party) {S : Finset Party}
    (hS : params.threshold + 1 ≤ S.card) {v : Party → F} {p q : _root_.Polynomial F}
    (hp : MatchesPolyOn params S v p) (hq : MatchesPolyOn params S v q) : p = q := by
  classical
  rcases hp, hq with ⟨⟨_, hpeval⟩, ⟨_, hqeval⟩⟩
  by_contra hne
  have hle := card_filter_eval_eq_eval_le (d := params.threshold) params.point_injective
    (by nat_degree) (by nat_degree) hne
  have := Finset.card_le_card (s := S) (t := Finset.univ.filter fun i =>
      p.eval (params.point i) = q.eval (params.point i))
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hpeval i hi).trans (hqeval i hi).symm⟩
  omega

/-- For `3 * t < n`, `corrupt.card ≤ t`, an accepted dispute set, and a consistent honest core,
there is a *unique* degree-`≤ t` polynomial matching `v` on `honestCore corrupt disputed`. -/
theorem existsUnique_corePoly [DecidableEq Party] (params : Params F Party)
    (hn : 3 * params.threshold < Fintype.card Party) {corrupt disputed : Finset Party}
    (hc : corrupt.card ≤ params.threshold) (hd : acceptsSharing params disputed)
    {v : Party → F} (hcore : HasConsistentCore params corrupt v disputed) :
    ∃! p : _root_.Polynomial F, MatchesPolyOn params (honestCore corrupt disputed) v p :=
  let ⟨p, hp⟩ := hcore
  ⟨p, hp, fun _ hq => eq_of_matchesPolyOn params (card_honestCore_ge params hn hc hd) hq hp⟩

/-- Reconstruct a degree-`≤ t` polynomial's constant term from its evaluations on any set `S` of
size at least `t + 1` via `Shamir.reconstruct`. -/
private theorem reconstruct_eq_eval_zero_of_matchesPolyOn (params : Params F Party)
    {S : Finset Party} (hS : params.threshold + 1 ≤ S.card) {v : Party → F}
    {p : _root_.Polynomial F} (hp : MatchesPolyOn params S v p) :
    reconstruct params S (fun i : S => v i.val) = p.eval 0 := by
  have hpoly : Polynomial.sharingPolynomial (p.eval 0)
      (Polynomial.tailPolynomial params.threshold fun k => p.coeff (k.val + 1)) = p :=
    _root_.Polynomial.coeff_zero_eq_eval_zero p ▸
      Polynomial.sharingPolynomial_tailPolynomial_coeff hp.1
  rw [show (fun i : S => v i.val) = fun i : S => share params (fun k => p.coeff (k.val + 1))
    (p.eval 0) i.val from funext fun i => by rw [← hp.2 i.val i.property, share, hpoly]]
  exact reconstruct_share_eq_secret params _ (p.eval 0) hS

/-- The secret committed by a sharing transcript `v` on `honestCore corrupt disputed`, defined
directly via `Shamir.reconstruct` (no `Classical.choose`). -/
@[expose] noncomputable def committedSecret [DecidableEq Party] (params : Params F Party)
    (corrupt : Finset Party) (v : Party → F) (disputed : Finset Party) : F :=
  reconstruct params (honestCore corrupt disputed) (fun i => v i.val)

/-- Whenever `honestCore corrupt disputed` has size at least `t + 1` and matches `p`,
`committedSecret` equals `p.eval 0`. -/
theorem committedSecret_eq_eval_zero [DecidableEq Party] (params : Params F Party)
    {corrupt disputed : Finset Party}
    (hcard : params.threshold + 1 ≤ (honestCore corrupt disputed).card)
    {v : Party → F} {p : _root_.Polynomial F}
    (hp : MatchesPolyOn params (honestCore corrupt disputed) v p) :
    committedSecret params corrupt v disputed = p.eval 0 :=
  reconstruct_eq_eval_zero_of_matchesPolyOn params hcard hp

/-- An honest Shamir sharing `(s, r)` matches its sharing polynomial on every subset `S`. -/
theorem matchesPolyOn_share (params : Params F Party) (S : Finset Party)
    (r : Randomness params) (s : F) :
    MatchesPolyOn params S (share params r s)
      (Polynomial.sharingPolynomial s (Polynomial.tailPolynomial params.threshold r)) :=
  ⟨by exact_mod_cast
      Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s params.threshold r,
    fun _ _ => rfl⟩

end Core

/-! ### Accusation-Filtered Reconstruction, Validity, and Weak Binding -/

section Reconstruction

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Number of peers accusing party `i` under Boolean accusation matrix `accuse` (`accuse j i = true`
means party `j` accuses party `i`). -/
@[expose] def accuserCount (accuse : Party → Party → Bool) (i : Party) : ℕ :=
  (Finset.univ.filter fun j => accuse j i = true).card

/-- Parties surviving the reconstruction accusation filter: accused by at most `params.threshold`
peers. -/
@[expose] def acceptedParties (params : Params F Party) (accuse : Party → Party → Bool) :
    Finset Party :=
  Finset.univ.filter fun i => accuserCount accuse i ≤ params.threshold

/-- Any subset `S` of honest parties that no honest peer accuses survives the accusation filter when
`corrupt.card ≤ params.threshold`. -/
theorem subset_acceptedParties_of_honest_quiet (params : Params F Party)
    {corrupt S : Finset Party} (hc : corrupt.card ≤ params.threshold)
    {accuse : Party → Party → Bool}
    (hquiet : ∀ j ∉ corrupt, ∀ i ∈ S, accuse j i = false) :
    S ⊆ acceptedParties params accuse := by
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.card_le_card fun j hj => ?_).trans hc⟩
  grind

/-- Any party accused by every honest peer is rejected when `2 * params.threshold < n` and
`corrupt.card ≤ params.threshold`. -/
theorem notMem_acceptedParties_of_honest_accuse (params : Params F Party)
    (hn : 2 * params.threshold < Fintype.card Party) {corrupt : Finset Party}
    (hc : corrupt.card ≤ params.threshold) {accuse : Party → Party → Bool} {i : Party}
    (hacc : ∀ j ∉ corrupt, accuse j i = true) :
    i ∉ acceptedParties params accuse := by
  classical
  intro hmem
  have hsub : Finset.univ \ corrupt ⊆ Finset.univ.filter fun j => accuse j i = true :=
    fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hacc j (Finset.mem_sdiff.mp hj).2⟩
  have hle : (Finset.univ.filter fun j => accuse j i = true).card ≤ params.threshold :=
    (Finset.mem_filter.mp hmem).2
  finset_card

/-- Degree-checked reconstruction on an accepted set `acc`: returns `some s` when `acc` has size at
least `2 * params.threshold + 1` and `w` agrees on all of `acc` with a single degree-`≤ t`
polynomial (recovering `s` via `Shamir.reconstruct`), and returns `none` otherwise. -/
@[expose] noncomputable def reconstructFiltered (params : Params F Party) (acc : Finset Party)
    (w : Party → F) : Option F :=
  open scoped Classical in
  if 2 * params.threshold + 1 ≤ acc.card ∧ ∃ p : _root_.Polynomial F, MatchesPolyOn params acc w p
  then some (reconstruct params acc (fun i => w i.val))
  else none

/-- Exact specification of `reconstructFiltered params acc w = some s`. -/
theorem reconstructFiltered_eq_some_iff (params : Params F Party) (acc : Finset Party)
    (w : Party → F) (s : F) :
    reconstructFiltered params acc w = some s ↔
      2 * params.threshold + 1 ≤ acc.card ∧
        ∃ p : _root_.Polynomial F, MatchesPolyOn params acc w p ∧ p.eval 0 = s := by
  classical
  unfold reconstructFiltered
  split_ifs with hcond
  · rcases hcond with ⟨hcard, p, hp⟩
    rw [reconstruct_eq_eval_zero_of_matchesPolyOn params (by omega) hp, Option.some.injEq]
    exact ⟨fun h => ⟨hcard, p, hp, h⟩, fun ⟨_, q, hq, hqs⟩ =>
      hqs ▸ congrArg (·.eval 0) (eq_of_matchesPolyOn params (by omega) hp hq)⟩
  · exact ⟨by simp, fun ⟨hcard, p, hp, _⟩ => hcond ⟨hcard, p, hp⟩⟩

/-- If `acc` contains a subset `S` of size at least `t + 1` matching `p`, plus at least one party
`j ∈ acc` disagreeing with `p`, then `reconstructFiltered` outputs `none`. -/
theorem reconstructFiltered_eq_none_of_inconsistent (params : Params F Party)
    {acc S : Finset Party} (hS : params.threshold + 1 ≤ S.card) (hSub : S ⊆ acc)
    {w : Party → F} {p : _root_.Polynomial F} (hp : MatchesPolyOn params S w p)
    {j : Party} (hj : j ∈ acc) (hne : p.eval (params.point j) ≠ w j) :
    reconstructFiltered params acc w = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun s h => ?_
  rcases (reconstructFiltered_eq_some_iff params acc w s).mp h with ⟨_, q, hq, _⟩
  exact hne (eq_of_matchesPolyOn params hS hp ⟨hq.1, fun i hi => hq.2 i (hSub hi)⟩ ▸ hq.2 j hj)

/-- Full WSS reconstruction: filter by `acceptedParties params accuse`, then apply
`reconstructFiltered`. -/
@[expose] noncomputable def wssReconstruct (params : Params F Party)
    (accuse : Party → Party → Bool) (w : Party → F) : Option F :=
  reconstructFiltered params (acceptedParties params accuse) w

/-- Computable monomial-coefficient consistency predicate on `acc`: checks that
`∑ k : Fin (t + 1), coeffs k * (params.point i) ^ k = w i` for every `i ∈ acc`. -/
@[expose] def matchesCoeffs (params : Params F Party) (acc : Finset Party) (w : Party → F)
    (coeffs : Fin (params.threshold + 1) → F) : Prop :=
  ∀ i ∈ acc, (∑ k : Fin (params.threshold + 1), coeffs k * params.point i ^ k.val) = w i

instance [DecidableEq F] (params : Params F Party) (acc : Finset Party) (w : Party → F)
    (coeffs : Fin (params.threshold + 1) → F) :
    Decidable (matchesCoeffs params acc w coeffs) :=
  inferInstanceAs (Decidable (∀ i ∈ acc, _ = _))

/-- Equivalence between computable `matchesCoeffs` and polynomial `MatchesPolyOn`. -/
theorem matchesCoeffs_iff_matchesPolyOn (params : Params F Party) (acc : Finset Party)
    (w : Party → F) (s : F) :
    (∃ coeffs : Fin (params.threshold + 1) → F,
        matchesCoeffs params acc w coeffs ∧ coeffs 0 = s) ↔
      (∃ p : _root_.Polynomial F, MatchesPolyOn params acc w p ∧ p.eval 0 = s) := by
  constructor
  · rintro ⟨coeffs, hmc, hs⟩
    refine ⟨∑ k : Fin (params.threshold + 1),
        _root_.Polynomial.C (coeffs k) * _root_.Polynomial.X ^ k.val,
      ⟨by nat_degree, fun i hi => by
        simpa only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
          _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X] using
          hmc i hi⟩, ?_⟩
    rw [_root_.Polynomial.eval_finsetSum, Fin.sum_univ_succ]
    simp [hs]
  · rintro ⟨p, ⟨hdeg, heval⟩, hs⟩
    refine ⟨fun k => p.coeff k.val, fun i hi => ?_, by
      simpa only [Fin.val_zero, _root_.Polynomial.coeff_zero_eq_eval_zero] using hs⟩
    rw [← heval i hi, _root_.Polynomial.eval_eq_sum_range' (n := params.threshold + 1)
      (by nat_degree), ← Fin.sum_univ_eq_sum_range]

/-- **Conditional honest-dealer validity** (`3 * t < n`): for an honest Shamir sharing `(s, r)`
with `corrupt.card ≤ t` and `disputed ⊆ corrupt`, `acceptsSharing` holds, and `wssReconstruct`
outputs `some s` for any supplied common broadcast `w` matching `share params r s` outside
`corrupt` (`hw`) and any accusation matrix `accuse` satisfying `hquiet` and `hcatch`. -/
theorem wss_valid (params : Params F Party)
    (hn : 3 * params.threshold < Fintype.card Party) {corrupt disputed : Finset Party}
    (hc : corrupt.card ≤ params.threshold) (hdisp : disputed ⊆ corrupt)
    (r : Randomness params) (s : F) {w : Party → F}
    (hw : ∀ i ∉ corrupt, w i = share params r s i)
    {accuse : Party → Party → Bool}
    (hquiet : ∀ j ∉ corrupt, ∀ i ∉ corrupt, accuse j i = false)
    (hcatch : ∀ j ∉ corrupt, ∀ c ∈ corrupt, w c ≠ share params r s c → accuse j c = true) :
    acceptsSharing params disputed ∧ wssReconstruct params accuse w = some s := by
  classical
  refine ⟨(Finset.card_le_card hdisp).trans hc, (reconstructFiltered_eq_some_iff ..).mpr ?_⟩
  have hHsub : Finset.univ \ corrupt ⊆ acceptedParties params accuse :=
    subset_acceptedParties_of_honest_quiet params hc fun j hj i hi =>
      hquiet j hj i (Finset.mem_sdiff.mp hi).2
  refine ⟨by finset_card, _, ⟨(matchesPolyOn_share params Finset.univ r s).1, fun i hi => ?_⟩,
    by simp [Polynomial.sharingPolynomial_eval]⟩
  by_cases hiC : i ∈ corrupt
  · exact by_contra fun hne => notMem_acceptedParties_of_honest_accuse params (by omega) hc
      (fun j hj => hcatch j hj i hiC (Ne.symm hne)) hi
  · exact (hw i hiC).symm

/-- **Conditional weak binding on the honest core** (`3 * t < n`): assuming
`acceptsSharing params disputed` (including for an arbitrary corrupt-dealer share vector `v`),
`wssReconstruct` returns either `some (committedSecret ...)` or `none` for every supplied common
broadcast `w` agreeing with `v` on `honestCore` (`hw`) and every accusation matrix `accuse` quiet on
`honestCore` (`hquiet`). -/
theorem wss_weak_binding [DecidableEq Party] (params : Params F Party)
    (hn : 3 * params.threshold < Fintype.card Party) {corrupt disputed : Finset Party}
    (hc : corrupt.card ≤ params.threshold) (hd : acceptsSharing params disputed)
    {v : Party → F} {w : Party → F} (hw : ∀ i ∈ honestCore corrupt disputed, w i = v i)
    {accuse : Party → Party → Bool}
    (hquiet : ∀ j ∉ corrupt, ∀ i ∈ honestCore corrupt disputed, accuse j i = false) :
    wssReconstruct params accuse w = some (committedSecret params corrupt v disputed) ∨
      wssReconstruct params accuse w = none := by
  cases hrec : wssReconstruct params accuse w with
  | none => exact Or.inr rfl
  | some s =>
    rcases (reconstructFiltered_eq_some_iff ..).mp hrec with ⟨_, q, hq, rfl⟩
    exact Or.inl <| congrArg some (committedSecret_eq_eval_zero params
      (card_honestCore_ge params hn hc hd)
      ⟨hq.1, fun i hi => (hq.2 i (subset_acceptedParties_of_honest_quiet params hc hquiet hi)).trans
        (hw i hi)⟩).symm

/-- **Both `some s` and `none` are reachable under this dispute/accusation interface**: for
`1 ≤ t`, `3 * t < n`, any `corrupt` with `corrupt.card ≤ t`, and any party `d : Party` (in
particular any honest party `d ∉ corrupt`), shifting `d`'s Shamir share by `+ 1` with
`disputed = {d}` yields a corrupt-dealer vector `v` passing `acceptsSharing` and
`HasConsistentCore` with `committedSecret = s`, while two admissible accusation matrices (both
quiet on `honestCore`) produce `some s` and `none` respectively. -/
theorem wss_weak_binding_can_output_some_and_none [DecidableEq Party] (params : Params F Party)
    (ht : 1 ≤ params.threshold) (hn : 3 * params.threshold < Fintype.card Party)
    {corrupt : Finset Party} (hc : corrupt.card ≤ params.threshold)
    (d : Party) (r : Randomness params) (s : F) :
    let v : Party → F := fun i => if i = d then share params r s d + 1 else share params r s i
    let disputed : Finset Party := {d}
    acceptsSharing params disputed ∧
    HasConsistentCore params corrupt v disputed ∧
    committedSecret params corrupt v disputed = s ∧
    (∃ accuse : Party → Party → Bool,
      (∀ j ∉ corrupt, ∀ i ∈ honestCore corrupt disputed, accuse j i = false) ∧
      wssReconstruct params accuse v = some s) ∧
    (∃ accuse : Party → Party → Bool,
      (∀ j ∉ corrupt, ∀ i ∈ honestCore corrupt disputed, accuse j i = false) ∧
      wssReconstruct params accuse v = none) := by
  have hdAcc : acceptsSharing params {d} := by simpa [acceptsSharing] using ht
  let p := Polynomial.sharingPolynomial s (Polynomial.tailPolynomial params.threshold r)
  let v : Party → F := fun i => if i = d then share params r s d + 1 else share params r s i
  have hne_core : ∀ i ∈ honestCore corrupt {d}, i ≠ d := fun i hi heq =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr heq)
  have hpCore : MatchesPolyOn params (honestCore corrupt {d}) v p :=
    ⟨(matchesPolyOn_share params Finset.univ r s).1,
      fun i hi => by simp [v, p, share, hne_core i hi]⟩
  have hcoreCard := card_honestCore_ge params hn hc hdAcc
  refine ⟨hdAcc, ⟨p, hpCore⟩, by
      simpa [p, Polynomial.sharingPolynomial_eval] using
        committedSecret_eq_eval_zero params hcoreCard hpCore,
    ⟨fun _ i => decide (i = d), fun _ _ i hi => by simp [hne_core i hi], ?_⟩,
    ⟨fun _ _ => false, fun _ _ _ _ => rfl, ?_⟩⟩
  · have haccEq : acceptedParties params (fun _ i => decide (i = d)) = Finset.univ.erase d := by
      ext i
      by_cases hid : i = d <;> simp [acceptedParties, accuserCount, hid]
      omega
    rw [wssReconstruct, haccEq, reconstructFiltered_eq_some_iff]
    exact ⟨by finset_card, p, ⟨hpCore.1, fun i hi => by
      simp [p, share, (Finset.mem_erase.mp hi).1]⟩, by simp [p, Polynomial.sharingPolynomial_eval]⟩
  · rw [wssReconstruct, acceptedParties,
      Finset.filter_true_of_mem fun _ _ => by simp [accuserCount]]
    exact reconstructFiltered_eq_none_of_inconsistent params hcoreCard (Finset.subset_univ _)
      hpCore (Finset.mem_univ d) (by simp [p, share])

end Reconstruction

/-! ### Unfiltered Berlekamp–Welch Comparison -/

section BerlekampWelchComparison

variable {F Party : Type*} [Field F] [Fintype Party] [DecidableEq F]

/-- **Unfiltered Berlekamp–Welch weak binding** (`3 * t < n`): without an accusation filter,
`Cslib.Code.berlekampWelch` at radius `t` returns either `some (p.eval 0)` or `none` whenever `w`
agrees with a degree-`≤ t` polynomial `p` on at least `2 * t + 1` parties `G`. (Compare with
`wss_weak_binding`, where the accusation filter lowers the required consistent
core to `t + 1`.) -/
theorem berlekampWelch_weak_binding_of_core (params : Params F Party)
    {G : Finset Party} (hG : 2 * params.threshold + 1 ≤ G.card) {w : Party → F}
    {p : _root_.Polynomial F} (hp : MatchesPolyOn params G w p) :
    (berlekampWelch params.point params.threshold (params.threshold + 1) w).map
        (fun q => q.eval 0) = some (p.eval 0) ∨
      (berlekampWelch params.point params.threshold (params.threshold + 1) w).map
        (fun q => q.eval 0) = none := by
  cases hbw : berlekampWelch params.point params.threshold (params.threshold + 1) w with
  | none => exact Or.inr rfl
  | some q =>
    left
    have hdist := hammingDist_le_of_berlekampWelch_eq_some hbw
    let agree := G.filter fun i => q.eval (params.point i) = w i
    let disagree := G.filter fun i => ¬ (q.eval (params.point i) = w i)
    have hdisSub : disagree ⊆ Finset.univ.filter fun i => q.eval (params.point i) ≠ w i :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hagreeCard : params.threshold + 1 ≤ agree.card := by finset_card [hammingDist]
    simpa only [Option.map_some, Option.some.injEq] using congrArg (·.eval 0)
      (eq_of_matchesPolyOn params hagreeCard
        ⟨degree_lt_of_berlekampWelch_eq_some hbw, fun i hi => (Finset.mem_filter.mp hi).2⟩
        ⟨hp.1, fun i hi => hp.2 i (Finset.mem_filter.mp hi).1⟩)

end BerlekampWelchComparison

/-! ### Exact `t`-Threshold Shamir-Share Privacy -/

section Privacy

variable {F Party : Type*} [Field F] [Fintype F] [Fintype Party]

/-- **Exact `t`-threshold Shamir-share privacy**: for an honest dealer sampling uniform Shamir
tail coefficients, any coalition `corrupt` with `corrupt.card ≤ params.threshold`, any
deterministic function `corruptDispute : (corrupt → F) → Finset Party` of the corrupt Shamir
shares, and any two secrets `s₀, s₁ : F`, the joint `PMF` of `corrupt`'s Shamir shares paired with
`corruptDispute` (without any interactive verification transcript) is identical for `s₀` and `s₁`,
by postprocessing `Shamir.uniformOfFintype_map_restrict_share`. -/
theorem wss_sharingView_eq (params : Params F Party) (corrupt : Finset Party)
    (hc : corrupt.card ≤ params.threshold)
    (corruptDispute : (corrupt → F) → Finset Party) (s₀ s₁ : F) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r => ((fun c : corrupt => share params r s₀ c.val),
          corruptDispute (fun c : corrupt => share params r s₀ c.val))) =
      (PMF.uniformOfFintype (Randomness params)).map
        (fun r => ((fun c : corrupt => share params r s₁ c.val),
          corruptDispute (fun c : corrupt => share params r s₁ c.val))) := by
  classical
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun σ => (σ, corruptDispute σ))
      ((uniformOfFintype_map_restrict_share params corrupt hc s₀).trans
        (uniformOfFintype_map_restrict_share params corrupt hc s₁).symm)

end Privacy

/-! ### Generic Tightness Bounds (`t + 1` Corruptions and `n = 3t`) -/

section Tightness

variable {F Party : Type*} [Field F] [Fintype Party]

/-- **Tightness in reconstruction (`t + 1` corruptions break validity)**: for `1 ≤ t`, a corrupt
coalition of size `t + 1` can falsely accuse every honest party (while honest parties remain
completely quiet), forcing `wssReconstruct` to return `none` on any broadcast `w`. -/
theorem not_valid_with_t_plus_one_corrupt (params : Params F Party) (ht : 1 ≤ params.threshold)
    {corrupt : Finset Party} (hc : corrupt.card = params.threshold + 1) (w : Party → F) :
    ∃ accuse : Party → Party → Bool,
      (∀ j ∉ corrupt, ∀ i : Party, accuse j i = false) ∧
      wssReconstruct params accuse w = none := by
  classical
  refine ⟨fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt), fun j hj i => by simp [hj],
    Option.eq_none_iff_forall_ne_some.mpr fun s hrec => ?_⟩
  rcases (reconstructFiltered_eq_some_iff ..).mp hrec with ⟨hcard, _⟩
  have hsub : acceptedParties params (fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt)) ⊆ corrupt :=
    fun i hi => by_contra fun hiC => by
      have hle := (Finset.mem_filter.mp hi).2
      simp only [accuserCount, hiC, not_false_eq_true, and_true, decide_eq_true_eq,
        Finset.filter_mem_eq_inter, Finset.univ_inter] at hle
      omega
  have := Finset.card_le_card hsub
  omega

/-- **Tightness in party count (`n = 3t` breaks core commitment)**: when
`Fintype.card Party = 3 * params.threshold`, disjoint `corrupt` and `disputed` sets of size
`params.threshold` leave only `params.threshold` parties in `honestCore`, so for any baseline share
vector `σ` on `honestCore` and any two secrets `s₁, s₂ : F`, there exist degree-`≤ t` Shamir
sharings `r₁, r₂` matching `σ` everywhere on `honestCore` while reconstructing to `s₁` and `s₂` on
`Finset.univ \ disputed` (size `2 * t`). -/
theorem core_ambiguous_at_three_mul_threshold [DecidableEq Party] (params : Params F Party)
    (ht : 1 ≤ params.threshold) (hn : Fintype.card Party = 3 * params.threshold)
    {corrupt disputed : Finset Party} (hc : corrupt.card = params.threshold)
    (hd : disputed.card = params.threshold) (hdisj : Disjoint corrupt disputed)
    (σ : honestCore corrupt disputed → F) (s₁ s₂ : F) :
    (honestCore corrupt disputed).card = params.threshold ∧
    ∃ r₁ r₂ : Randomness params,
      (∀ i : honestCore corrupt disputed, share params r₁ s₁ i.val = σ i) ∧
      (∀ i : honestCore corrupt disputed, share params r₂ s₂ i.val = σ i) ∧
      reconstruct params (Finset.univ \ disputed) (fun i => share params r₁ s₁ i.val) = s₁ ∧
      reconstruct params (Finset.univ \ disputed) (fun i => share params r₂ s₂ i.val) = s₂ := by
  have hcoreCard : (honestCore corrupt disputed).card = params.threshold := by
    finset_card [honestCore]
  have hauth : authorized params (Finset.univ \ disputed) := by finset_card [authorized]
  exact ⟨hcoreCard, interpCoeffs params _ hcoreCard.le s₁ σ,
    interpCoeffs params _ hcoreCard.le s₂ σ,
    share_interpCoeffs params _ hcoreCard.le s₁ σ, share_interpCoeffs params _ hcoreCard.le s₂ σ,
    reconstruct_share_eq_secret params _ s₁ hauth, reconstruct_share_eq_secret params _ s₂ hauth⟩

end Tightness

end Cslib.Crypto.Protocols.SecretSharing.WSS
