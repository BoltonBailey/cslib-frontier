/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.PH.OracleTranscript
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Search versus Decision for `S₂P`: Equivalence with `TFNP^NP`

Lance Fortnow ([Fortnow][Fortnow2025], `arXiv:2512.02808v1`) showed that while the decision problem
for symmetric alternation `S₂P` (Definition 1, p. 1) lies in `ZPP^NP` ([Cai][Cai2007], formalized in
`S2P.ZPPNP`), the witness *search* problem for `S₂P` is equivalent to `TFNP^NP`, the class of total
search problems verifiable in polynomial time with an `NP` oracle:

1. **Definitions (`s2pYesWitness`, `s2pNoWitness`, `s2pSearch`, `s2pSearchUntagged`, `S2PSearch`,
   `TFNPNP`; [Fortnow][Fortnow2025], Definitions 2–3, p. 2):** For an `S₂P` verifier `(p, q, V)`,
   the search problem `s2pSearch enc p q V` is the canonical disjoint sum (`searchSum`) of
   irrefutable YES witnesses `true :: y` (`∀ z, V(a, y ++ z) = true`) and irrefutable NO witnesses
   `false :: z` (`∀ y, V(a, y ++ z) = false`). When `p = q`, evaluating `V(a, w ++ w)` distinguishes
   YES from NO witnesses in polynomial time, giving mutual `SearchReducible` equivalence with the
   untagged relation `s2pSearchUntagged`. The class `TFNPNP enc := ⋃ O ∈ NP encBits, TFNPWithOracle
   O enc` collapses via Cook–Levin to `TFNPWithOracle (encCNF '' SAT) enc`
   (`TFNPNP_eq_TFNPWithOracle_image_SAT`).
2. **`S₂P`-Search `⊆ TFNP^NP` (`S2PSearch_subset_TFNPNP`, [Fortnow][Fortnow2025], Theorem 4,
   Section 3.1, p. 2):** Totality is immediate from `IsS2PVerifier`, and checking whether a claimed
   `y` or `z` is irrefutable is a `coNP` predicate on `(a, w)`, hence decidable in
   `P^{encCNF '' SAT}`.
3. **`TFNP^NP` reduces to `S₂P`-Search (`exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP`,
   `mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible`, [Fortnow][Fortnow2025], Theorem 4,
   Section 3.2, pp. 2–3):** Given `R ∈ TFNPNP enc` verified by a polynomial-time machine `machine`
   with oracle `O ∈ NP`, we build a polynomial-time `S₂P` predicate whose first player supplies a
   candidate solution `y`, the oracle reply transcript `tr` of `machine` on `(a, y)`, and `NP`
   witnesses certifying every `true` reply, while the second player supplies a step index `j` and a
   candidate `NP` witness `w'` attempting to refute a `false` reply. Totality of `R` yields an
   irrefutable Player-1 strategy on every instance, and any irrefutable Player-1 strategy certifies
   both `oracleTranscriptYes` and `oracleTranscriptNo`, recovering a valid `y` satisfying `R a y`.
4. **Search-to-decision collapse ([Fortnow][Fortnow2025], Corollary 5, Section 4, p. 3):**
   Combining Cai's theorem `S₂P ⊆ ZPP^NP` (`S2P_subset_ZPPNP`) with relativized `P^{ZPP^A} ⊆ ZPP^A`
   (`PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle` in `Oracle.ZPPNP`) yields
   `P^{S₂P} ⊆ ZPP^NP` (`PWithOracle_subset_ZPPNP_of_mem_S2P`). For any `L ∈ Σ₂P ∩ Π₂P`, finding
   either a `Σ₂` witness for `a ∈ L` or a `Σ₂` witness for `a ∉ L` lies in `TFNP^NP`, hence reduces
   to `S₂P`-Search. Thus if search reduces to decision for `S₂P` (either via polynomial-time
   `S₂P`-oracle solvers or via `ZPP^NP` search solvers), then `Σ₂P ∩ Π₂P ⊆ ZPP^NP`
   (`SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P`,
   `SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP`).

## Main definitions

* `Cslib.Complexity.s2pYesWitness`, `Cslib.Complexity.s2pNoWitness`,
  `Cslib.Complexity.s2pSearch`, `Cslib.Complexity.s2pSearchUntagged`, `Cslib.Complexity.S2PSearch`.
* `Cslib.Complexity.TFNPNP`: `⋃ O ∈ NP encBits, TFNPWithOracle O enc`.
* `Cslib.Complexity.SolvesSearchWithZeroError`, `Cslib.Complexity.ZPPSearchWithOracle`,
  `Cslib.Complexity.ZPPSearchNP`.

## Main results

* `Cslib.Complexity.TFNPNP_eq_TFNPWithOracle_image_SAT`: Cook–Levin collapse of `TFNP^NP`.
* `Cslib.Complexity.S2PSearch_subset_TFNPNP`: every `S₂P`-Search problem lies in `TFNP^NP`
  ([Fortnow][Fortnow2025], Theorem 4, Section 3.1, p. 2).
* `Cslib.Complexity.exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP`: every `TFNP^NP` problem
  search-reduces to an `S₂P`-Search problem ([Fortnow][Fortnow2025], Theorem 4, Section 3.2,
  pp. 2–3).
* `Cslib.Complexity.mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible`: exact equivalence
  between `TFNP^NP` and `S₂P`-Search ([Fortnow][Fortnow2025], Theorem 4, pp. 2–3).
* `Cslib.Complexity.PWithOracle_subset_ZPPNP_of_mem_ZPPNP`,
  `Cslib.Complexity.PWithOracle_subset_ZPPNP_of_mem_S2P`: `P^{ZPP^NP} ⊆ ZPP^NP` and
  `P^{S₂P} ⊆ ZPP^NP`.
* `Cslib.Complexity.FPSearchWithOracle_subset_ZPPSearchWithOracle`,
  `Cslib.Complexity.searchDomain_mem_ZPPWithOracle`: `FPSearch^O ⊆ ZPPSearch^O` and domains of
  `ZPPSearch^O` relations lie in `ZPP^O`.
* `Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P`,
  `Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP`:
  if search reduces to decision for `S₂P`, then `Σ₂P ∩ Π₂P ⊆ ZPP^NP` ([Fortnow][Fortnow2025],
  Corollary 5, Section 4, p. 3).

## References

* [L. Fortnow, *Search versus Decision for `S₂P`*][Fortnow2025]
* [J.-Y. Cai, *`S₂^p ⊆ ZPP^{NP}`*][Cai2007]
* [N. Megiddo and C. H. Papadimitriou, *On total functions, existence theorems and computational
  complexity*][MegiddoPapadimitriou1991]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Part 1: `S₂P`-Search and `TFNP^NP` definitions -/

/-- An irrefutable YES witness `y` for the `S₂P` verifier `(p, q, V)` on instance `a`:
`y` has length `p(|enc a|)` and beats every NO challenge `z` of length `q(|enc a|)`. -/
@[expose] def s2pYesWitness (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (y : List Bool) : Prop :=
  y.length = p.eval (enc a).length ∧
    ∀ z : List Bool, z.length = q.eval (enc a).length → V (a, y ++ z) = true

/-- An irrefutable NO witness `z` for the `S₂P` verifier `(p, q, V)` on instance `a`:
`z` has length `q(|enc a|)` and refutes every YES claim `y` of length `p(|enc a|)`. -/
@[expose] def s2pNoWitness (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (z : List Bool) : Prop :=
  z.length = q.eval (enc a).length ∧
    ∀ y : List Bool, y.length = p.eval (enc a).length → V (a, y ++ z) = false

/-- The `S₂P`-Search relation of a verifier `(p, q, V)`: solutions are tagged via `searchSum` as
`true :: y` for an irrefutable YES witness `y` or `false :: z` for an irrefutable NO witness `z`
([Fortnow][Fortnow2025], Definition 2, p. 2). -/
@[expose] def s2pSearch (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) : α → List Bool → Prop :=
  searchSum (s2pYesWitness enc p q V) (s2pNoWitness enc p q V)

/-- Equal-length untagged `S₂P`-Search relation: output either an irrefutable YES witness `y` or an
irrefutable NO witness `z` of length `p(|enc a|)` ([Fortnow][Fortnow2025], Definition 2, p. 2). -/
@[expose] def s2pSearchUntagged (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (w : List Bool) : Prop :=
  s2pYesWitness enc p p V a w ∨ s2pNoWitness enc p p V a w

/-- The class of `S₂P`-Search problems for instance encoding `enc`: relations `s2pSearch enc p q V`
induced by polynomial-time `S₂P` verifiers `(p, q, V)` ([Fortnow][Fortnow2025], Definition 2,
p. 2). -/
@[expose] def S2PSearch (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool) (A : Set α),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsS2PVerifier enc p q V A ∧ R = s2pSearch enc p q V}

/-- The class `TFNP^NP` of total search problems verifiable in polynomial time with an `NP` oracle
on bit strings ([Fortnow][Fortnow2025], Definition 3, p. 2). -/
@[expose] def TFNPNP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  ⋃ O ∈ NP encBits, TFNPWithOracle O enc

@[simp]
theorem s2pSearch_nil {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} :
    ¬s2pSearch enc p q V a [] :=
  searchSum_nil

@[simp, scoped grind =]
theorem s2pSearch_true_cons {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α}
    {y : List Bool} : s2pSearch enc p q V a (true :: y) ↔ s2pYesWitness enc p q V a y :=
  searchSum_true_cons

@[simp, scoped grind =]
theorem s2pSearch_false_cons {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α}
    {z : List Bool} : s2pSearch enc p q V a (false :: z) ↔ s2pNoWitness enc p q V a z :=
  searchSum_false_cons

/-- Membership characterization for `TFNPNP`. -/
theorem mem_TFNPNP {R : α → List Bool → Prop} :
    R ∈ TFNPNP enc ↔ ∃ O ∈ NP encBits, R ∈ TFNPWithOracle O enc := by
  simp only [TFNPNP, Set.mem_iUnion, exists_prop]

/-- No instance can simultaneously admit both an irrefutable YES witness and an irrefutable NO
witness for the same verifier `(p, q, V)`. -/
theorem not_s2pYesWitness_and_s2pNoWitness {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {a : α} {y z : List Bool}
    (hy : s2pYesWitness enc p q V a y) (hz : s2pNoWitness enc p q V a z) : False :=
  Bool.noConfusion ((hy.2 z hz.1).symm.trans (hz.2 y hy.1))

/-- The YES-witness and NO-witness domains of any verifier are disjoint. -/
theorem disjoint_searchDomain_s2pYesWitness_s2pNoWitness (enc : α ↪ List Bool)
    (p q : Polynomial ℕ) (V : α × List Bool → Bool) :
    Disjoint (searchDomain (s2pYesWitness enc p q V)) (searchDomain (s2pNoWitness enc p q V)) :=
  Set.disjoint_left.2 fun _ ⟨_, hy⟩ ⟨_, hz⟩ => not_s2pYesWitness_and_s2pNoWitness hy hz

/-- For an `S₂P` verifier of `A`, the domain of `s2pYesWitness` is `A`. -/
theorem searchDomain_s2pYesWitness_of_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} (hS : IsS2PVerifier enc p q V A) :
    searchDomain (s2pYesWitness enc p q V) = A := by
  ext a
  refine ⟨fun ⟨y, hy⟩ => by_contra fun ha => ?_, (hS a).1⟩
  obtain ⟨z, hz⟩ := (hS a).2 ha
  exact not_s2pYesWitness_and_s2pNoWitness hy hz

/-- For an `S₂P` verifier of `A`, the domain of `s2pNoWitness` is `Aᶜ`. -/
theorem searchDomain_s2pNoWitness_of_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} (hS : IsS2PVerifier enc p q V A) :
    searchDomain (s2pNoWitness enc p q V) = Aᶜ := by
  ext a
  refine ⟨fun ⟨z, hz⟩ ha => ?_, (hS a).2⟩
  obtain ⟨y, hy⟩ := (hS a).1 ha
  exact not_s2pYesWitness_and_s2pNoWitness hy hz

/-- The `S₂P`-Search relation of an `S₂P` verifier is total. -/
theorem isTotalSearch_s2pSearch {p q : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}
    (hS : IsS2PVerifier enc p q V A) : IsTotalSearch (s2pSearch enc p q V) :=
  isTotalSearch_searchSum fun a => by
    rw [searchDomain_s2pYesWitness_of_isS2PVerifier hS,
      searchDomain_s2pNoWitness_of_isS2PVerifier hS]
    exact em _

/-- A verifier `(p, q, V)` is an `S₂P` verifier for some language `A` if and only if its search
relation `s2pSearch enc p q V` is total. -/
theorem isTotalSearch_s2pSearch_iff_exists_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    IsTotalSearch (s2pSearch enc p q V) ↔ ∃ A : Set α, IsS2PVerifier enc p q V A := by
  refine ⟨fun htot => ⟨searchDomain (s2pYesWitness enc p q V),
      fun a => ⟨fun ha => ha, fun ha => ?_⟩⟩,
    fun ⟨_, hS⟩ => isTotalSearch_s2pSearch hS⟩
  obtain ⟨w, hw⟩ := htot a
  rcases w with _ | ⟨_ | _, u⟩
  · exact hw.elim
  · exact ⟨u, hw⟩
  · exact (ha ⟨u, hw⟩).elim

/-- For an equal-length polynomial-time verifier `(p, p, V)`, tagged `s2pSearch` reduces to untagged
`s2pSearchUntagged` by testing `V (a, w ++ w)` to recover the tag bit. -/
theorem searchReducible_s2pSearch_s2pSearchUntagged {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    SearchReducible enc enc (s2pSearch enc p p V) (s2pSearchUntagged enc p V) := by
  refine ⟨id, fun x => V (x.1, x.2 ++ x.2) :: x.2, .id', by polytime, fun a ⟨w, hw⟩ => ?_,
    fun a w hw => ?_⟩
  · rcases w with _ | ⟨_ | _, u⟩
    · exact hw.elim
    · exact ⟨u, .inr hw⟩
    · exact ⟨u, .inl hw⟩
  · rcases hw with hy | hz
    · dsimp only [id] at hy ⊢
      rw [hy.2 w hy.1]
      exact hy
    · dsimp only [id] at hz ⊢
      rw [hz.2 w hz.1]
      exact hz

/-- For an equal-length verifier `(p, p, V)`, untagged `s2pSearchUntagged` reduces to tagged
`s2pSearch` by dropping the leading tag bit. -/
theorem searchReducible_s2pSearchUntagged_s2pSearch {p : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    SearchReducible enc enc (s2pSearchUntagged enc p V) (s2pSearch enc p p V) := by
  refine ⟨id, fun x => x.2.tail, .id', by fun_prop, fun a ⟨w, hw⟩ => ?_, fun a w hw => ?_⟩
  · rcases hw with hy | hz
    · exact ⟨true :: w, hy⟩
    · exact ⟨false :: w, hz⟩
  · rcases w with _ | ⟨_ | _, u⟩
    · exact hw.elim
    · exact .inr hw
    · exact .inl hw

/-- `FNP` relative to an oracle is monotone under polynomial-time reductions of the oracle. -/
theorem PolyTimeReducible.FNPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    FNPWithOracle O₁ enc ⊆ FNPWithOracle O₂ enc :=
  fun _ ⟨hbal, hP⟩ => ⟨hbal, hO.PWithOracle_subset (encProd enc encBits) hP⟩

/-- `TFNP` relative to an oracle is monotone under polynomial-time reductions of the oracle. -/
theorem PolyTimeReducible.TFNPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    TFNPWithOracle O₁ enc ⊆ TFNPWithOracle O₂ enc :=
  fun _ ⟨hFNP, htot⟩ => ⟨hO.FNPWithOracle_subset enc hFNP, htot⟩

/-- Every `TFNP` relation belongs to `TFNP^NP`. -/
theorem TFNP_subset_TFNPNP (enc : α ↪ List Bool) : TFNP enc ⊆ TFNPNP enc := by
  intro R ⟨⟨hbal, hP⟩, htot⟩
  exact mem_TFNPNP.2 ⟨encCNF '' SAT, image_SAT_mem_NP,
    ⟨hbal, P_subset_PWithOracle (encCNF '' SAT) (encProd enc encBits) hP⟩, htot⟩

/-- By Cook–Levin, `TFNP^NP` collapses to `TFNP` with the single oracle `encCNF '' SAT`. -/
theorem TFNPNP_eq_TFNPWithOracle_image_SAT (enc : α ↪ List Bool) :
    TFNPNP enc = TFNPWithOracle (encCNF '' SAT) enc := by
  refine Set.Subset.antisymm (fun R hR => ?_)
    (Set.subset_biUnion_of_mem (u := fun O => TFNPWithOracle O enc) image_SAT_mem_NP)
  obtain ⟨O, hO, hRO⟩ := mem_TFNPNP.1 hR
  obtain ⟨f, hf, hfO⟩ := CookLevin.SAT_npHard encBits O hO
  have hred : PolyTimeReducible encBits encBits O (encCNF '' SAT) :=
    ⟨fun w => encCNF (f w), hf.encoding_comp, fun w => by
      rw [hfO w]
      exact ⟨fun h => ⟨f w, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩⟩
  exact hred.TFNPWithOracle_subset enc hRO

/-! ### Part 2: `S₂P`-Search `⊆ TFNP^NP` -/

/-- Every `coNP` problem is decidable in polynomial time with oracle `encCNF '' SAT`. -/
theorem coNP_subset_PWithOracle_image_SAT (enc : α ↪ List Bool) :
    coNP enc ⊆ PWithOracle (encCNF '' SAT) enc := fun _ hL => by
  simpa only [compl_compl] using compl_mem_PWithOracle
    (PWithOracleQueries_subset_PWithOracle (NP_subset_PWithOracleQueries_image_SAT enc hL))

/-- Shared `coNP` membership lemma for universal fixed-length bit-witness relations: checking that
`w` has length `p(|a|)` and passes a polynomial-time predicate `W ((a, w), u)` for all `u` of
length `q(|a|)` lies in `coNP`. -/
private theorem searchGraph_universalBitWitness_mem_coNP {p q : Polynomial ℕ}
    {W : (α × List Bool) × List Bool → Bool}
    (hW : ComputableInPolyTime W (encProd (encProd enc encBits) encBits) encBool) :
    searchGraph (fun a w => w.length = p.eval (enc a).length ∧
        ∀ u : List Bool, u.length = q.eval (enc a).length → W ((a, w), u) = true) ∈
      coNP (encProd enc encBits) := by
  rw [mem_coNP, mem_NP]
  let Vref : (α × List Bool) × List Bool → Bool := fun x =>
    !(x.1.2.length == p.eval (enc x.1.1).length) ||
      !W ((x.1.1, x.1.2), x.2.take (q.eval (enc x.1.1).length))
  have hVref : ComputableInPolyTime Vref (encProd (encProd enc encBits) encBits) encBool := by
    have _ : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
    polytime [Vref]
  refine ⟨q, Vref, hVref, fun ⟨a, w⟩ => ?_⟩
  have hq_le : q.eval (enc a).length ≤ q.eval (encProd enc encBits (a, w)).length :=
    q.eval_mono (length_le_encProd_left enc encBits (a, w))
  simp only [Set.mem_compl_iff, mem_searchGraph, Vref, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, not_and, not_forall]
  constructor
  · intro h
    by_cases hlen : w.length = p.eval (enc a).length
    · obtain ⟨u, hu, hWu⟩ := h hlen
      refine ⟨u ++ List.replicate (q.eval (encProd enc encBits (a, w)).length - u.length) false,
        by simp only [List.length_append, List.length_replicate, hu]; omega, Or.inr ?_⟩
      rw [List.take_left' hu]
      exact Bool.eq_false_iff.2 hWu
    · exact ⟨List.replicate (q.eval (encProd enc encBits (a, w)).length) false, by simp,
        Or.inl hlen⟩
  · rintro ⟨u', hu', hlen | hWu⟩ hlen'
    · exact (hlen hlen').elim
    · refine ⟨u'.take (q.eval (enc a).length), by rw [List.length_take, hu']; omega, ?_⟩
      simp [hWu]

/-- Verifying an irrefutable YES witness `s2pYesWitness` is a `coNP` problem on instance–witness
pairs. -/
theorem searchGraph_s2pYesWitness_mem_coNP {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    searchGraph (s2pYesWitness enc p q V) ∈ coNP (encProd enc encBits) :=
  searchGraph_universalBitWitness_mem_coNP (p := p) (q := q)
    (W := fun x : (α × List Bool) × List Bool => V (x.1.1, x.1.2 ++ x.2)) (by polytime)

/-- Verifying an irrefutable NO witness `s2pNoWitness` is a `coNP` problem on instance–witness
pairs. -/
theorem searchGraph_s2pNoWitness_mem_coNP {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    searchGraph (s2pNoWitness enc p q V) ∈ coNP (encProd enc encBits) := by
  have hmem := searchGraph_universalBitWitness_mem_coNP (enc := enc) (p := q) (q := p)
    (W := fun x : (α × List Bool) × List Bool => !V (x.1.1, x.2 ++ x.1.2)) (by polytime)
  have heq : s2pNoWitness enc p q V = fun a z => z.length = q.eval (enc a).length ∧
      ∀ y : List Bool, y.length = p.eval (enc a).length → !V (a, y ++ z) = true := by
    funext a z; simp [s2pNoWitness]
  rwa [heq]

/-- The YES-witness search relation of any polynomial-time verifier belongs to
`FNPWithOracle (encCNF '' SAT)`. -/
theorem s2pYesWitness_mem_FNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    s2pYesWitness enc p q V ∈ FNPWithOracle (encCNF '' SAT) enc :=
  ⟨polyBalanced_searchGraph_iff.2 ⟨p, fun _ _ h => h.1.le⟩,
    coNP_subset_PWithOracle_image_SAT (encProd enc encBits) (searchGraph_s2pYesWitness_mem_coNP hV)⟩

/-- The NO-witness search relation of any polynomial-time verifier belongs to
`FNPWithOracle (encCNF '' SAT)`. -/
theorem s2pNoWitness_mem_FNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    s2pNoWitness enc p q V ∈ FNPWithOracle (encCNF '' SAT) enc :=
  ⟨polyBalanced_searchGraph_iff.2 ⟨q, fun _ _ h => h.1.le⟩,
    coNP_subset_PWithOracle_image_SAT (encProd enc encBits) (searchGraph_s2pNoWitness_mem_coNP hV)⟩

/-- Every `S₂P`-Search relation belongs to `TFNPWithOracle (encCNF '' SAT)`
([Fortnow][Fortnow2025], Theorem 4, Section 3.1, p. 2). -/
theorem s2pSearch_mem_TFNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {A : Set α} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (hS : IsS2PVerifier enc p q V A) :
    s2pSearch enc p q V ∈ TFNPWithOracle (encCNF '' SAT) enc :=
  ⟨searchSum_mem_FNPWithOracle (s2pYesWitness_mem_FNPWithOracle_image_SAT hV)
      (s2pNoWitness_mem_FNPWithOracle_image_SAT hV),
    isTotalSearch_s2pSearch hS⟩

/-- **`S₂P`-Search `⊆ TFNP^NP`** ([Fortnow][Fortnow2025], Theorem 4, Section 3.1, p. 2). -/
theorem S2PSearch_subset_TFNPNP (enc : α ↪ List Bool) : S2PSearch enc ⊆ TFNPNP enc := by
  rintro R ⟨p, q, V, A, hV, hS, rfl⟩
  rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
  exact s2pSearch_mem_TFNPWithOracle_image_SAT hV hS

/-! ### Part 3: `TFNP^NP` reduces to `S₂P`-Search -/

/-- The `S₂P` game verifier of Fortnow ([Fortnow][Fortnow2025], Theorem 4, Section 3.2, pp. 2–3)
reducing a `TFNP^NP` relation verified by `machine` (with `NP`-oracle verifier `V_O`) to
`S₂P`-Search.

Player 1's move `Y` (length `(2 * p + 1 + T + T * W_O)(|enc a|)`) encodes:
* a delimited candidate solution `y` (`|y| ≤ p(|enc a|)`) in the first `2 * p(|enc a|) + 1` bits,
* an oracle reply transcript `tr` of length `T₀(|encProd(a, y)|) ≤ T(|enc a|)` in the next
  `T(|enc a|)` bits, and
* `T(|enc a|)` witness rows of width `W_O(|enc a|)` certifying every `true` reply in `tr`.

Player 2's move `Z` (length `(T + W_O)(|enc a|)`) encodes:
* a step index `j` (as the count of `true` bits in the first `T(|enc a|)` bits), and
* a candidate `NP` witness `w'` (the remaining `W_O(|enc a|)` bits) attempting to refute a `false`
  reply at step `j`. -/
private noncomputable def fortnowVerifier {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ T q_O W_O : Polynomial ℕ) (V_O : List Bool × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let yLen := (2 * p + 1).eval n
  let pY := (2 * p + 1 + T + T * W_O).eval n
  let Y := x.2.take pY
  let Z := x.2.drop pY
  let y := undelimit (Y.take yLen)
  let xIn := encProd enc encBits (x.1, y)
  let tAct := T₀.eval xIn.length
  let tr := (Y.drop yLen).take tAct
  let wits := Y.drop ((2 * p + 1 + T).eval n)
  let j := (Z.take (T.eval n)).count true
  let w' := Z.drop (T.eval n)
  let cond1 := decide (y.length ≤ p.eval n) && decide (machine.replayOutput xIn tr = encBool true)
  let cond2 := (List.range tAct).all fun i =>
    !tr.getD i false ||
      ((machine.pendingQuery (machine.replayPrefix xIn tr i)).isSome &&
        V_O (machine.pendingRequest (machine.replayPrefix xIn tr i),
          (BitString.listRow (W_O.eval n) i wits).take
            (q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr i)).length)))
  let cond3 :=
    !(decide (j < tAct) && !tr.getD j false &&
      (machine.pendingQuery (machine.replayPrefix xIn tr j)).isSome) ||
      !V_O (machine.pendingRequest (machine.replayPrefix xIn tr j),
        w'.take (q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr j)).length))
  cond1 && cond2 && cond3

/-- `fortnowVerifier` is computable in polynomial time whenever `V_O` is. -/
private theorem computableInPolyTime_fortnowVerifier {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ T q_O W_O : Polynomial ℕ) {V_O : List Bool × List Bool → Bool}
    (hV_O : ComputableInPolyTime V_O (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fortnowVerifier machine enc p T₀ T q_O W_O V_O)
      (encProd enc encBits) encBool := by
  have _ : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
  let getY (x : α × List Bool) : List Bool :=
    x.2.take ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)
  let gety (x : α × List Bool) : List Bool :=
    undelimit ((getY x).take ((2 * p + 1).eval (enc x.1).length))
  let getXIn (x : α × List Bool) : List Bool := encProd enc encBits (x.1, gety x)
  let getTr (x : α × List Bool) : List Bool :=
    ((getY x).drop ((2 * p + 1).eval (enc x.1).length)).take (T₀.eval (getXIn x).length)
  let getJ (x : α × List Bool) : ℕ :=
    ((x.2.drop ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)).take
      (T.eval (enc x.1).length)).count true
  have hxIn : ComputableInPolyTime getXIn (encProd enc encBits) encBits :=
    ((fst enc encBits).prod (ComputableInPolyTime.undelimit.comp (by polytime))).encoding_comp
  have htr : ComputableInPolyTime getTr (encProd enc encBits) encBits := by polytime
  have hj : ComputableInPolyTime getJ (encProd enc encBits) encUnary := by polytime
  have hargI : ComputableInPolyTime (fun q : (α × List Bool) × ℕ => ((getXIn q.1, getTr q.1), q.2))
      (encProd (encProd enc encBits) encUnary) (encProd (encProd encBits encBits) encUnary) :=
    ((hxIn.comp (fst _ _)).prod (htr.comp (fst _ _))).prod (snd _ _)
  have hargJ : ComputableInPolyTime (fun x : α × List Bool => ((getXIn x, getTr x), getJ x))
      (encProd enc encBits) (encProd (encProd encBits encBits) encUnary) :=
    (hxIn.prod htr).prod hj
  have hcond1 : ComputableInPolyTime (fun x : α × List Bool =>
      decide ((gety x).length ≤ p.eval (enc x.1).length) &&
        decide (machine.replayOutput (getXIn x) (getTr x) = encBool true))
      (encProd enc encBits) encBool := by
    have _ := machine.computableInPolyTime_replayOutput.comp (hxIn.prod htr)
    polytime
  have hcond2 : ComputableInPolyTime (fun x : α × List Bool =>
      (List.range (T₀.eval (getXIn x).length)).all fun i =>
        !(getTr x).getD i false ||
          ((machine.pendingQuery (machine.replayPrefix (getXIn x) (getTr x) i)).isSome &&
            V_O (machine.pendingRequest (machine.replayPrefix (getXIn x) (getTr x) i),
              (BitString.listRow (W_O.eval (enc x.1).length) i
                ((getY x).drop ((2 * p + 1 + T).eval (enc x.1).length))).take
                (q_O.eval (machine.pendingRequest
                  (machine.replayPrefix (getXIn x) (getTr x) i)).length))))
      (encProd enc encBits) encBool := by
    have _ := machine.replayPrefix_isQuery_pt.comp hargI
    have hreqI := machine.replayPrefix_pendingRequest_pt.comp hargI
    have _ := hV_O.comp (hreqI.prod (by polytime : ComputableInPolyTime
      (fun q : (α × List Bool) × ℕ =>
        (BitString.listRow (W_O.eval (enc q.1.1).length) q.2
          ((getY q.1).drop ((2 * p + 1 + T).eval (enc q.1.1).length))).take
          (q_O.eval (machine.pendingRequest
            (machine.replayPrefix (getXIn q.1) (getTr q.1) q.2)).length))
      (encProd (encProd enc encBits) encUnary) encBits))
    polytime
  have hcond3 : ComputableInPolyTime (fun x : α × List Bool =>
      !(decide (getJ x < T₀.eval (getXIn x).length) && !(getTr x).getD (getJ x) false &&
        (machine.pendingQuery (machine.replayPrefix (getXIn x) (getTr x) (getJ x))).isSome) ||
        !V_O (machine.pendingRequest (machine.replayPrefix (getXIn x) (getTr x) (getJ x)),
          ((x.2.drop ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)).drop
            (T.eval (enc x.1).length)).take (q_O.eval (machine.pendingRequest
              (machine.replayPrefix (getXIn x) (getTr x) (getJ x))).length)))
      (encProd enc encBits) encBool := by
    have _ := machine.replayPrefix_isQuery_pt.comp hargJ
    have hreqJ := machine.replayPrefix_pendingRequest_pt.comp hargJ
    have _ := hV_O.comp (hreqJ.prod (by polytime : ComputableInPolyTime
      (fun x : α × List Bool =>
        ((x.2.drop ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)).drop
          (T.eval (enc x.1).length)).take
          (q_O.eval (machine.pendingRequest
            (machine.replayPrefix (getXIn x) (getTr x) (getJ x))).length))
      (encProd enc encBits) encBits))
    polytime
  exact bool_and' (bool_and' hcond1 hcond2) hcond3

/-- Uniform query-clock upper bound for `fortnowVerifier` when `y.length ≤ p(|enc a|)`. -/
private theorem fortnow_clock_le (enc : α ↪ List Bool) (p T₀ : Polynomial ℕ) (a : α)
    {y : List Bool} (hy : y.length ≤ p.eval (enc a).length) :
    T₀.eval (encProd enc encBits (a, y)).length ≤
      (T₀.comp (2 * Polynomial.X + 1 + p)).eval (enc a).length := by
  have hxIn_le : (encProd enc encBits (a, y)).length ≤
      (2 * Polynomial.X + 1 + p).eval (enc a).length := by
    simp only [encProd_apply, List.length_append, length_delimit, encBits_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  simpa only [Polynomial.eval_comp] using T₀.eval_mono hxIn_le

/-- Uniform oracle-witness upper bound for `fortnowVerifier` when `y.length ≤ p(|enc a|)`. -/
private theorem fortnow_wit_le {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ q_O : Polynomial ℕ) (a : α) {y : List Bool} (hy : y.length ≤ p.eval (enc a).length)
    (tr : List Bool) {i : ℕ}
    (hi : i < T₀.eval (encProd enc encBits (a, y)).length) :
    let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
    let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
    q_O.eval (machine.pendingRequest
      (machine.replayPrefix (encProd enc encBits (a, y)) tr i)).length ≤
      W_O.eval (enc a).length := by
  intro T W_O
  have hT_le : T₀.eval (encProd enc encBits (a, y)).length ≤ T.eval (enc a).length :=
    fortnow_clock_le enc p T₀ a hy
  have hreq := machine.length_pendingRequest_replayPrefix_le (encProd enc encBits (a, y)) tr i
  have hxIn_le :
      (encProd enc encBits (a, y)).length ≤ 2 * (enc a).length + 1 + p.eval (enc a).length := by
    enc_len
  simp only [W_O, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  exact q_O.eval_mono (by omega)

open Classical in
/-- Completeness of `fortnowVerifier`: any valid solution `y` (with `y.length ≤ p(|enc a|)`) whose
canonical `O`-oracle replay accepts yields an irrefutable Player-1 strategy `Y` beating every
Player-2 move `Z`. -/
private theorem fortnowVerifier_yes {t m : ℕ} (machine : MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {p T₀ q_O : Polynomial ℕ} {V_O : List Bool × List Bool → Bool}
    (hVer_O : ∀ q, q ∈ O ↔ ∃ w : List Bool, w.length = q_O.eval q.length ∧ V_O (q, w) = true)
    (a : α) {y : List Bool} (hy : y.length ≤ p.eval (enc a).length)
    (hout : machine.replayOutput (encProd enc encBits (a, y))
      (machine.oracleReplies (fun q => decide (q ∈ O))
        (T₀.eval (encProd enc encBits (a, y)).length) (encProd enc encBits (a, y))) =
      encBool true) :
    let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
    let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
    let pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
    let qZ : Polynomial ℕ := T + W_O
    ∃ Y : List Bool,
      s2pYesWitness enc pY qZ (fortnowVerifier machine enc p T₀ T q_O W_O V_O) a Y := by
  intro T W_O pY qZ
  let n := (enc a).length
  let xIn := encProd enc encBits (a, y)
  let tAct := T₀.eval xIn.length
  let trStar := machine.oracleReplies (fun q => decide (q ∈ O)) tAct xIn
  have htr_len : trStar.length = tAct := machine.length_oracleReplies _ _ _
  have hT_le : tAct ≤ T.eval n := fortnow_clock_le enc p T₀ a hy
  have hcanon : (xIn, trStar) ∈
      oracleTranscriptYes machine encBits O ∩ oracleTranscriptNo machine encBits O :=
    mem_oracleTranscriptYes_inter_oracleTranscriptNo.2 (by rw [htr_len]; rfl)
  let rowOf (i : Fin (T.eval n)) : List Bool :=
    if h : i.val < tAct ∧ trStar.getD i.val false = true then
      let w := Classical.choose
        ((hVer_O _).1 (mem_oracleTranscriptYes.1 hcanon.1 i.val (htr_len.symm ▸ h.1) h.2).2)
      w ++ List.replicate (W_O.eval n - w.length) false
    else List.replicate (W_O.eval n) false
  have hrow_len (i : Fin (T.eval n)) : (rowOf i).length = W_O.eval n := by
    dsimp only [rowOf]
    split_ifs with h
    · have hw := (Classical.choose_spec ((hVer_O _).1
        (mem_oracleTranscriptYes.1 hcanon.1 i.val (htr_len.symm ▸ h.1) h.2).2)).1
      have hle := fortnow_wit_le machine enc p T₀ q_O a hy trStar h.1
      rw [List.length_append, List.length_replicate, hw]; exact Nat.add_sub_of_le hle
    · simp
  let yBlock := delimit y ++ List.replicate ((2 * p + 1).eval n - (delimit y).length) false
  let trBlock := trStar ++ List.replicate (T.eval n - tAct) false
  let witsStar := (List.ofFn rowOf).flatten
  have hyBlock_len : yBlock.length = (2 * p + 1).eval n := by
    simp only [yBlock, n, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    enc_len
  have htrBlock_len : trBlock.length = T.eval n := by
    simp only [trBlock, List.length_append, List.length_replicate, htr_len]; omega
  have hwits_len : witsStar.length = T.eval n * W_O.eval n := by
    rw [List.length_flatten, List.map_ofFn]; simp [Function.comp_def, hrow_len]
  have hY_len : (yBlock ++ trBlock ++ witsStar).length = pY.eval n := by
    simp only [List.length_append, hyBlock_len, htrBlock_len, hwits_len, pY, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  refine ⟨yBlock ++ trBlock ++ witsStar, hY_len, fun Z hZ => ?_⟩
  have hy_dec : undelimit ((yBlock ++ trBlock ++ witsStar).take ((2 * p + 1).eval n)) = y := by
    rw [List.append_assoc, List.take_left' hyBlock_len, undelimit_delimit_append]
  have htr_dec :
      ((yBlock ++ trBlock ++ witsStar).drop ((2 * p + 1).eval n)).take tAct = trStar := by
    rw [List.append_assoc, List.drop_left' hyBlock_len, List.append_assoc, List.take_left' htr_len]
  have hwits_dec : (yBlock ++ trBlock ++ witsStar).drop ((2 * p + 1 + T).eval n) = witsStar := by
    have hlen2 : (yBlock ++ trBlock).length = (2 * p + 1 + T).eval n := by
      simp only [List.length_append, hyBlock_len, htrBlock_len, Polynomial.eval_add]
    exact List.drop_left' hlen2
  unfold fortnowVerifier
  dsimp only
  rw [List.take_left' hY_len, List.drop_left' hY_len, hy_dec, htr_dec, hwits_dec]
  simp only [hy, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨hout, fun i hi => ?_⟩, ?_⟩
  · by_cases hbit : trStar.getD i false = true
    · right
      have hyes := mem_oracleTranscriptYes.1 hcanon.1 i (htr_len.symm ▸ hi) hbit
      have hspec := Classical.choose_spec ((hVer_O _).1 hyes.2)
      have hspec1 : (Classical.choose ((hVer_O _).1 hyes.2)).length =
          q_O.eval (machine.pendingRequest (machine.replayPrefix xIn trStar i)).length := by
        simpa only [encBits_apply] using hspec.1
      refine ⟨hyes.1, ?_⟩
      rw [BitString.listRow_flatten_ofFn rowOf hrow_len ⟨i, hi.trans_le hT_le⟩]
      dsimp only [rowOf]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hi, hbit⟩), List.take_left' hspec1]
      exact hspec.2
    · exact Or.inl (Bool.eq_false_iff.2 hbit)
  · by_cases hcond : ((Z.take (T.eval n)).count true < tAct ∧
        trStar.getD ((Z.take (T.eval n)).count true) false = false) ∧
        (machine.pendingQuery
          (machine.replayPrefix xIn trStar ((Z.take (T.eval n)).count true))).isSome = true
    · right
      have hno := mem_oracleTranscriptNo.1 hcanon.2 _ (htr_len.symm ▸ hcond.1.1) hcond.1.2 hcond.2
      have hle := fortnow_wit_le machine enc p T₀ q_O a hy trStar hcond.1.1
      have hw'_len : (Z.drop (T.eval n)).length = W_O.eval n := by
        rw [List.length_drop, hZ]; simp only [qZ, n, Polynomial.eval_add]; omega
      exact Bool.eq_false_iff.2 fun hVO => hno ((hVer_O _).2
        ⟨(Z.drop (T.eval n)).take _,
          by rw [List.length_take, hw'_len]; exact Nat.min_eq_left hle, hVO⟩)
    · left
      exact Bool.eq_false_iff.2 fun h => hcond (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h; exact h)

open Classical in
/-- Soundness of `fortnowVerifier`: any irrefutable Player-1 strategy `Y` decodes to a solution `y`
satisfying `y.length ≤ p(|enc a|)` and accepted by `machine` on the true `O`-oracle transcript. -/
private theorem fortnowVerifier_sound {t m : ℕ} (machine : MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {p T₀ q_O : Polynomial ℕ} {V_O : List Bool × List Bool → Bool}
    (hVer_O : ∀ q, q ∈ O ↔ ∃ w : List Bool, w.length = q_O.eval q.length ∧ V_O (q, w) = true)
    (a : α) {Y : List Bool}
    (hY : s2pYesWitness enc
      (2 * p + 1 + T₀.comp (2 * Polynomial.X + 1 + p) +
        T₀.comp (2 * Polynomial.X + 1 + p) *
          q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p)))
      (T₀.comp (2 * Polynomial.X + 1 + p) +
        q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p)))
      (fortnowVerifier machine enc p T₀ (T₀.comp (2 * Polynomial.X + 1 + p)) q_O
        (q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p))) V_O) a Y) :
    let y := undelimit (Y.take ((2 * p + 1).eval (enc a).length))
    y.length ≤ p.eval (enc a).length ∧
      machine.replayOutput (encProd enc encBits (a, y))
        (machine.oracleReplies (fun q => decide (q ∈ O))
          (T₀.eval (encProd enc encBits (a, y)).length) (encProd enc encBits (a, y))) =
        encBool true := by
  intro y
  let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
  let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
  let pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
  let qZ : Polynomial ℕ := T + W_O
  let xIn := encProd enc encBits (a, y)
  let tAct := T₀.eval xIn.length
  let tr := (Y.drop ((2 * p + 1).eval (enc a).length)).take tAct
  have hY_len : Y.length = pY.eval (enc a).length := hY.1
  have hZ0 := hY.2 (List.replicate (qZ.eval (enc a).length) false) (List.length_replicate)
  unfold fortnowVerifier at hZ0
  dsimp only at hZ0
  rw [List.take_left' hY_len] at hZ0
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hZ0
  have hy_le : y.length ≤ p.eval (enc a).length := hZ0.1.1.1
  have hT_le : tAct ≤ T.eval (enc a).length := fortnow_clock_le enc p T₀ a hy_le
  have htr_len : tr.length = tAct := by
    rw [List.length_take, List.length_drop, hY_len]
    simp only [pY, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega
  have hYes : (xIn, tr) ∈ oracleTranscriptYes machine encBits O := by
    rw [mem_oracleTranscriptYes]
    intro i hi hbit
    have hiT : i < tAct := htr_len ▸ hi
    have hstep := hZ0.1.2 i hiT
    rw [hbit] at hstep
    simp only [Bool.true_eq_false, false_or] at hstep
    have hle := fortnow_wit_le machine enc p T₀ q_O a hy_le tr hiT
    refine ⟨hstep.1, (hVer_O _).2 ⟨_, ?_, hstep.2⟩⟩
    rw [List.length_take, BitString.length_listRow]
    exact Nat.min_eq_left hle
  have hNo : (xIn, tr) ∈ oracleTranscriptNo machine encBits O := by
    rw [mem_oracleTranscriptNo]
    intro j hj hbit hq hmem
    have hjT : j < tAct := htr_len ▸ hj
    obtain ⟨w, hw_len, hw_val⟩ := (hVer_O _).1 hmem
    simp only [encBits_apply] at hw_len hw_val hq
    have hle := fortnow_wit_le machine enc p T₀ q_O a hy_le tr hjT
    let jBits := List.replicate j true ++ List.replicate (T.eval (enc a).length - j) false
    let wPad := w ++ List.replicate (W_O.eval (enc a).length - w.length) false
    have hjBits_len : jBits.length = T.eval (enc a).length := by
      simp only [jBits, List.length_append, List.length_replicate]; omega
    have hwPad_len : wPad.length = W_O.eval (enc a).length := by
      rw [List.length_append, List.length_replicate, hw_len]; exact Nat.add_sub_of_le hle
    have hZ_len : (jBits ++ wPad).length = qZ.eval (enc a).length := by
      simp only [List.length_append, hjBits_len, hwPad_len, qZ, Polynomial.eval_add]
    have hZj := hY.2 (jBits ++ wPad) hZ_len
    unfold fortnowVerifier at hZj
    dsimp only at hZj
    rw [List.take_left' hY_len, List.drop_left' hY_len,
      List.take_left' hjBits_len, List.drop_left' hjBits_len] at hZj
    have hcount : jBits.count true = j := by
      simp [jBits, List.count_append, List.count_replicate]
    rw [hcount] at hZj
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hZj
    have h3 := hZj.2
    rw [List.take_left' hw_len, hw_val] at h3
    change (decide (j < tAct) && !tr.getD j false &&
        (machine.pendingQuery (machine.replayPrefix xIn tr j)).isSome) = false ∨
      true = false at h3
    simp only [hjT, decide_true, hbit, Bool.not_false, hq, Bool.and_self,
      Bool.true_eq_false, or_self] at h3
  have hcanon : tr = machine.oracleReplies (fun q => decide (q ∈ O)) tAct xIn := by
    have hc := (mem_oracleTranscriptYes_inter_oracleTranscriptNo (machine := machine)
      (enc := encBits) (A := O) (x := (xIn, tr))).1 ⟨hYes, hNo⟩
    simpa only [encBits_apply, htr_len] using hc
  exact ⟨hy_le, hcanon ▸ hZ0.1.1.2⟩

/-- **Every `TFNP^NP` relation search-reduces to an `S₂P`-Search relation**
([Fortnow][Fortnow2025], Theorem 4, Section 3.2, pp. 2–3). -/
theorem exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP {R : α → List Bool → Prop}
    (hR : R ∈ TFNPNP enc) :
    ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S := by
  classical
  obtain ⟨O, hO, hRFNP, htot⟩ := mem_TFNPNP.1 hR
  obtain ⟨q_O, V_O, hV_O, hVer_O⟩ := mem_NP.1 hO
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNPWithOracle.1 hRFNP
  obtain ⟨t, m, machine, T₀, hout⟩ := hV.exists_replayOutput
  set T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
  set W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
  set pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
  set qZ : Polynomial ℕ := T + W_O
  set Q := fortnowVerifier machine enc p T₀ T q_O W_O V_O
  have hS : IsS2PVerifier enc pY qZ Q Set.univ := fun a => ⟨fun _ => by
    obtain ⟨y, hy⟩ := htot a
    have hVtrue : V (a, y) = true := (hRV a y).1 hy
    exact fortnowVerifier_yes machine hVer_O a (hp a y hy) (hVtrue ▸ hout (a, y)),
    fun h => (h (Set.mem_univ a)).elim⟩
  have hQ_pt : ComputableInPolyTime Q (encProd enc encBits) encBool :=
    computableInPolyTime_fortnowVerifier machine enc p T₀ T q_O W_O hV_O
  have hg_pt : ComputableInPolyTime
      (fun x : α × List Bool => undelimit (x.2.tail.take ((2 * p + 1).eval (enc x.1).length)))
      (encProd enc encBits) encBits := by
    have _ : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
    exact ComputableInPolyTime.undelimit.comp (by polytime)
  refine ⟨s2pSearch enc pY qZ Q, ⟨pY, qZ, Q, Set.univ, hQ_pt, hS, rfl⟩,
    SearchReducible.of_isTotalSearch (isTotalSearch_s2pSearch hS) .id' hg_pt fun a W hW => ?_⟩
  rcases W with _ | ⟨_ | _, Y⟩
  · exact hW.elim
  · obtain ⟨Ystar, hYstar⟩ := (hS a).1 (Set.mem_univ a)
    exact (not_s2pYesWitness_and_s2pNoWitness hYstar hW).elim
  · have hsound := fortnowVerifier_sound machine hVer_O a hW
    have hVy : encBool (V (a, undelimit (Y.take ((2 * p + 1).eval (enc a).length)))) =
        encBool true :=
      (hout _).symm.trans hsound.2
    exact (hRV a _).2 (encBool.injective hVy)

/-- **Fortnow's equivalence (`S₂P`-Search `≡ TFNP^NP`)** ([Fortnow][Fortnow2025], Theorem 4,
pp. 2–3): a search problem `R` belongs to `TFNP^NP` if and only if it is verifiable in `P^SAT` with
polynomially bounded witnesses and search-reduces to an `S₂P`-Search problem. -/
theorem mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible {R : α → List Bool → Prop} :
    R ∈ TFNPNP enc ↔
      R ∈ FNPWithOracle (encCNF '' SAT) enc ∧ ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S := by
  refine ⟨fun hR => ⟨(TFNPNP_eq_TFNPWithOracle_image_SAT enc ▸ hR).1,
      exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hR⟩,
    fun ⟨hFNP, S, hS, hred⟩ => ?_⟩
  rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
  have hS_tot : IsTotalSearch S := (S2PSearch_subset_TFNPNP enc hS |> fun h =>
    (TFNPNP_eq_TFNPWithOracle_image_SAT enc ▸ h).2)
  exact ⟨hFNP, hred.isTotalSearch hS_tot⟩

/-! ### Part 4: `P^{S₂P} ⊆ ZPP^NP`, `Σ₂P ∩ Π₂P` witnesses, and Fortnow's Corollary 5 -/

/-- **`P^{ZPP^NP} ⊆ ZPP^NP`**: deterministic polynomial time with a `ZPP^NP` oracle stays in
`ZPP^NP`. -/
theorem PWithOracle_subset_ZPPNP_of_mem_ZPPNP {O : Set (List Bool)} (hO : O ∈ ZPPNP encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPPNP enc := by
  rw [ZPPNP_eq_ZPPWithOracle_image_SAT] at hO ⊢
  exact PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle hO enc

/-- **`P^{S₂P} ⊆ ZPP^NP`**: combining Cai's theorem (`S₂P ⊆ ZPP^NP`) with `P^{ZPP^NP} ⊆ ZPP^NP`
([Cai][Cai2007], [Fortnow][Fortnow2025], Corollary 5, Section 4, p. 3). -/
theorem PWithOracle_subset_ZPPNP_of_mem_S2P {O : Set (List Bool)} (hO : O ∈ S2P encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPPNP enc :=
  PWithOracle_subset_ZPPNP_of_mem_ZPPNP (S2P_subset_ZPPNP encBits hO) enc

/-- Zero-error probabilistic search solver: using random strings of length `p(|enc a|)`, every
`some (some w)` output is a valid solution of `R`, every `some none` output certifies that `a` has
no solution (`a ∉ searchDomain R`), `none` represents an abort ("don't know"), and on every
instance `a` at least half of the random strings yield a definitive (`isSome`) answer. -/
@[expose] def SolvesSearchWithZeroError (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Option (Option (List Bool))) (R : α → List Bool → Prop) : Prop :=
  ∀ a,
    (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ o, V (a, List.ofFn r) = some o →
      (∀ w, o = some w → R a w) ∧ (o = none → a ∉ searchDomain R)) ∧
    2 ^ p.eval (enc a).length ≤
      2 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length)

/-- Search problems solved with zero error in probabilistic polynomial time relative to oracle `O`,
with solver outputs `none` (abort), `some none` (certified unsolvable), and `some (some w)` (valid
solution `w`). -/
@[expose] def ZPPSearchWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (α → List Bool → Prop) :=
  {R | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option (Option (List Bool))),
    ComputableInPolyTimeWithOracle O V (encProd enc encBits)
        (encSilentOption (encSilentOption encBits)) ∧
      SolvesSearchWithZeroError enc p V R}

/-- Search problems solved with zero error in probabilistic polynomial time with an `NP` oracle. -/
@[expose] def ZPPSearchNP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  ⋃ O ∈ NP encBits, ZPPSearchWithOracle O enc

/-- Membership characterization for `ZPPSearchNP`. -/
theorem mem_ZPPSearchNP {R : α → List Bool → Prop} :
    R ∈ ZPPSearchNP enc ↔ ∃ O ∈ NP encBits, R ∈ ZPPSearchWithOracle O enc := by
  simp only [ZPPSearchNP, Set.mem_iUnion, exists_prop]

/-- **`FPSearch^O ⊆ ZPPSearch^O`**: any deterministic polynomial-time `O`-oracle search solver
succeeds with zero random bits on every instance. -/
theorem FPSearchWithOracle_subset_ZPPSearchWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    FPSearchWithOracle O enc ⊆ ZPPSearchWithOracle O enc := by
  rintro R ⟨-, f, hf, hsolve⟩
  refine ⟨0, fun x => some (f x.1),
    (hf.preprocess (fst enc encBits)).map (optionSome (encSilentOption encBits)), fun a =>
    ⟨fun _ o ho => Option.some.inj ho ▸ hsolve a, by simp [acceptCount]⟩⟩

/-- Pulling back a single correct search answer along a search reduction `(f, g)`. -/
private theorem solvesSearch_map_of_reduction {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    {f : α → β} {g : α × List Bool → List Bool} {a : α} {o : Option (List Bool)}
    (hdom : a ∈ searchDomain R → f a ∈ searchDomain S)
    (hsol : ∀ w, S (f a) w → R a (g (a, w)))
    (hok : (∀ w, o = some w → S (f a) w) ∧ (o = none → f a ∉ searchDomain S)) :
    (∀ w, o.map (fun v => g (a, v)) = some w → R a w) ∧
      (o.map (fun v => g (a, v)) = none → a ∉ searchDomain R) := by
  cases o with
  | none => exact ⟨fun _ hw => (by cases hw), fun _ ha => hok.2 rfl (hdom ha)⟩
  | some v => exact ⟨fun _ hw => Option.some.inj hw ▸ hsol v (hok.1 v rfl), fun h => (by cases h)⟩

/-- `ZPPSearchWithOracle O` is closed backwards under polynomial-time search reductions. -/
theorem SearchReducible.mem_ZPPSearchWithOracle {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    (hred : SearchReducible encA encB R S) (hS : S ∈ ZPPSearchWithOracle O encB) :
    R ∈ ZPPSearchWithOracle O encA := by
  rcases hred with ⟨f, g, hf, hg, hdom, hsol⟩
  rcases hS with ⟨p, V, hV, hsolve⟩
  obtain ⟨P₁, hP₁⟩ := hf.exists_polynomial_eval_length_le p
  have hprep : ComputableInPolyTime
      (fun x : α × List Bool => (f x.1, x.2.take (p.eval (encB (f x.1)).length)))
      (encProd encA encBits) (encProd encB encBits) := by
    have _ : ComputableInPolyTime (fun b : β => (encB b).length) encB encUnary :=
      encoding_length encB
    polytime
  refine ⟨P₁, fun x =>
      (V (f x.1, x.2.take (p.eval (encB (f x.1)).length))).map
        (Option.map fun w => g (x.1, w)),
    (hV.preprocess hprep).map_with
      (g := fun x o => o.map (Option.map fun w => g (x.1, w))) (by polytime), fun a => ?_⟩
  have hlen : p.eval (encB (f a)).length ≤ P₁.eval (encA a).length := hP₁ a
  constructor
  · intro r o ho
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨u, hu⟩ : ∃ u : Fin (p.eval (encB (f a)).length) → Bool,
        List.ofFn u = (List.ofFn r).take (p.eval (encB (f a)).length) :=
      ⟨fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩,
        List.ext_getElem (by simp [hlen]) (by simp)⟩
    exact solvesSearch_map_of_reduction (hdom a) (hsol a)
      ((hsolve (f a)).1 u o' (by simpa only [hu] using ho'))
  · simpa only [Nat.one_mul, acceptCount, Option.isSome_map] using
      BitString.mul_two_pow_le_mul_card_filter_take (c := 1) (d := 2) hlen
        (fun w => (V (f a, w)).isSome = true)
        (by simpa only [Nat.one_mul, acceptCount] using (hsolve (f a)).2)

/-- `ZPPSearchNP` is closed backwards under polynomial-time search reductions. -/
theorem SearchReducible.mem_ZPPSearchNP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    (hred : SearchReducible encA encB R S) (hS : S ∈ ZPPSearchNP encB) :
    R ∈ ZPPSearchNP encA := by
  obtain ⟨O, hO, hSO⟩ := Cslib.Complexity.mem_ZPPSearchNP.1 hS
  exact Cslib.Complexity.mem_ZPPSearchNP.2 ⟨O, hO, hred.mem_ZPPSearchWithOracle hSO⟩

/-- **`S₂P`-Search `⊆ ZPPSearch^NP` iff `TFNP^NP ⊆ ZPPSearch^NP`** ([Fortnow][Fortnow2025],
Theorem 4, pp. 2–3). -/
theorem S2PSearch_subset_ZPPSearchNP_iff_TFNPNP_subset_ZPPSearchNP (enc : α ↪ List Bool) :
    S2PSearch enc ⊆ ZPPSearchNP enc ↔ TFNPNP enc ⊆ ZPPSearchNP enc :=
  ⟨fun h _ hR =>
      let ⟨_, hS, hred⟩ := exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hR
      hred.mem_ZPPSearchNP (h hS),
    (S2PSearch_subset_TFNPNP enc).trans⟩

/-- Every language in `Σ₂P ∩ Π₂P` induces a total disjoint-witness search problem in
`TFNPWithOracle (encCNF '' SAT)` (hence in `TFNP^NP`) ([Fortnow][Fortnow2025], Corollary 5,
Section 4, p. 3). -/
theorem exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two {L : Set α}
    (hL : L ∈ SigmaP 2 enc ∩ PiP 2 enc) :
    ∃ R₁ R₂ : α → List Bool → Prop,
      searchDomain R₁ = L ∧ searchDomain R₂ = Lᶜ ∧
        searchSum R₁ R₂ ∈ TFNPNP enc := by
  obtain ⟨ps₁, V₁, hlen₁, hV₁, hA₁⟩ := hL.1
  obtain ⟨ps₂, V₂, hlen₂, hV₂, hA₂⟩ := compl_mem_SigmaP_iff.2 hL.2
  rcases ps₁ with _ | ⟨p₁, _ | ⟨q₁, _ | _⟩⟩ <;> simp at hlen₁
  rcases ps₂ with _ | ⟨p₂, _ | ⟨q₂, _ | _⟩⟩ <;> simp at hlen₂
  refine ⟨s2pYesWitness enc p₁ q₁ V₁, s2pYesWitness enc p₂ q₂ V₂, ?_, ?_, ?_⟩
  · ext a
    simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
      (hA₁ a).symm
  · ext a
    simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
      (hA₂ a).symm
  · rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
    refine ⟨searchSum_mem_FNPWithOracle (s2pYesWitness_mem_FNPWithOracle_image_SAT hV₁)
        (s2pYesWitness_mem_FNPWithOracle_image_SAT hV₂), isTotalSearch_searchSum fun a => ?_⟩
    by_cases ha : a ∈ L
    · left
      simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
        alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
        (hA₁ a).1 ha
    · right
      simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
        alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
        (hA₂ a).1 ha

/-- **Domains of `ZPPSearch^O` relations are in `ZPP^O`**: map `some (some w)` to `some true`,
`some none` to `some false`, and `none` to `none`. -/
theorem searchDomain_mem_ZPPWithOracle {O : Set (List Bool)} {R : α → List Bool → Prop}
    (hR : R ∈ ZPPSearchWithOracle O enc) : searchDomain R ∈ ZPPWithOracle O enc := by
  obtain ⟨p, V, hV, hsolve⟩ := hR
  refine ⟨p, fun x => (V x).map Option.isSome,
    hV.map (g := Option.map Option.isSome) (by fun_prop), fun a => ⟨fun r b hb => ?_, ?_⟩⟩
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hb
    have hok := (hsolve a).1 r o ho
    cases o with
    | none => exact iff_of_false Bool.false_ne_true (hok.2 rfl)
    | some w => exact iff_of_true rfl ⟨w, hok.1 w rfl⟩
  · simpa only [acceptCount, Option.isSome_map] using (hsolve a).2

/-- A zero-error `ZPP^O` search solver for a disjoint sum `searchSum R₁ R₂` with disjoint domains
decides `searchDomain R₁` in `ZPP^O`. -/
theorem searchDomain_mem_ZPPWithOracle_of_searchSum_mem_ZPPSearchWithOracle
    {O : Set (List Bool)} {R₁ R₂ : α → List Bool → Prop}
    (hRS : searchSum R₁ R₂ ∈ ZPPSearchWithOracle O enc)
    (hdisj : Disjoint (searchDomain R₁) (searchDomain R₂)) :
    searchDomain R₁ ∈ ZPPWithOracle O enc := by
  obtain ⟨p, V, hV, hsolve⟩ := hRS
  refine ⟨p, fun x => (V x).map (fun o => (o.getD []).headD false),
    hV.map (by polytime : ComputableInPolyTime (fun o : Option (Option (List Bool)) =>
      o.map (fun o' => (o'.getD []).headD false))
      (encSilentOption (encSilentOption encBits)) (encSilentOption encBool)),
    fun a => ⟨fun r b hb => ?_, ?_⟩⟩
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (mem_searchDomain_iff_headD_of_searchSum ((hsolve a).1 r o ho) hdisj).symm
  · simpa only [acceptCount, Option.isSome_map] using (hsolve a).2

/-- **Fortnow's Corollary 5 (`S₂P`-Search reduces to `S₂P` decision `⇒ Σ₂P ∩ Π₂P ⊆ ZPP^NP`)**
([Fortnow][Fortnow2025], Corollary 5, Section 4, p. 3): if every `S₂P`-Search problem is solved in
polynomial time with an `S₂P` decision oracle, then `Σ₂P ∩ Π₂P ⊆ ZPP^NP`. -/
theorem SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P
    (hred : ∀ S ∈ S2PSearch enc, ∃ O ∈ S2P encBits, ∃ f : α → Option (List Bool),
      ComputableInPolyTimeWithOracle O f enc (encSilentOption encBits) ∧ SolvesSearch S f) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc := by
  intro L hL
  obtain ⟨R₁, R₂, hR₁, hR₂, hRS⟩ := exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two hL
  obtain ⟨S, hS, f, g, hf, hg, hdom, hsol⟩ :=
    exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hRS
  obtain ⟨O, hO, s, hs, hsolve⟩ := hred S hS
  have hsolve' : SolvesSearch (searchSum R₁ R₂) fun a => (s (f a)).map fun w => g (a, w) :=
    fun a => solvesSearch_map_of_reduction (hdom a) (hsol a) (hsolve (f a))
  have hLO : L ∈ PWithOracle O enc := by
    rw [← hR₁]
    refine ⟨fun a => (((s (f a)).map (fun w => g (a, w))).getD []).headD false,
      (hs.preprocess hf).map_with
        (g := fun a o => ((o.map (fun w => g (a, w))).getD []).headD false) (by polytime),
      hsolve'.mem_searchDomain_iff_headD (hR₁ ▸ hR₂ ▸ disjoint_compl_right)⟩
  exact PWithOracle_subset_ZPPNP_of_mem_S2P hO enc hLO

/-- **Fortnow's Corollary 5 (`S₂P`-Search `⊆ ZPPSearch^NP ⇒ Σ₂P ∩ Π₂P ⊆ ZPP^NP`)**
([Fortnow][Fortnow2025], Corollary 5, Section 4, p. 3). -/
theorem SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP
    (h : S2PSearch enc ⊆ ZPPSearchNP enc) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc := by
  intro L hL
  obtain ⟨R₁, R₂, hR₁, hR₂, hRS⟩ := exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two hL
  obtain ⟨O, hO, hRSO⟩ :=
    mem_ZPPSearchNP.1 ((S2PSearch_subset_ZPPSearchNP_iff_TFNPNP_subset_ZPPSearchNP enc).1 h hRS)
  exact mem_ZPPNP.2 ⟨O, hO,
    hR₁ ▸ searchDomain_mem_ZPPWithOracle_of_searchSum_mem_ZPPSearchWithOracle hRSO
      (hR₁ ▸ hR₂ ▸ disjoint_compl_right)⟩

/-! ### Non-vacuity and boundary witnesses -/

/-- Concrete equal-length `S₂P` game on bit strings: Player 1 matches `x.headD false = true`,
Player 2 matches `x.headD false = false`. -/
private def headBitGame (p : List Bool × List Bool) : Bool :=
  (p.1.headD false && p.2.getD 0 false) || (!p.1.headD false && !p.2.getD 1 false)

-- Positive YES/NO witnesses, negative non-witnesses, `S2PSearch` / `TFNPNP` / `ZPPSearchNP`
-- membership for `headBitGame` (exercising `some (some w)` and `none` at exact probability
-- `1 / 2`), plus a partial-relation positive witness (exercising `some none` on an unsolvable
-- input and `searchDomain_mem_ZPPWithOracle`) and negative witnesses rejecting both an RP-style
-- always-`none`-on-unsolvable solver and a false-`some none` solver.
private example :
    let Rpart : List Bool → List Bool → Prop := fun a w => a.headD false = true ∧ w = [true]
    let Vpart : List Bool × List Bool → Option (Option (List Bool)) :=
      fun x => if x.2.headD false then some (if x.1.headD false then some [true] else none)
        else none
    s2pSearch encBits 1 1 headBitGame [true, false] [true, true] ∧
    s2pSearch encBits 1 1 headBitGame [false, true] [false, true] ∧
    ¬s2pSearch encBits 1 1 headBitGame [true, false] [false, true] ∧
    ¬s2pSearch encBits 1 1 headBitGame [true, false] [true, false] ∧
    s2pSearch encBits 1 1 headBitGame ∈ S2PSearch encBits ∧
    s2pSearch encBits 1 1 headBitGame ∈ TFNPNP encBits ∧
    s2pSearch encBits 1 1 headBitGame ∈ ZPPSearchNP encBits ∧
    Vpart ([false], [true]) = some none ∧
    [false] ∉ searchDomain Rpart ∧
    Rpart ∈ ZPPSearchWithOracle ∅ encBits ∧
    searchDomain Rpart ∈ ZPPWithOracle ∅ encBits ∧
    (∀ p : Polynomial ℕ,
      ¬SolvesSearchWithZeroError encBits p
        (fun x => if x.1.headD false then some (some [true]) else none) Rpart) ∧
    (∀ p : Polynomial ℕ, ¬SolvesSearchWithZeroError encBits p (fun _ => some none) Rpart) := by
  intro Rpart Vpart
  have hpt : ComputableInPolyTime headBitGame (encProd encBits encBits) encBool := by
    polytime [headBitGame]
  have hS : IsS2PVerifier encBits 1 1 headBitGame {x | x.headD false = true} := fun x =>
    ⟨fun hx => ⟨[true], by simp, fun z hz => by
        simp only [Polynomial.eval_one] at hz
        rcases z with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]⟩,
      fun hx => ⟨[true], by simp, fun y hy => by
        simp only [Polynomial.eval_one] at hy
        rcases y with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]⟩⟩
  have hmem : s2pSearch encBits 1 1 headBitGame ∈ S2PSearch encBits :=
    ⟨1, 1, headBitGame, {x | x.headD false = true}, hpt, hS, rfl⟩
  have hyes : s2pSearch encBits 1 1 headBitGame [true, false] [true, true] := by
    refine ⟨by simp, fun z hz => ?_⟩
    simp only [Polynomial.eval_one] at hz
    rcases z with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]
  have hno : s2pSearch encBits 1 1 headBitGame [false, true] [false, true] := by
    refine ⟨by simp, fun y hy => ?_⟩
    simp only [Polynomial.eval_one] at hy
    rcases y with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]
  have hbad1 : ¬s2pSearch encBits 1 1 headBitGame [true, false] [false, true] :=
    fun h => by have := h.2 [true] (by simp); simp [headBitGame] at this
  have hbad2 : ¬s2pSearch encBits 1 1 headBitGame [true, false] [true, false] :=
    fun h => by have := h.2 [true] (by simp); simp [headBitGame] at this
  have hhalf (f : List Bool → Option (List Bool)) (a : List Bool) :
      2 ^ (1 : Polynomial ℕ).eval (encBits a).length ≤
        2 * acceptCount (fun x => (if x.2.headD false then some (f x.1) else none).isSome)
          a ((1 : Polynomial ℕ).eval (encBits a).length) := by
    rw [Polynomial.eval_one]
    simp only [pow_one, acceptCount]
    have hEq : (univ.filter fun r : Fin 1 → Bool =>
        (if (List.ofFn r).headD false then some (f a) else none).isSome = true) =
        {fun _ => true} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton, List.ofFn_succ, List.ofFn_zero,
        List.headD_cons]
      cases hr : r 0 <;> simp [funext_iff, Fin.forall_fin_one, hr]
    rw [hEq, card_singleton]
  have hzpp : s2pSearch encBits 1 1 headBitGame ∈ ZPPSearchNP encBits := by
    refine mem_ZPPSearchNP.2 ⟨encCNF '' SAT, image_SAT_mem_NP, 1,
      fun x => if x.2.headD false then some (some [x.1.headD false, true]) else none,
      ComputableInPolyTime.computableInPolyTimeWithOracle (by polytime) _, fun a => ⟨?_, ?_⟩⟩
    · intro r o ho
      dsimp only at ho
      split_ifs at ho with hr
      cases ho
      refine ⟨fun w hw => ?_, fun h => by cases h⟩
      cases hw
      cases ha : a.headD false
      · refine ⟨by simp, fun y hy => ?_⟩
        simp only [Polynomial.eval_one] at hy
        rcases y with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]
      · refine ⟨by simp, fun z hz => ?_⟩
        simp only [Polynomial.eval_one] at hz
        rcases z with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]
    · exact hhalf (fun a => some [a.headD false, true]) a
  have hpart : Rpart ∈ ZPPSearchWithOracle ∅ encBits := by
    refine ⟨1, Vpart,
      ComputableInPolyTime.computableInPolyTimeWithOracle (by polytime [Vpart]) _,
      fun a => ⟨?_, ?_⟩⟩
    · intro r o ho
      dsimp only [Vpart] at ho
      split_ifs at ho with hr ha
      · cases ho
        exact ⟨fun w hw => Option.some.inj hw ▸ ⟨ha, rfl⟩, fun h => (by cases h)⟩
      · cases ho
        exact ⟨fun _ hw => (by cases hw), fun _ ⟨_, hR⟩ => ha hR.1⟩
    · exact hhalf (fun a => if a.headD false then some [true] else none) a
  have hnot_rp : ∀ p : Polynomial ℕ,
      ¬SolvesSearchWithZeroError encBits p
        (fun x => if x.1.headD false then some (some [true]) else none) Rpart := by
    intro p h
    have hle := (h [false]).2
    simp only [acceptCount, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none, Finset.filter_false, card_empty, mul_zero, Nat.le_zero] at hle
    exact pow_ne_zero _ two_ne_zero hle
  have hnot_false_none : ∀ p : Polynomial ℕ,
      ¬SolvesSearchWithZeroError encBits p (fun _ => some none) Rpart := fun _ h =>
    ((h [true]).1 (fun _ => false) none rfl).2 rfl ⟨[true], rfl, rfl⟩
  exact ⟨hyes, hno, hbad1, hbad2, hmem, S2PSearch_subset_TFNPNP encBits hmem, hzpp, rfl,
    fun ⟨_, h⟩ => Bool.false_ne_true h.1, hpart, searchDomain_mem_ZPPWithOracle hpart,
    hnot_rp, hnot_false_none⟩

end Cslib.Complexity
