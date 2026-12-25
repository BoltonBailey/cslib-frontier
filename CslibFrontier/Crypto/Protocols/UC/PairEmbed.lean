/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Pairwise lifting of two-party UC protocols and ideal functionalities

This module lifts any two-party UC protocol (`Protocol 2`) or ideal functionality
(`IdealFunctionality 2`) into an `n`-party setting on two distinct parties `p0 p1 : Fin n`
(`hne : p0 ≠ p1`), leaving every remaining party `i ∉ {p0, p1}` completely inert (`pure none`
without reading or mutating the embedded two-party state).

The lifting acts on party identities via the injective embedding `pairEmb p0 p1 hne : Fin 2 ↪ Fin n`
and restricts static corruption sets `C : Finset (Fin n)` to `pairCorrupt p0 p1 hne C : Finset
(Fin 2)`. Honest-party state isolation and per-activation call budgets (`Protocol.PolyBounded`) are
preserved verbatim. UC security (`EmulatesDummyWithin`, `EmulatesWithin`, `RealizesWithin`,
`Emulates`, and `Realizes`) lifts through the dummy-adversary equivalence: any `n`-party environment
restricts to a `2`-party environment with the same call budget, and any two-party dummy simulator
lifts to an `n`-party dummy simulator with the same call budget and exact execution equality.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pairEmb`, `Cslib.Crypto.Protocols.UC.pairIndex`,
  `Cslib.Crypto.Protocols.UC.pairCorrupt`: injective party embedding `Fin 2 ↪ Fin n`, its partial
  inverse on `Fin n`, and corruption-set restriction.
* `Cslib.Crypto.Protocols.UC.pairList`, `Cslib.Crypto.Protocols.UC.pairCount`,
  `Cslib.Crypto.Protocols.UC.pairAt`, `Cslib.Crypto.Protocols.UC.pair0`,
  `Cslib.Crypto.Protocols.UC.pair1`, `Cslib.Crypto.Protocols.UC.orderedPair`,
  `Cslib.Crypto.Protocols.UC.findPair`, `Cslib.Crypto.Protocols.UC.pairRoleOf`: canonical
  indexing of unordered pairs `{p₀, p₁}` (`p₀ < p₁`) in `Fin n`.
* `Cslib.Crypto.Protocols.UC.Protocol.embedPair`: lift a two-party `Protocol` onto `(p0, p1)`.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.embedPair`: lift a two-party `IdealFunctionality`
  onto `(p0, p1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.pairEmb_of_pairIndex_eq_some`,
  `Cslib.Crypto.Protocols.UC.pair0_lt_pair1`, `Cslib.Crypto.Protocols.UC.pairEmb_findPair_self`,
  `Cslib.Crypto.Protocols.UC.pairEmb_findPair_other`, `Cslib.Crypto.Protocols.UC.findPair_comm`,
  `Cslib.Crypto.Protocols.UC.findPair_right_inj`, `Cslib.Crypto.Protocols.UC.findPair_of_pairEmb`,
  `Cslib.Crypto.Protocols.UC.pairIndex_findPair_self`: partial-inverse recovery and
  unordered-pair indexing soundness and symmetry laws.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.toProtocol_embedPair`: `embedPair` commutes with
  `IdealFunctionality.toProtocol`.
* `Cslib.Crypto.Protocols.UC.Protocol.embedPair_handle_inl_of_ne`: inert parties (`i ≠ p0`,
  `i ≠ p1`) return `pure none` without modifying state.
* `Cslib.Crypto.Protocols.UC.Protocol.PolyBounded.embedPair`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.embedPair_polyBounded`: exact budget preservation.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.RealizesWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.Emulates.embedPair`,
  `Cslib.Crypto.Protocols.UC.Realizes.embedPair`,
  `Cslib.Crypto.Protocols.UC.exists_embedPair_dummy_of_pointwise`,
  `Cslib.Crypto.Protocols.UC.exists_embedPair_dummy_of_pointwise_unbounded`,
  `Cslib.Crypto.Protocols.UC.eval_exec_embedPair_eq`: lifting of concrete and
  asymptotic UC emulation, realization, and exact execution equivalence.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness in this library's call-bounded static-corruption port model. The pairwise lifting
  combinator is original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Party index embedding and corruption restriction -/

/-- Injective embedding of two party roles `0, 1 : Fin 2` onto distinct parties `p0, p1 : Fin n`. -/
@[expose] def pairEmb {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) : Fin 2 ↪ Fin n where
  toFun j := if j = 0 then p0 else p1
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [hne.symm]

/-- Partial inverse of `pairEmb p0 p1 hne`: maps `p0` to `some 0`, `p1` to `some 1`, and every
other party to `none`. -/
@[expose] def pairIndex {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (i : Fin n) : Option (Fin 2) :=
  if i = pairEmb p0 p1 hne 0 then some 0
  else if i = pairEmb p0 p1 hne 1 then some 1
  else none

/-- Restrict an `n`-party static corruption set `C` to the embedded pair `{p0, p1}`. -/
@[expose] def pairCorrupt {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (C : Finset (Fin n)) :
    Finset (Fin 2) :=
  Finset.univ.filter fun j : Fin 2 => pairEmb p0 p1 hne j ∈ C

@[simp, scoped grind =]
theorem pairEmb_zero {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairEmb p0 p1 hne 0 = p0 := rfl

@[simp, scoped grind =]
theorem pairEmb_one {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairEmb p0 p1 hne 1 = p1 := rfl

@[simp, scoped grind =]
theorem mem_pairCorrupt {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (C : Finset (Fin n))
    (j : Fin 2) : j ∈ pairCorrupt p0 p1 hne C ↔ pairEmb p0 p1 hne j ∈ C := by
  simp only [pairCorrupt, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, scoped grind =]
theorem pairIndex_pairEmb {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (j : Fin 2) :
    pairIndex p0 p1 hne (pairEmb p0 p1 hne j) = some j := by
  fin_cases j <;> simp [pairIndex, hne.symm]

@[simp, scoped grind =]
theorem pairIndex_p0 {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairIndex p0 p1 hne p0 = some 0 :=
  pairIndex_pairEmb p0 p1 hne 0

@[simp, scoped grind =]
theorem pairIndex_p1 {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairIndex p0 p1 hne p1 = some 1 :=
  pairIndex_pairEmb p0 p1 hne 1

@[scoped grind =]
theorem pairIndex_of_ne {n : ℕ} {p0 p1 i : Fin n} (hne : p0 ≠ p1) (h0 : i ≠ p0) (h1 : i ≠ p1) :
    pairIndex p0 p1 hne i = none := by
  simp [pairIndex, h0, h1]

/-- Partial-inverse recovery: if `pairIndex p0 p1 hne i = some j`, then `pairEmb p0 p1 hne j = i`.
-/
@[scoped grind →]
theorem pairEmb_of_pairIndex_eq_some {n : ℕ} {p0 p1 i : Fin n} {hne : p0 ≠ p1} {j : Fin 2}
    (h : pairIndex p0 p1 hne i = some j) : pairEmb p0 p1 hne j = i := by
  dsimp only [pairIndex] at h
  split_ifs at h <;> cases h <;> grind

/-! ### Unordered-pair indexing over `Fin n` -/

/-- Canonical duplicate-free list of all strictly ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
@[expose] def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Number of unordered pairs of distinct parties among `n` parties. -/
@[expose] def pairCount (n : ℕ) : ℕ := (pairList n).length

/-- The strictly ordered pair `(p₀, p₁)` at session index `e : Fin (pairCount n)`. -/
@[expose] def pairAt {n : ℕ} (e : Fin (pairCount n)) : Fin n × Fin n :=
  (pairList n)[e.val]'e.isLt

/-- First (smaller) endpoint of pairwise session `e`. -/
@[expose] def pair0 {n : ℕ} (e : Fin (pairCount n)) : Fin n := (pairAt e).1

/-- Second (larger) endpoint of pairwise session `e`. -/
@[expose] def pair1 {n : ℕ} (e : Fin (pairCount n)) : Fin n := (pairAt e).2

/-- Membership in `pairList n` is equivalent to `p.1 < p.2`. -/
@[scoped grind =]
theorem mem_pairList_iff {n : ℕ} (p : Fin n × Fin n) : p ∈ pairList n ↔ p.1 < p.2 := by
  simp only [pairList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, hij, h⟩ => h ▸ hij, fun h => ⟨p.1, p.2, h, Prod.mk.eta⟩⟩

/-- `pairList n` has no duplicate pairs. -/
theorem pairList_nodup (n : ℕ) : (pairList n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ =>
      ((List.nodup_finRange n).filter _).map fun _ _ h => (Prod.mk.inj h).2,
    (List.nodup_finRange n).imp_of_mem fun _ _ hij x hxi hxj => ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hxi hxj
  rcases hxi with ⟨_, _, rfl⟩
  rcases hxj with ⟨_, _, h⟩
  exact hij (Prod.mk.inj h).1.symm

/-- Every pairwise session `e` has `pair0 e < pair1 e`. -/
theorem pair0_lt_pair1 {n : ℕ} (e : Fin (pairCount n)) : pair0 e < pair1 e :=
  (mem_pairList_iff (pairAt e)).mp (List.getElem_mem e.isLt)

scoped grind_pattern pair0_lt_pair1 => pair0 e
scoped grind_pattern pair0_lt_pair1 => pair1 e

/-- Every pairwise session `e` connects two distinct parties (`pair0 e ≠ pair1 e`). -/
theorem pair0_ne_pair1 {n : ℕ} (e : Fin (pairCount n)) : pair0 e ≠ pair1 e :=
  ne_of_lt (pair0_lt_pair1 e)

/-- Distinct session indices name distinct ordered pairs. -/
theorem pairAt_injective {n : ℕ} : Function.Injective (@pairAt n) := fun _ _ h =>
  (List.nodup_iff_injective_getElem.mp (pairList_nodup n)) h

/-- Canonical ordered pair `(min i j, max i j)` for two distinct parties `i ≠ j`. -/
@[expose] def orderedPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i, j) else (j, i)

/-- Ordered pairs of distinct parties belong to `pairList n`. -/
theorem orderedPair_mem_pairList {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    orderedPair i j ∈ pairList n := by
  rw [mem_pairList_iff, orderedPair]
  split_ifs <;> dsimp only <;> omega

/-- Unique pairwise session index connecting two distinct parties `i ≠ j`. -/
@[expose] def findPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) : Fin (pairCount n) :=
  ⟨(pairList n).idxOf (orderedPair i j),
    List.idxOf_lt_length_of_mem (orderedPair_mem_pairList hne)⟩

/-- Two-party role (`0` or `1`) played by `i` in the pairwise session between `i` and `j`. -/
@[expose] def pairRoleOf {n : ℕ} (i j : Fin n) : Fin 2 :=
  if i < j then 0 else 1

/-- `pairAt (findPair i j hne)` recovers `orderedPair i j`. -/
@[simp, scoped grind =]
theorem pairAt_findPair {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairAt (findPair i j hne) = orderedPair i j :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (orderedPair_mem_pairList hne))

/-- Swapping the two distinct parties selects the same pairwise session. -/
@[scoped grind =]
theorem findPair_comm {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    findPair j i hne.symm = findPair i j hne := by
  apply pairAt_injective
  simp only [pairAt_findPair, orderedPair]
  split_ifs <;> first | rfl | omega

/-- Fixing the first endpoint, `findPair i j` is injective in `j`. -/
theorem findPair_right_inj {n : ℕ} {i j₁ j₂ : Fin n} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂)
    (heq : findPair i j₁ h₁ = findPair i j₂ h₂) : j₁ = j₂ := by
  have hat := congrArg pairAt heq
  simp only [pairAt_findPair, orderedPair] at hat
  split_ifs at hat with a b
  · exact (Prod.mk.inj hat).2
  · exact absurd (Prod.mk.inj hat).1 h₂
  · exact absurd (Prod.mk.inj hat).1.symm h₁
  · exact (Prod.mk.inj hat).1

/-- Swapping `i` and `j` flips `pairRoleOf`. -/
@[scoped grind =]
theorem pairRoleOf_comm {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairRoleOf j i = 1 - pairRoleOf i j := by
  dsimp only [pairRoleOf]
  split_ifs <;> first | decide | omega

/-- `pairRoleOf i j = 0` when `i < j`. -/
theorem pairRoleOf_of_lt {n : ℕ} {i j : Fin n} (h : i < j) : pairRoleOf i j = 0 := by
  simp [pairRoleOf, h]

/-- `pairRoleOf i j = 1` when `j < i`. -/
theorem pairRoleOf_of_gt {n : ℕ} {i j : Fin n} (h : j < i) : pairRoleOf i j = 1 := by
  simp [pairRoleOf, not_lt.mpr (le_of_lt h)]

/-- `pairEmb` on `findPair i j hne` maps `pairRoleOf i j` to `i`. -/
theorem pairEmb_findPair_self {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    let e := findPair i j hne
    pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pairRoleOf i j) = i := by
  intro e
  have hat : pairAt e = orderedPair i j := pairAt_findPair hne
  dsimp only [pairRoleOf]
  split_ifs with h
  · exact (congrArg Prod.fst hat).trans (congrArg Prod.fst (ite_eq_left h))
  · exact (congrArg Prod.snd hat).trans (congrArg Prod.snd (ite_eq_right h))

/-- `pairEmb` on `findPair i j hne` maps `1 - pairRoleOf i j` to `j`. -/
theorem pairEmb_findPair_other {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    let e := findPair i j hne
    pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - pairRoleOf i j) = j := by
  simpa only [findPair_comm hne, pairRoleOf_comm hne] using pairEmb_findPair_self hne.symm

/-- `pairIndex` on `findPair i j hne` maps `i` to `some (pairRoleOf i j)`. -/
@[scoped grind =]
theorem pairIndex_findPair_self {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairIndex (pair0 (findPair i j hne)) (pair1 (findPair i j hne))
      (pair0_ne_pair1 (findPair i j hne)) i = some (pairRoleOf i j) := by
  simpa only [pairEmb_findPair_self hne] using
    pairIndex_pairEmb (pair0 (findPair i j hne)) (pair1 (findPair i j hne))
      (pair0_ne_pair1 (findPair i j hne)) (pairRoleOf i j)

/-- Recovering `e` from its endpoints `(pair0 e, pair1 e)`. -/
@[simp, scoped grind =]
theorem findPair_pair0_pair1 {n : ℕ} (e : Fin (pairCount n)) :
    findPair (pair0 e) (pair1 e) (pair0_ne_pair1 e) = e := by
  apply pairAt_injective
  rw [pairAt_findPair, orderedPair, ite_eq_left (pair0_lt_pair1 e)]
  rfl

/-- Recovering `(e, role)` from the embedded pair endpoints of `e`. -/
theorem findPair_of_pairEmb {n : ℕ} (e : Fin (pairCount n)) (role : Fin 2) :
    let i := pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
    let j := pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role)
    ∃ hne : i ≠ j, findPair i j hne = e ∧ pairRoleOf i j = role := by
  fin_cases role
  · exact ⟨pair0_ne_pair1 e, by grind, by simp [pairRoleOf, pair0_lt_pair1 e]⟩
  · refine ⟨(pair0_ne_pair1 e).symm, ?_,
        by simp [pairRoleOf, not_lt.mpr (le_of_lt (pair0_lt_pair1 e))]⟩
    change findPair (pair1 e) (pair0 e) (pair0_ne_pair1 e).symm = e
    grind

/-! ### Protocol and ideal-functionality pairwise lifting -/

/-- Lift a two-party protocol `π` into an `n`-party protocol running on distinct parties `p0` and
`p1` (`hne : p0 ≠ p1`). Every party `i ∉ {p0, p1}` is completely inert (`pure none` with no state
change), preserving honest-party state isolation and call budgets. -/
@[expose] def Protocol.embedPair {n : ℕ} {In Out NQ NR : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (π : Protocol 2 In Out NQ NR) : Protocol n In Out NQ NR :=
  fun κ C =>
    let M := π κ (pairCorrupt p0 p1 hne C)
    { State := M.State
      init := M.init
      handle
        | .inl (i, x) =>
          match pairIndex p0 p1 hne i with
          | some j => M.handle (.inl (j, x))
          | none => pure none
        | .inr q => M.handle (.inr q) }

/-- Lift a two-party ideal functionality `F` into an `n`-party ideal functionality running on
distinct parties `p0` and `p1` (`hne : p0 ≠ p1`), with all other parties inert (`pure none`). -/
@[expose] def IdealFunctionality.embedPair {n : ℕ} {In Out BackQ BackR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (F : IdealFunctionality 2 In Out BackQ BackR) :
    IdealFunctionality n In Out BackQ BackR where
  State := F.State
  init κ C := F.init κ (pairCorrupt p0 p1 hne C)
  onInput i x :=
    match pairIndex p0 p1 hne i with
    | some j => F.onInput j x
    | none => pure none
  onBackdoor := F.onBackdoor

/-- Inert parties (`i ≠ p0`, `i ≠ p1`) in `π.embedPair p0 p1 hne` return `pure none` without
reading or mutating the embedded two-party state. -/
@[simp, scoped grind =]
theorem Protocol.embedPair_handle_inl_of_ne {n : ℕ} {In Out NQ NR : Type}
    {p0 p1 i : Fin n} (hne : p0 ≠ p1) (h0 : i ≠ p0) (h1 : i ≠ p1)
    (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n)) (x : In) :
    (π.embedPair p0 p1 hne κ C).handle (.inl (i, x)) = pure none := by
  simp only [Protocol.embedPair, pairIndex_of_ne hne h0 h1]
  rfl

/-- Lifting an ideal functionality commutes with `IdealFunctionality.toProtocol`. -/
theorem IdealFunctionality.toProtocol_embedPair {n : ℕ} {In Out BackQ BackR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (F : IdealFunctionality 2 In Out BackQ BackR) :
    (F.embedPair p0 p1 hne).toProtocol = F.toProtocol.embedPair p0 p1 hne := by
  funext κ C
  dsimp only [IdealFunctionality.toProtocol, IdealFunctionality.embedPair, Protocol.embedPair]
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | bq
  · dsimp only
    cases pairIndex p0 p1 hne i with
    | none => exact ProbOracleComp.sample_pure (none, s)
    | some _ => rfl
  · rfl

/-- Pairwise lifting preserves any polynomial call budget on a two-party protocol. -/
theorem Protocol.PolyBounded.embedPair {n : ℕ} {In Out NQ NR : Type}
    {π : Protocol 2 In Out NQ NR} {p : Polynomial ℕ} (h : π.PolyBounded p)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) : (π.embedPair p0 p1 hne).PolyBounded p := fun κ C => by
  have hM := h κ (pairCorrupt p0 p1 hne C)
  refine ⟨hM.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [Protocol.embedPair]
    cases pairIndex p0 p1 hne i with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some j => exact hM.2 (.inl (j, x)) s
  · exact hM.2 (.inr nq) s

/-- Pairwise lifting preserves any polynomial call budget on a two-party ideal functionality. -/
theorem IdealFunctionality.embedPair_polyBounded {n : ℕ} {In Out BackQ BackR : Type}
    {F : IdealFunctionality 2 In Out BackQ BackR} {p : Polynomial ℕ}
    (h : F.toProtocol.PolyBounded p) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (F.embedPair p0 p1 hne).toProtocol.PolyBounded p := by
  rw [IdealFunctionality.toProtocol_embedPair]
  exact h.embedPair p0 p1 hne

/-! ### Dummy-adversary lifting and environment restriction -/

section LiftProof

variable {n : ℕ} {In Out NQ NR NQ₁ NR₁ NQ₂ NR₂ : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1)

private def embedRoutedNetQ : RoutedNetQ 2 In NQ → RoutedNetQ n In NQ
  | .inl (j, x) => .inl (pairEmb p0 p1 hne j, x)
  | .inr q => .inr q

private def liftRoutedProgram {α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    ProbOracleComp (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR))) (.inl k))
      fun q => queryNet (embedRoutedNetQ p0 p1 hne q))
    prog

private def embedDummySim
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) :
    Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂) :=
  fun κ C =>
    let S := S_D κ (pairCorrupt p0 p1 hne C)
    { State := S.State
      init := S.init
      handle
        | .inl (i, x) => fun s =>
          match pairIndex p0 p1 hne i with
          | some j => liftRoutedProgram p0 p1 hne ((S.handle (.inl (j, x))).run s)
          | none => pure (.inl none, s)
        | .inr q => fun s => liftRoutedProgram p0 p1 hne ((S.handle (.inr q)).run s) }

private def restrictQuery :
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ) →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) q)
  | .inl (i, x) =>
    match pairIndex p0 p1 hne i with
    | some j => queryParty j x
    | none => pure none
  | .inr (.inl (i, x)) =>
    match pairIndex p0 p1 hne i with
    | some j => queryAdv (.inl (j, x))
    | none => pure (.inl none)
  | .inr (.inr q) => queryAdv (.inr q)

private def restrictPairEnv
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) :
    Environment 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) :=
  fun κ z =>
    OracleComp.interpret
      (sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)))
          (.inl k))
        (restrictQuery p0 p1 hne))
      (Z κ z)

private theorem embedDummySim_isBounded
    {S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {κ qD : ℕ} {C : Finset (Fin n)} (hM : (S_D κ (pairCorrupt p0 p1 hne C)).IsBounded qD) :
    ((embedDummySim p0 p1 hne S_D) κ C).IsBounded qD := by
  have hlift : ∀ {α : Type} {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂)
      (RoutedNetR Out NR₂)) α}, prog.IsQueryBounded qD →
      (liftRoutedProgram p0 p1 hne prog).IsQueryBounded qD := fun h =>
    h.interpret fun | .inl _ => .query _ | .inr _ => .query _
  refine ⟨hM.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [embedDummySim]
    cases pairIndex p0 p1 hne i with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some j => exact hlift (hM.2 (.inl (j, x)) s)
  · exact hlift (hM.2 (.inr nq) s)

private theorem embedDummySim_polyBounded
    {S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {pD : Polynomial ℕ} (hS : S_D.PolyBounded pD) :
    (embedDummySim p0 p1 hne S_D).PolyBounded pD := fun κ C =>
  embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C))

private theorem restrictPairEnv_isQueryBounded
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {κ qZ : ℕ} {z : List Bool} (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (restrictPairEnv p0 p1 hne Z κ z) qZ := by
  refine hZ.interpret fun q => ?_
  rcases q with k | ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩⟩
  · exact .query _
  · dsimp only [sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i <;> first | exact .pure _ 1 | exact .query _
  · dsimp only [sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i <;> first | exact .pure _ 1 | exact .query _
  · exact .query _

private theorem restrictPairEnv_polyBounded
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) :
    (restrictPairEnv p0 p1 hne Z).PolyBounded pZ := fun κ z =>
  restrictPairEnv_isQueryBounded p0 p1 hne (hZ κ z)

private theorem mem_pairCorrupt_iff_of_pairIndex {i : Fin n}
    {C : Finset (Fin n)} {j : Fin 2} (h : pairIndex p0 p1 hne i = some j) :
    j ∈ pairCorrupt p0 p1 hne C ↔ i ∈ C := by
  grind

private theorem run_eq_restrict {S : Type} (init : ProbComp S)
    (h₁ : (q : (Fin n × In) ⊕ RoutedNetQ n In NQ) → StateT S (ProbOracleComp OracleSpec.empty)
      (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) q))
    (h₂ : (q : (Fin 2 × In) ⊕ RoutedNetQ 2 In NQ) → StateT S (ProbOracleComp OracleSpec.empty)
      (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) q))
    (hstep : ∀ q s, (h₁ q).run s =
      (Machine.mk S init h₂).runFrom (restrictQuery p0 p1 hne q) s)
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    (Machine.mk S init h₁).run (Z κ z) =
      (Machine.mk S init h₂).run (restrictPairEnv p0 p1 hne Z κ z) := by
  dsimp only [Machine.run, Machine.link, restrictPairEnv]
  congr 1
  refine bind_congr fun s => congrArg (Prod.fst <$> ·) ?_
  have h := Machine.runFrom_interpret_intertwine
    (Machine.mk S init h₁) (Machine.mk S init h₂)
    ProbOracleComp.query (restrictQuery p0 p1 hne) (fun _ => True) Eq (Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _) s s rfl pure pure
    (fun _ _ _ hR => hR ▸ rfl)
    (fun q s₁ s₂ k₁ k₂ _ hR hcont => by
      subst hR
      uc_norm [hstep q s₁]
      exact bind_congr fun ⟨r, s'⟩ => hcont r s' s' rfl)
  have hsum : sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)))
        (.inl k))
      ProbOracleComp.query = OracleComp.query := funext fun q => by cases q <;> rfl
  rw [hsum, OracleComp.interpret_query_eq_self] at h
  uc_norm at h
  exact h

private theorem corruptRouter_embedPair_handle_eq
    (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ)
    (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    ((corruptRouter C (π.embedPair p0 p1 hne κ C)).handle q).run s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).runFrom
        (restrictQuery p0 p1 hne q) s := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C <;>
        simp only [corruptRouter, Protocol.embedPair, hi, hj, ↓reduceIte] <;> rfl
    | some j =>
      have hmem := mem_pairCorrupt_iff_of_pairIndex p0 p1 hne (C := C) hj
      by_cases hi : i ∈ C
      · uc_norm [queryParty, corruptRouter_handle_inl_of_mem C _ hi,
          corruptRouter_handle_inl_of_mem (pairCorrupt p0 p1 hne C) _ (hmem.mpr hi)]
      · uc_norm [queryParty, corruptRouter_handle_inl_of_notMem C _ hi,
          corruptRouter_handle_inl_of_notMem (pairCorrupt p0 p1 hne C) _ (mt hmem.mp hi),
          Protocol.embedPair, hj]
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C <;>
        simp only [corruptRouter, routeNet, Protocol.embedPair, hi, hj, ↓reduceIte] <;> rfl
    | some j =>
      have hmem := mem_pairCorrupt_iff_of_pairIndex p0 p1 hne (C := C) hj
      by_cases hi : i ∈ C
      · uc_norm [queryAdv, corruptRouter_handle_inr_inl_of_mem C _ hi,
          corruptRouter_handle_inr_inl_of_mem (pairCorrupt p0 p1 hne C) _ (hmem.mpr hi),
          Protocol.embedPair, hj]
      · uc_norm [queryAdv, corruptRouter_handle_inr_inl_of_notMem C _ hi,
          corruptRouter_handle_inr_inl_of_notMem (pairCorrupt p0 p1 hne C) _ (mt hmem.mp hi)]
  · uc_norm [restrictQuery, queryAdv]

private theorem exec_embedPair_dummy (π : Protocol 2 In Out NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    exec (π.embedPair p0 p1 hne) (dummyAdversary n _ _) C Z κ z =
      exec π (dummyAdversary 2 _ _) (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z)
        κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  exact run_eq_restrict p0 p1 hne (π κ (pairCorrupt p0 p1 hne C)).init
    (corruptRouter C (π.embedPair p0 p1 hne κ C)).handle
    (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).handle
    (corruptRouter_embedPair_handle_eq p0 p1 hne π κ C) Z κ z

private theorem runFrom_corruptRouter_embedPair_liftRouted {α : Type}
    (φ : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α)
    (s : (φ κ (pairCorrupt p0 p1 hne C)).State) :
    (corruptRouter C (φ.embedPair p0 p1 hne κ C)).runFrom
        (liftNet (liftRoutedProgram p0 p1 hne prog)) s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (φ κ (pairCorrupt p0 p1 hne C))).runFrom
        (liftNet prog) s := by
  let C₂ := pairCorrupt p0 p1 hne C
  dsimp only [liftNet, Machine.liftRightProgram, liftRoutedProgram]
  rw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  simp only [OracleComp.interpret_query]
  have h := Machine.runFrom_interpret_intertwine
    (corruptRouter C (φ.embedPair p0 p1 hne κ C)) (corruptRouter C₂ (φ κ C₂))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))
      (Sum.inr (embedRoutedNetQ p0 p1 hne q)))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) (Sum.inr q))
    (fun _ => True) Eq prog (.of_forall (fun q => by cases q <;> trivial) _) s s rfl pure pure
    (fun _ _ _ hR => hR ▸ rfl)
    (fun q s₁ s₂ k₁ k₂ _ hR hcont => by
      subst hR
      have hstep :
          ((corruptRouter C (φ.embedPair p0 p1 hne κ C)).handle
              (.inr (embedRoutedNetQ p0 p1 hne q))).run s₁ =
            ((corruptRouter C₂ (φ κ C₂)).handle (.inr q)).run s₁ := by
        rcases q with ⟨j, x⟩ | bq
        · have hmem : pairEmb p0 p1 hne j ∈ C ↔ j ∈ C₂ := (mem_pairCorrupt p0 p1 hne C j).symm
          by_cases hj : j ∈ C₂
          · uc_norm [embedRoutedNetQ, corruptRouter_handle_inr_inl_of_mem C _ (hmem.mpr hj),
              corruptRouter_handle_inr_inl_of_mem C₂ _ hj, Protocol.embedPair, pairIndex_pairEmb]
          · uc_norm [embedRoutedNetQ, corruptRouter_handle_inr_inl_of_notMem C _ (mt hmem.mp hj),
              corruptRouter_handle_inr_inl_of_notMem C₂ _ hj]
        · rfl
      uc_norm [hstep]
      exact bind_congr fun ⟨r, s'⟩ => hcont r s' s' rfl)
  uc_norm at h
  exact h

private theorem execMachine_embedPair_handle_eq (φ : Protocol 2 In Out NQ₂ NR₂)
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ₁)
    (s : (S_D κ (pairCorrupt p0 p1 hne C)).State × (φ κ (pairCorrupt p0 p1 hne C)).State) :
    ((execMachine (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) κ C).handle q).run s =
      (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).runFrom (restrictQuery p0 p1 hne q) s := by
  rcases s with ⟨sS, sφ⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C
      · uc_norm [execMachine_handle_inl_of_mem (φ.embedPair p0 p1 hne) _ κ C hi]
      · refine (execMachine_handle_inl_of_notMem (φ.embedPair p0 p1 hne)
            (embedDummySim p0 p1 hne S_D) κ C hi x (sS, sφ)).trans ?_
        simp only [Protocol.embedPair, hj]
        rfl
    | some j =>
      have hmem := mem_pairCorrupt_iff_of_pairIndex p0 p1 hne (C := C) hj
      by_cases hi : i ∈ C
      · uc_norm [queryParty, execMachine_handle_inl_of_mem (φ.embedPair p0 p1 hne) _ κ C hi,
          execMachine_handle_inl_of_mem φ S_D κ (pairCorrupt p0 p1 hne C) (hmem.mpr hi)]
      · uc_norm [queryParty]
        refine (execMachine_handle_inl_of_notMem (φ.embedPair p0 p1 hne)
            (embedDummySim p0 p1 hne S_D) κ C hi x (sS, sφ)).trans ?_
        refine Eq.trans ?_ (execMachine_handle_inl_of_notMem φ S_D κ (pairCorrupt p0 p1 hne C)
            (mt hmem.mp hi) x (sS, sφ)).symm
        simp only [Protocol.embedPair, hj]
        rfl
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      refine (execMachine_handle_inr (φ.embedPair p0 p1 hne)
          (embedDummySim p0 p1 hne S_D) κ C (.inl (i, x)) (sS, sφ)).trans ?_
      uc_norm [embedDummySim, hj, liftNet]
    | some j =>
      uc_norm [queryAdv]
      refine (execMachine_handle_inr (φ.embedPair p0 p1 hne)
          (embedDummySim p0 p1 hne S_D) κ C (.inl (i, x)) (sS, sφ)).trans ?_
      refine ((execMachine_handle_inr φ S_D κ (pairCorrupt p0 p1 hne C)
          (.inl (j, x)) (sS, sφ)).trans ?_).symm
      dsimp only [embedDummySim, StateT.run]
      simp only [hj]
      exact (congrArg (_ <$> ·)
        (runFrom_corruptRouter_embedPair_liftRouted p0 p1 hne φ κ C _ sφ)).symm
  · uc_norm [restrictQuery, queryAdv]
    exact congrArg (_ <$> ·) (runFrom_corruptRouter_embedPair_liftRouted p0 p1 hne φ κ C _ sφ)

private theorem exec_embedPair_sim (φ : Protocol 2 In Out NQ₂ NR₂)
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁))
    (κ : ℕ) (z : List Bool) :
    exec (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) C Z κ z =
      exec φ S_D (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z :=
  run_eq_restrict p0 p1 hne
    (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).init
    (execMachine (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) κ C).handle
    (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).handle
    (execMachine_embedPair_handle_eq p0 p1 hne φ S_D κ C) Z κ z

end LiftProof

/-! ### Lifting UC emulation and realization -/

/-- Pointwise concrete dummy-adversary lifting for `embedPair`: if a simulator `S_D` of
per-activation budget `qD` achieves advantage `≤ ν C₂ κ qZ` whenever `hadv` holds over all
two-party corruption sets `C₂ : Finset (Fin 2)` and uniformly `qZ`-bounded two-party environments
`Z₂` (`∀ κ z, OracleComp.IsQueryBounded (Z₂ κ z) qZ`), then the lifted simulator preserves
per-activation budget `qD` and achieves advantage `≤ ν (pairCorrupt p0 p1 hne C) κ qZ` at `C`
against every `n`-party environment `Z` satisfying `OracleComp.IsQueryBounded (Z κ z) qZ`. -/
theorem exists_embedPair_dummy_of_pointwise {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    {qD : ℕ → ℕ} (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    {ν : Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hadv : ∀ C₂ Z₂ qZ, (∀ κ z, OracleComp.IsQueryBounded (Z₂ κ z) qZ) →
      ∀ κ z, advantage π φ (dummyAdversary 2 _ _) S_D C₂ Z₂ κ z ≤ ν C₂ κ qZ) :
    ∃ S_out : Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
        (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂),
      (∀ κ C, (S_out κ C).IsBounded (qD κ)) ∧
        ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
          advantage (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) (dummyAdversary n _ _) S_out
            C Z κ z ≤ ν (pairCorrupt p0 p1 hne C) κ qZ := by
  refine ⟨embedDummySim p0 p1 hne S_D, fun κ C =>
      embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C)),
    fun C Z qZ κ z hZ => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (fun _ _ => restrictPairEnv p0 p1 hne Z κ z) qZ
    (fun _ _ => restrictPairEnv_isQueryBounded p0 p1 hne hZ) κ z

/-- Pointwise dummy-adversary lifting under `Protocol.embedPair` without an environment query
bound: preserves simulator budget `qD` and maps corruption sets along `pairCorrupt p0 p1 hne`. -/
theorem exists_embedPair_dummy_of_pointwise_unbounded {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    {qD : ℕ → ℕ} (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    {ν : Finset (Fin 2) → ℕ → ℝ≥0}
    (hadv : ∀ C₂ Z₂ κ z, advantage π φ (dummyAdversary 2 _ _) S_D C₂ Z₂ κ z ≤ ν C₂ κ) :
    ∃ S_out : Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
        (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂),
      (∀ κ C, (S_out κ C).IsBounded (qD κ)) ∧
        ∀ C Z κ z, advantage (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
          (dummyAdversary n _ _) S_out C Z κ z ≤ ν (pairCorrupt p0 p1 hne C) κ := by
  refine ⟨embedDummySim p0 p1 hne S_D, fun κ C =>
      embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C)),
    fun C Z κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z

/-- Pairwise lifting preserves concrete dummy-adversary UC emulation with unchanged simulator call
budget and error bound. -/
theorem EmulatesDummyWithin.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) pD ε := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨embedDummySim p0 p1 hne S_D, embedDummySim_polyBounded p0 p1 hne hS,
    fun C Z pZ hZ κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) pZ
    (restrictPairEnv_polyBounded p0 p1 hne hZ) κ z

/-- Pairwise lifting preserves concrete UC emulation against arbitrary budgeted adversaries. -/
theorem EmulatesWithin.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (compSimPoly (g.comp (Polynomial.X + 1))) (fun pA pZ => ε 1 (absorbPoly pZ pA)) :=
  (h.emulatesDummyWithin_comp.embedPair hne).emulatesWithin

/-- Pairwise lifting preserves concrete UC realization of an ideal functionality. -/
theorem RealizesWithin.embedPair {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    {π : Protocol 2 In Out NQ NR} {F : IdealFunctionality 2 In Out BackQ BackR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : RealizesWithin π F g ε) :
    RealizesWithin (π.embedPair p0 p1 hne) (F.embedPair p0 p1 hne)
      (compSimPoly (g.comp (Polynomial.X + 1))) (fun pA pZ => ε 1 (absorbPoly pZ pA)) := by
  rw [RealizesWithin, IdealFunctionality.toProtocol_embedPair]
  exact EmulatesWithin.embedPair hne h

/-- Pairwise lifting preserves asymptotic call-bounded UC emulation. -/
theorem Emulates.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : Emulates π φ) :
    Emulates (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  rw [emulates_iff_emulatesDummy] at h ⊢
  obtain ⟨S_D, pD, hS, hadv⟩ := h
  refine ⟨embedDummySim p0 p1 hne S_D, pD, embedDummySim_polyBounded p0 p1 hne hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun C Z hZ κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hbound (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z)
    (restrictPairEnv_polyBounded p0 p1 hne hZ) κ z

/-- Pairwise lifting preserves asymptotic call-bounded UC realization. -/
theorem Realizes.embedPair {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    {π : Protocol 2 In Out NQ NR} {F : IdealFunctionality 2 In Out BackQ BackR}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : Realizes π F) :
    Realizes (π.embedPair p0 p1 hne) (F.embedPair p0 p1 hne) := by
  rw [Realizes, IdealFunctionality.toProtocol_embedPair]
  exact Emulates.embedPair hne h

/-- Lifting execution equivalence across `Protocol.embedPair`: if `π₁` and `π₂` yield identical
execution distributions against `dummyAdversary 2`, then `π₁.embedPair p0 p1 hne` and
`π₂.embedPair p0 p1 hne` yield identical execution distributions against every `n`-party
adversary. -/
theorem eval_exec_embedPair_eq {n : ℕ} {In Out NQ NR AdvQ AdvR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π₁ π₂ : Protocol 2 In Out NQ NR}
    (h : ∀ C₂ Z₂ κ z,
      (exec π₁ (dummyAdversary 2 _ _) C₂ Z₂ κ z).eval =
        (exec π₂ (dummyAdversary 2 _ _) C₂ Z₂ κ z).eval)
    (A : ExecAdversary n In Out NQ NR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (π₁.embedPair p0 p1 hne) A C Z κ z).eval =
      (exec (π₂.embedPair p0 p1 hne) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (π₁.embedPair p0 p1 hne), exec_eq_exec_dummy (π₂.embedPair p0 p1 hne),
    exec_embedPair_dummy, exec_embedPair_dummy]
  exact h _ _ κ z

/-! ### Checked boundary and non-vacuity witness (`n = 3`, `p0 = 0`, `p1 = 2`) -/

private def echoPairFunc : IdealFunctionality 2 Bool Bool Unit Unit where
  State := Option Bool
  init _ _ := pure none
  onInput i x s :=
    if i = 0 then pure (none, some x) else pure (s, s)
  onBackdoor _ s := pure ((), s)

private example :
    let F₃ := echoPairFunc.embedPair (0 : Fin 3) (2 : Fin 3) (by decide)
    -- Inert middle party `1` leaves state unchanged and returns `none`.
    ((F₃.onInput 1 true).run none = pure (none, none)) ∧
    -- Active party `0` writes `true`, inert party `1` returns `none`, party `2` reads `some true`.
    ((F₃.onInput 0 true).run none = pure (none, some true)) ∧
    ((F₃.onInput 1 false).run (some true) = pure (none, some true)) ∧
    ((F₃.onInput 2 false).run (some true) = pure (some true, some true)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private example :
    Realizes (echoPairFunc.toProtocol.embedPair (0 : Fin 3) (2 : Fin 3) (by decide))
      (echoPairFunc.embedPair (0 : Fin 3) (2 : Fin 3) (by decide)) :=
  Realizes.embedPair (by decide) (Emulates.refl echoPairFunc.toProtocol)

end Cslib.Crypto.Protocols.UC
