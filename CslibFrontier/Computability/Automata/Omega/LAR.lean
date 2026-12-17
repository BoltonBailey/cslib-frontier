/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Automata.Omega.McNaughton
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# Latest Appearance Record (LAR) and Deterministic Parity / Streett ω-Automata

This module develops deterministic max-parity and Streett ω-automata extending
`Cslib.Automata.DA`, together with the Gurevich–Harrington Latest Appearance Record (LAR)
compilation from deterministic Muller automata to deterministic max-parity automata
[GurevichHarrington1982, Thomas1990, Thomas1997]:

1. **Deterministic acceptance conditions extending `Cslib.Automata.DA`:** `DA.Parity` and
   `DA.Streett` complementing upstream `DA.Buchi`, `DA.Muller`, and `DA.Rabin`, with canonical
   nondeterministic embeddings (`DA.Parity.toNAParity`, `DA.Streett.toNAStreett`), direct
   complementation (`DA.Parity.compl`), and acceptance-condition conversions
   (`DA.Streett.toMuller`, `DA.Parity.toRabin`, `DA.Parity.toStreett`).
2. **Latest Appearance Record (`DA.LARState`, `DA.Muller.toParity`):** compiles any finite-state
   deterministic Muller automaton to an equivalent deterministic max-parity automaton on
   `LARState State` [GurevichHarrington1982, Thomas1997].
3. **Deterministic acceptance equivalences and ω-regular characterizations:** finite-state
   `DA.Muller`, `DA.Parity`, and `DA.Streett` recognize the exact same class of ω-languages
   (`DA.exists_muller_iff_parity`, `DA.exists_muller_iff_streett`), composing with McNaughton's
   theorem (`IsRegular.iff_da_muller` in `CslibFrontier.Computability.Automata.Omega.McNaughton`)
   to characterize `ωLanguage.IsRegular` by finite-state `DA.Parity` and `DA.Streett`
   (`IsRegular.iff_da_parity`, `IsRegular.iff_da_streett`).

## Main definitions

* `Cslib.Automata.DA.Parity`, `Cslib.Automata.DA.Streett`: deterministic max-parity and Streett
  ω-automata with `ωAcceptor` instances and nondeterministic embeddings `DA.Parity.toNAParity`,
  `DA.Streett.toNAStreett`.
* `Cslib.Automata.DA.LARState`, `Cslib.Automata.DA.Muller.toParity`: Latest Appearance Record state
  structure and compilation from deterministic Muller to deterministic max-parity automata.

## Main results

* `Cslib.Automata.DA.Parity.toNAParity_language_eq`,
  `Cslib.Automata.DA.Streett.toNAStreett_language_eq`: language preservation of the
  deterministic-to-nondeterministic embeddings into `NA.Parity` and `NA.Streett`.
* `Cslib.Automata.DA.Parity.compl_language_eq`: direct complementation of finite-state
  deterministic max-parity automata.
* `Cslib.Automata.DA.Parity.toRabin_language_eq`, `Cslib.Automata.DA.Parity.toStreett_language_eq`,
  `Cslib.Automata.DA.Streett.toMuller_language_eq`: exactness of deterministic acceptance
  conversions.
* `Cslib.Automata.DA.Muller.toParity_language_eq`: exactness of the Gurevich–Harrington LAR
  Muller-to-parity compiler [GurevichHarrington1982, Thomas1997].
* `Cslib.Automata.DA.exists_muller_iff_parity`, `Cslib.Automata.DA.exists_muller_iff_streett`:
  equivalence of finite-state deterministic Muller, max-parity, and Streett automata.
* `Cslib.ωLanguage.IsRegular.iff_da_parity`, `Cslib.ωLanguage.IsRegular.iff_da_streett`:
  characterization of ω-regular languages by finite-state deterministic max-parity and Streett
  automata via McNaughton's theorem (`IsRegular.iff_da_muller`) and LAR.

## References

* [Y. Gurevich and L. Harrington, *Trees, automata, and games*][GurevichHarrington1982]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
* [W. Thomas, *Languages, Automata, and Logic*][Thomas1997]
-/

assert_not_exists Complex

public section

universe u

open Filter Set Finset Cslib.ωSequence Cslib.Automata Cslib.Automata.ωAcceptor

/-! ### Part 1: Deterministic Max-Parity and Streett ω-Automata -/

namespace Cslib.Automata.DA

/-- Deterministic max-parity automaton with priority map `prio : State → ℕ`. -/
structure Parity (State Symbol : Type*) extends DA State Symbol where
  /-- Priority of each state (accepts iff the maximum infinitely-occurring priority is even). -/
  prio : State → ℕ

namespace Parity

/-- An infinite run of a deterministic max-parity automaton is accepting iff some even priority
occurs infinitely often and dominates all priorities eventually. -/
@[simp, scoped grind =]
instance {State Symbol : Type*} : ωAcceptor (Parity State Symbol) Symbol where
  Accepts a xs :=
    ∃ p : ℕ, Even p ∧ (∃ᶠ k in atTop, a.prio (a.run xs k) = p) ∧
      (∀ᶠ k in atTop, a.prio (a.run xs k) ≤ p)

/-- View a deterministic max-parity automaton as a nondeterministic max-parity automaton. -/
@[expose, scoped grind =]
def toNAParity {State Symbol : Type*} (P : Parity State Symbol) : NA.Parity State Symbol where
  toNA := P.toNA
  prio := P.prio

/-- `P.toNAParity` accepts the exact ω-language of `P`. -/
@[simp, scoped grind =]
theorem toNAParity_language_eq {State Symbol : Type*} (P : Parity State Symbol) :
    language P.toNAParity = language P := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNAParity, DA.toNA_run, exists_eq_left']

end Parity

/-- Deterministic Streett automaton with fairness pairs `(req, grant)`. -/
structure Streett (State Symbol : Type*) extends DA State Symbol where
  /-- Streett pairs `(req, grant)`: visiting `req` infinitely often implies visiting `grant`
  infinitely often. -/
  pairs : Set (Set State × Set State)

namespace Streett

/-- An infinite run of a deterministic Streett automaton is accepting iff every pair `(req, grant)`
visits `grant` infinitely often whenever it visits `req` infinitely often. -/
@[simp, scoped grind =]
instance {State Symbol : Type*} : ωAcceptor (Streett State Symbol) Symbol where
  Accepts a xs :=
    ∀ p ∈ a.pairs, (∃ᶠ k in atTop, a.run xs k ∈ p.1) → (∃ᶠ k in atTop, a.run xs k ∈ p.2)

/-- View a deterministic Streett automaton as a nondeterministic Streett automaton. -/
@[expose, scoped grind =]
def toNAStreett {State Symbol : Type*} (S : Streett State Symbol) : NA.Streett State Symbol where
  toNA := S.toNA
  pairs := S.pairs

/-- `S.toNAStreett` accepts the exact ω-language of `S`. -/
@[simp, scoped grind =]
theorem toNAStreett_language_eq {State Symbol : Type*} (S : Streett State Symbol) :
    language S.toNAStreett = language S := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNAStreett, DA.toNA_run, exists_eq_left']

end Streett

/-- Convert a deterministic Streett automaton into a deterministic Muller automaton on the same
state space [Thomas1990]. -/
@[expose] def Streett.toMuller {State Symbol : Type*} (S : DA.Streett State Symbol) :
    DA.Muller State Symbol where
  toDA := S.toDA
  accept := {T | ∀ p ∈ S.pairs, (T ∩ p.1).Nonempty → (T ∩ p.2).Nonempty}

/-- Over a finite state space, `S.toMuller` recognizes the exact ω-language of `S`
[Thomas1990]. -/
@[simp] theorem Streett.toMuller_language_eq {State Symbol : Type*} [Finite State]
    (S : DA.Streett State Symbol) : language S.toMuller = language S := by
  apply ωLanguage.mem_ext
  intro xs
  change (∀ p ∈ S.pairs, ((S.run xs).infOcc ∩ p.1).Nonempty →
      ((S.run xs).infOcc ∩ p.2).Nonempty) ↔
    ∀ p ∈ S.pairs, (∃ᶠ k in atTop, S.run xs k ∈ p.1) → (∃ᶠ k in atTop, S.run xs k ∈ p.2)
  simp only [ωSequence.frequently_mem_iff_infOcc_inter]

/-- Complement of a deterministic max-parity automaton obtained by shifting priorities by `+ 1`
[Thomas1997]. -/
@[expose] def Parity.compl {State Symbol : Type*} (P : DA.Parity State Symbol) :
    DA.Parity State Symbol where
  toDA := P.toDA
  prio q := P.prio q + 1

private theorem exists_limSupPrio {State : Type*} [Finite State] (prio : State → ℕ)
    (r : ωSequence State) :
    ∃ p : ℕ, (∃ᶠ k in atTop, prio (r k) = p) ∧ (∀ᶠ k in atTop, prio (r k) ≤ p) := by
  classical
  have : Fintype State := Fintype.ofFinite State
  let I : Finset State := Finset.univ.filter (· ∈ r.infOcc)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ωSequence.eventually_mem_infOcc r)
  have hIne : I.Nonempty := ⟨r N₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀ N₀ le_rfl⟩⟩
  obtain ⟨q₀, hq₀, hq₀sup⟩ := Finset.exists_mem_eq_sup I hIne prio
  refine ⟨I.sup prio, ?_, Filter.eventually_atTop.mpr ⟨N₀, fun k hk => ?_⟩⟩
  · have hqinf : q₀ ∈ r.infOcc := (Finset.mem_filter.mp hq₀).2
    exact hqinf.mono fun k hk => by rw [hk, ← hq₀sup]
  · exact Finset.le_sup (f := prio) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀ k hk⟩)

private theorem eq_of_limSupPrio {f : ℕ → ℕ} {p₁ p₂ : ℕ}
    (h1i : ∃ᶠ k in atTop, f k = p₁) (h1b : ∀ᶠ k in atTop, f k ≤ p₁)
    (h2i : ∃ᶠ k in atTop, f k = p₂) (h2b : ∀ᶠ k in atTop, f k ≤ p₂) : p₁ = p₂ := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1b
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h2b
  obtain ⟨k₁, hk₁, hfk₁⟩ := Filter.frequently_atTop.mp h1i N₂
  obtain ⟨k₂, hk₂, hfk₂⟩ := Filter.frequently_atTop.mp h2i N₁
  have := hN₂ k₁ hk₁
  have := hN₁ k₂ hk₂
  omega

/-- Over a finite state space, `P.compl` recognizes `(language P)ᶜ` [Thomas1997]. -/
@[simp] theorem Parity.compl_language_eq {State Symbol : Type*} [Finite State]
    (P : DA.Parity State Symbol) : language P.compl = (language P)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  obtain ⟨p, hinf, hbd⟩ := exists_limSupPrio P.prio (P.run xs)
  change (∃ p', Even p' ∧ (∃ᶠ k in atTop, P.prio (P.run xs k) + 1 = p') ∧
      (∀ᶠ k in atTop, P.prio (P.run xs k) + 1 ≤ p')) ↔
    ¬ ∃ p', Even p' ∧ (∃ᶠ k in atTop, P.prio (P.run xs k) = p') ∧
      (∀ᶠ k in atTop, P.prio (P.run xs k) ≤ p')
  constructor
  · rintro ⟨p', hev', hinf', hbd'⟩ ⟨p'', hev'', hinf'', hbd''⟩
    have hp1 : p'' = p := eq_of_limSupPrio hinf'' hbd'' hinf hbd
    have hp2 : p' = p + 1 := eq_of_limSupPrio hinf' hbd'
      (hinf.mono fun k hk => by omega) (hbd.mono fun k hk => by omega)
    rw [hp1] at hev''
    rw [hp2] at hev'
    rcases hev' with ⟨a, ha⟩
    rcases hev'' with ⟨b, hb⟩
    omega
  · intro hnot
    refine ⟨p + 1, ?_, hinf.mono fun k hk => by omega, hbd.mono fun k hk => by omega⟩
    have hnotEv : ¬ Even p := fun hev => hnot ⟨p, hev, hinf, hbd⟩
    rw [Nat.not_even_iff_odd] at hnotEv
    rcases hnotEv with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩

/-- Convert a deterministic max-parity automaton to a deterministic Rabin automaton on the same
state space [Thomas1997]. -/
@[expose] def Parity.toRabin {State Symbol : Type*} (P : DA.Parity State Symbol) :
    DA.Rabin State Symbol where
  toDA := P.toDA
  pairs := Set.range fun e : ℕ => ({q | P.prio q = 2 * e}, {q | 2 * e < P.prio q})

/-- `P.toRabin` recognizes the exact ω-language of `P` [Thomas1997]. -/
@[simp] theorem Parity.toRabin_language_eq {State Symbol : Type*}
    (P : DA.Parity State Symbol) : language P.toRabin = language P := by
  apply ωLanguage.mem_ext
  intro xs
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hinf, hnot⟩
    exact ⟨2 * e, ⟨e, by omega⟩, hinf, hnot.mono fun k hk => not_lt.mp hk⟩
  · rintro ⟨p, ⟨e, he⟩, hinf, hbd⟩
    have hp : p = 2 * e := by omega
    subst hp
    exact ⟨_, ⟨e, rfl⟩, hinf, hbd.mono fun k hk => not_lt.mpr hk⟩

/-- Convert a deterministic max-parity automaton to a deterministic Streett automaton on the same
state space (dual to `Parity.toRabin`) [Thomas1997]. -/
@[expose] def Parity.toStreett {State Symbol : Type*} (P : DA.Parity State Symbol) :
    DA.Streett State Symbol where
  toDA := P.toDA
  pairs := Set.range fun e : ℕ => ({q | P.prio q = 2 * e + 1}, {q | 2 * e + 1 < P.prio q})

/-- Over a finite state space, `P.toStreett` recognizes the exact ω-language of `P`
[Thomas1997]. -/
@[simp] theorem Parity.toStreett_language_eq {State Symbol : Type*} [Finite State]
    (P : DA.Parity State Symbol) : language P.toStreett = language P := by
  apply ωLanguage.mem_ext
  intro xs
  obtain ⟨p, hinf, hbd⟩ := exists_limSupPrio P.prio (P.run xs)
  constructor
  · intro hst
    refine ⟨p, ?_, hinf, hbd⟩
    by_contra hnotEv
    rw [Nat.not_even_iff_odd] at hnotEv
    rcases hnotEv with ⟨e, rfl⟩
    have hgt : ∃ᶠ k in atTop, 2 * e + 1 < P.prio (P.run xs k) := hst _ ⟨e, rfl⟩ hinf
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd
    obtain ⟨k, hk, hlt⟩ := Filter.frequently_atTop.mp hgt N
    have := hN k hk
    omega
  · rintro ⟨p', hev', hinf', hbd'⟩ _ ⟨e, rfl⟩ hodd
    have hp' : p' = p := eq_of_limSupPrio hinf' hbd' hinf hbd
    rw [hp'] at hev'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd
    obtain ⟨k, hk, hkodd⟩ := Filter.frequently_atTop.mp hodd N
    have hle : 2 * e + 1 ≤ p := hkodd ▸ hN k hk
    have hne : 2 * e + 1 ≠ p := by rintro rfl; rcases hev' with ⟨m, hm⟩; omega
    exact hinf.mono fun j hj => show 2 * e + 1 < P.prio (P.run xs j) by omega

/-! ### Part 2: Latest Appearance Record (LAR) — `DA.Muller` to `DA.Parity` -/

/-- State space of the Latest Appearance Record (LAR) over a finite type `State`: a permutation
list `perm` of all states (most recently visited at index `0`) together with the previous index
`hit` of the state that just moved to the front [GurevichHarrington1982, Thomas1997]. -/
@[ext]
structure LARState (State : Type*) [Fintype State] where
  /-- Current ordering of all states, with the most recently visited state at index `0`. -/
  perm : List State
  /-- `perm` contains no duplicate states. -/
  nodup : perm.Nodup
  /-- `perm` has length `Fintype.card State`, hence contains every state once. -/
  length_eq : perm.length = Fintype.card State
  /-- Previous index in `perm` of the state that just moved to the front. -/
  hit : Fin (Fintype.card State)

instance instFiniteLARState {State : Type*} [Fintype State] : Finite (LARState State) := by
  refine Finite.of_injective
    (fun (s : LARState State) =>
      ((fun i : Fin (Fintype.card State) => s.perm[i.val]'(by rw [s.length_eq]; exact i.isLt)),
        s.hit)) ?_
  intro s₁ s₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply LARState.ext
  · refine List.ext_getElem (s₁.length_eq.trans s₂.length_eq.symm) fun i hi₁ _ => ?_
    exact congrFun h1 ⟨i, by rw [← s₁.length_eq]; exact hi₁⟩
  · exact h2

private theorem mem_larPerm {State : Type*} [Fintype State]
    (s : LARState State) (q : State) : q ∈ s.perm := by
  classical
  have hcard : s.perm.toFinset.card = Fintype.card State := by
    rw [List.toFinset_card_of_nodup s.nodup, s.length_eq]
  exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ q)

private def larMove {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) (q : State) : LARState State where
  perm := q :: s.perm.erase q
  nodup := List.nodup_cons.mpr ⟨fun h => (s.nodup.mem_erase_iff.mp h).1 rfl, s.nodup.erase q⟩
  length_eq := by
    rw [List.length_cons, List.length_erase_of_mem (mem_larPerm s q), s.length_eq]
    have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  hit := ⟨s.perm.idxOf q,
    lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_larPerm s q)) s.length_eq⟩

private theorem idxOf_erase_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    (l.erase y).idxOf x = if l.idxOf x < l.idxOf y then l.idxOf x else l.idxOf x - 1 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    obtain ⟨_, ht⟩ := List.nodup_cons.mp hnd
    by_cases hay : a = y
    · subst hay
      simp only [List.erase_cons_head, List.idxOf_cons_self, List.idxOf_cons_ne _ hxy.symm,
        Nat.not_lt_zero, ↓reduceIte, Nat.succ_sub_one]
    · have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
      rw [List.erase_cons_tail (by simp only [beq_iff_eq]; exact hay)]
      by_cases hxa : a = x
      · subst hxa
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hay, Nat.zero_lt_succ, ↓reduceIte]
      · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
        rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hay,
          ih ht hxt hyt]
        have hne : t.idxOf x ≠ t.idxOf y := fun h => hxy ((List.idxOf_inj hxt).mp h)
        split_ifs <;> omega

private theorem idxOf_moveFront {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    (y :: l.erase y).idxOf x =
      if x = y then 0
      else if l.idxOf x < l.idxOf y then l.idxOf x + 1
      else l.idxOf x := by
  by_cases hxy : x = y
  · subst hxy
    simp only [List.idxOf_cons_self, ↓reduceIte]
  · rw [List.idxOf_cons_ne _ (Ne.symm hxy), idxOf_erase_nodup hnd hx hy hxy]
    have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy ((List.idxOf_inj hx).mp h)
    simp only [hxy, ↓reduceIte]
    split_ifs <;> omega

private theorem larMove_idxOf_front_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) {x y : State} (hxy : x ≠ y) :
    (larMove s x).perm.idxOf x < (larMove s x).perm.idxOf y := by
  have h1 := idxOf_moveFront s.nodup (mem_larPerm s x) (mem_larPerm s x)
  have h2 := idxOf_moveFront s.nodup (mem_larPerm s y) (mem_larPerm s x)
  have hne : s.perm.idxOf y ≠ s.perm.idxOf x :=
    fun h => hxy.symm ((List.idxOf_inj (mem_larPerm s y)).mp h)
  dsimp only [larMove]
  rw [h1, h2]
  simp only [↓reduceIte, Ne.symm hxy]
  split_ifs <;> omega

private theorem larMove_idxOf_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) {x y z : State}
    (hlt : s.perm.idxOf x < s.perm.idxOf y) (hyz : y ≠ z) :
    (larMove s z).perm.idxOf x < (larMove s z).perm.idxOf y := by
  have hx := idxOf_moveFront s.nodup (mem_larPerm s x) (mem_larPerm s z)
  have hy := idxOf_moveFront s.nodup (mem_larPerm s y) (mem_larPerm s z)
  have hne : s.perm.idxOf y ≠ s.perm.idxOf z :=
    fun h => hyz ((List.idxOf_inj (mem_larPerm s y)).mp h)
  dsimp only [larMove]
  rw [hx, hy]
  simp only [hyz, ↓reduceIte]
  split_ifs <;> omega

private theorem larMove_idxOf_eq_of_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) {x z : State} (hlt : s.perm.idxOf z < s.perm.idxOf x) :
    (larMove s z).perm.idxOf x = s.perm.idxOf x := by
  have hxz : x ≠ z := fun h => by subst h; omega
  dsimp only [larMove]
  rw [idxOf_moveFront s.nodup (mem_larPerm s x) (mem_larPerm s z)]
  simp only [hxz, show ¬ s.perm.idxOf x < s.perm.idxOf z by omega, ↓reduceIte]

private theorem card_filter_idxOf_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) (m : ℕ) :
    (Finset.univ.filter fun x : State => s.perm.idxOf x < m).card = min m (Fintype.card State) := by
  have hset : Finset.univ.filter (fun x : State => s.perm.idxOf x < m) =
      (s.perm.take m).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun hlt => ?_, fun hmem => ?_⟩
    · rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_larPerm s x))]
      exact List.mem_iff_getElem.mpr ⟨s.perm.idxOf x,
        List.length_take ▸ Nat.lt_min.mpr ⟨hlt, List.idxOf_lt_length_of_mem (mem_larPerm s x)⟩,
        List.getElem_take⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take] at hi
      rw [← hget, List.getElem_take,
        s.nodup.idxOf_getElem i (lt_of_lt_of_le hi (Nat.min_le_right _ _))]
      exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
  rw [hset, List.toFinset_card_of_nodup s.nodup.take, List.length_take, s.length_eq]

private theorem idxOf_lt_card_iff_of_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) {I : Finset State}
    (hprec : ∀ x ∈ I, ∀ y, y ∉ I → s.perm.idxOf x < s.perm.idxOf y) (q : State) :
    s.perm.idxOf q < I.card ↔ q ∈ I := by
  have hsub : Finset.univ.filter (fun x : State => s.perm.idxOf x < I.card) = I := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [card_filter_idxOf_lt s I.card, Nat.min_eq_left (Finset.card_le_univ I)])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hxI
    have hle := Finset.card_le_card
      (show I ⊆ Finset.univ.filter (fun z : State => s.perm.idxOf z < s.perm.idxOf x)
        from fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprec z hz x hxI⟩)
    rw [card_filter_idxOf_lt] at hle
    have := Nat.min_le_left (s.perm.idxOf x) (Fintype.card State)
    omega
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hsub q

open scoped Classical in
/-- Latest Appearance Record (LAR) compilation of a finite-state deterministic Muller automaton `M`
into an equivalent deterministic max-parity automaton `M.toParity` on `LARState State`
[GurevichHarrington1982, Thomas1997]. -/
noncomputable def Muller.toParity {State Symbol : Type*} [Fintype State]
    (M : DA.Muller State Symbol) :
    DA.Parity (LARState State) Symbol where
  tr s a :=
    let hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨M.start⟩
    let q := s.perm[0]'(by rw [s.length_eq]; exact hpos)
    larMove s (M.tr q a)
  start :=
    let hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨M.start⟩
    let rest := (Finset.univ.erase M.start).toList
    { perm := M.start :: rest
      nodup := List.nodup_cons.mpr ⟨by simp only [rest, Finset.mem_toList, Finset.notMem_erase,
        not_false_eq_true], Finset.nodup_toList _⟩
      length_eq := by
        simp only [rest, List.length_cons, Finset.length_toList,
          Finset.card_erase_of_mem (Finset.mem_univ M.start), Finset.card_univ]
        omega
      hit := ⟨0, hpos⟩ }
  prio s :=
    if {q : State | s.perm.idxOf q ≤ s.hit.val} ∈ M.accept then 2 * s.hit.val + 2
    else 2 * s.hit.val + 1

open scoped Classical in
private theorem toParity_run_succ {State Symbol : Type*} [Fintype State]
    (M : DA.Muller State Symbol) (xs : ωSequence Symbol) (k : ℕ) :
    M.toParity.run xs (k + 1) = larMove (M.toParity.run xs k) (M.run xs (k + 1)) := by
  have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let lar : ωSequence (LARState State) := M.toParity.run xs
  have hhead : ∀ n, (lar n).perm[0]'(by rw [(lar n).length_eq]; exact hpos) = M.run xs n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun q => M.tr q (xs n)) ih
  change M.toParity.tr (lar k) (xs k) = _
  dsimp only [Muller.toParity]
  rw [hhead k]
  rfl

open scoped Classical in
/-- Exactness of the Latest Appearance Record compilation: `M.toParity` accepts the exact
ω-language of `M` [GurevichHarrington1982, Thomas1997]. -/
@[simp] theorem Muller.toParity_language_eq {State Symbol : Type*} [Fintype State]
    (M : DA.Muller State Symbol) :
    language M.toParity = language M := by
  apply ωLanguage.mem_ext
  intro xs
  let r : ωSequence State := M.run xs
  let lar : ωSequence (LARState State) := M.toParity.run xs
  have hlar_succ : ∀ k, lar (k + 1) = larMove (lar k) (r (k + 1)) := toParity_run_succ M xs
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ωSequence.eventually_mem_infOcc r)
  let I : Finset State := Finset.univ.filter (· ∈ r.infOcc)
  have hI_mem {q} : q ∈ I ↔ q ∈ r.infOcc := by simp [I]
  have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨r N₀, hI_mem.mpr (hN₀ N₀ le_rfl)⟩
  choose vis hvis_ge hvis_eq using (fun q : State =>
    if hq : q ∈ I then
      let ⟨t, ht, hrt⟩ := Filter.frequently_atTop.mp (hI_mem.mp hq) (N₀ + 1)
      ⟨t, ht, fun _ => hrt⟩
    else ⟨N₀ + 1, le_rfl, fun h => absurd h hq⟩ : ∀ q : State, ∃ t ≥ N₀ + 1, q ∈ I → r t = q)
  let N₁ : ℕ := max (N₀ + 1) (I.sup vis)
  have hprec : ∀ k ≥ N₁, ∀ x ∈ I, ∀ y, y ∉ I →
      (lar k).perm.idxOf x < (lar k).perm.idxOf y := by
    intro k hk x hx y hy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
      (le_trans (le_trans (Finset.le_sup hx) (le_max_right _ _)) hk)
    clear hk
    induction d with
    | zero =>
      have hstep := hlar_succ (vis x - 1)
      rw [show vis x - 1 + 1 = vis x by have := hvis_ge x; omega, hvis_eq x hx] at hstep
      rw [Nat.add_zero, hstep]
      exact larMove_idxOf_front_lt _ (fun h => hy (h ▸ hx))
    | succ d ih =>
      rw [← Nat.add_assoc, hlar_succ (vis x + d)]
      exact larMove_idxOf_lt _ ih
        (fun h => hy (h ▸ hI_mem.mpr (hN₀ (vis x + d + 1) (by have := hvis_ge x; omega))))
  have hprefix : ∀ k ≥ N₁, ∀ q : State, (lar k).perm.idxOf q < I.card ↔ q ∈ I :=
    fun k hk => idxOf_lt_card_iff_of_lt (lar k) (hprec k hk)
  have hhit_le : ∀ k ≥ N₁ + 1, (lar k).hit.val ≤ I.card - 1 := fun k hk => by
    rw [show k = (k - 1) + 1 by omega, hlar_succ (k - 1)]
    exact Nat.le_sub_one_of_lt
      ((hprefix (k - 1) (by omega) _).mpr (hI_mem.mpr (hN₀ (k - 1 + 1) (by omega))))
  have hhit_inf : ∀ N : ℕ, ∃ k ≥ max N (N₁ + 1), (lar k).hit.val = I.card - 1 := fun N => by
    let K := max N (N₁ + 1)
    have hKlen : I.card - 1 < (lar K).perm.length :=
      lt_of_lt_of_le (by omega) ((lar K).length_eq ▸ Finset.card_le_univ I)
    let z : State := (lar K).perm[I.card - 1]'hKlen
    have hz_idx : (lar K).perm.idxOf z = I.card - 1 := (lar K).nodup.idxOf_getElem _ hKlen
    have hex : ∃ d : ℕ, r (K + 1 + d) = z := by
      obtain ⟨t, ht, hrt⟩ :=
        Filter.frequently_atTop.mp (hI_mem.mp ((hprefix K (by omega) z).mp (by omega))) (K + 1)
      exact ⟨t - (K + 1), by rwa [show K + 1 + (t - (K + 1)) = t by omega]⟩
    have hstay : ∀ d ≤ Nat.find hex, (lar (K + d)).perm.idxOf z = I.card - 1 := fun d hd => by
      induction d with
      | zero => exact hz_idx
      | succ d ih =>
        have hprev := ih (by omega)
        have hne : r (K + d + 1) ≠ z := fun heq =>
          Nat.find_min hex (show d < Nat.find hex by omega)
            (by rwa [Nat.add_assoc, Nat.add_comm 1 d])
        have hlt_r : (lar (K + d)).perm.idxOf (r (K + d + 1)) < I.card :=
          (hprefix (K + d) (by omega) _).mpr (hI_mem.mpr (hN₀ (K + d + 1) (by omega)))
        rw [← Nat.add_assoc, hlar_succ (K + d), larMove_idxOf_eq_of_lt _
          (lt_of_le_of_ne (by omega) (fun h => hne ((List.idxOf_inj (mem_larPerm _ _)).mp h))),
          hprev]
    refine ⟨K + 1 + Nat.find hex, by omega, ?_⟩
    rw [show K + 1 + Nat.find hex = (K + Nat.find hex) + 1 by omega, hlar_succ]
    simpa only [larMove, show K + Nat.find hex + 1 = K + 1 + Nat.find hex by omega,
      Nat.find_spec hex] using hstay (Nat.find hex) le_rfl
  let pStar : ℕ := if r.infOcc ∈ M.accept then 2 * (I.card - 1) + 2 else 2 * (I.card - 1) + 1
  have hprio_top : ∀ k ≥ N₁ + 1, (lar k).hit.val = I.card - 1 → M.toParity.prio (lar k) = pStar :=
    fun k hk hhit => by
      have hset : {q : State | (lar k).perm.idxOf q ≤ (lar k).hit.val} = r.infOcc := by
        ext q
        simp only [Set.mem_ofPred_eq, hhit, ← hI_mem, ← hprefix k (by omega) q]
        omega
      dsimp only [Muller.toParity, pStar]
      rw [hset, hhit]
  have hinfStar : ∃ᶠ k in atTop, M.toParity.prio (lar k) = pStar :=
    Filter.frequently_atTop.mpr fun N =>
      let ⟨k, hk, hhit⟩ := hhit_inf N
      ⟨k, le_trans (le_max_left _ _) hk, hprio_top k (le_trans (le_max_right _ _) hk) hhit⟩
  have hbdStar : ∀ᶠ k in atTop, M.toParity.prio (lar k) ≤ pStar :=
    Filter.eventually_atTop.mpr ⟨N₁ + 1, fun k hk => by
      rcases Nat.eq_or_lt_of_le (hhit_le k hk) with heq | hlt
      · rw [hprio_top k hk heq]
      · dsimp only [Muller.toParity, pStar]
        split_ifs <;> omega⟩
  change (∃ p : ℕ, Even p ∧ (∃ᶠ k in atTop, M.toParity.prio (lar k) = p) ∧
      (∀ᶠ k in atTop, M.toParity.prio (lar k) ≤ p)) ↔ r.infOcc ∈ M.accept
  refine ⟨fun ⟨p, hev, hinf, hbd⟩ => ?_, fun hacc =>
    ⟨pStar, by simp only [pStar, hacc, ↓reduceIte]; exact ⟨I.card, by omega⟩, hinfStar, hbdStar⟩⟩
  rw [eq_of_limSupPrio hinf hbd hinfStar hbdStar] at hev
  by_contra hnot
  rcases by simpa only [pStar, hnot, ↓reduceIte] using hev with ⟨m, hm⟩
  omega

/-! ### Part 3: Equivalence of Finite-State Deterministic Muller, Parity, and Streett Automata -/

/-- **Deterministic Muller–parity equivalence** [GurevichHarrington1982, Thomas1997]: an ω-language
is accepted by a finite-state deterministic Muller automaton iff it is accepted by a finite-state
deterministic max-parity automaton. -/
theorem exists_muller_iff_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    (∃ (State : Type u) (_ : Finite State) (M : DA.Muller State Symbol), language M = p) ↔
    (∃ (State : Type u) (_ : Finite State) (P : DA.Parity State Symbol), language P = p) := by
  constructor
  · rintro ⟨State, _, M, rfl⟩
    have : Fintype State := Fintype.ofFinite State
    exact ⟨LARState State, inferInstance, M.toParity, M.toParity_language_eq⟩
  · rintro ⟨State, hfin, P, rfl⟩
    exact ⟨State, hfin, P.toStreett.toMuller,
      P.toStreett.toMuller_language_eq.trans P.toStreett_language_eq⟩

/-- **Deterministic Muller–Streett equivalence** [GurevichHarrington1982, Thomas1990, Thomas1997]:
an ω-language is accepted by a finite-state deterministic Muller automaton iff it is accepted by a
finite-state deterministic Streett automaton. -/
theorem exists_muller_iff_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    (∃ (State : Type u) (_ : Finite State) (M : DA.Muller State Symbol), language M = p) ↔
    (∃ (State : Type u) (_ : Finite State) (S : DA.Streett State Symbol), language S = p) := by
  constructor
  · intro h
    obtain ⟨State, hfin, P, rfl⟩ := exists_muller_iff_parity.mp h
    exact ⟨State, hfin, P.toStreett, P.toStreett_language_eq⟩
  · rintro ⟨State, hfin, S, rfl⟩
    exact ⟨State, hfin, S.toMuller, S.toMuller_language_eq⟩

/-! ### Checked Boundary Witnesses -/

private def trivialMuller : DA.Muller Unit Bool where
  tr _ _ := ()
  start := ()
  accept := {Set.univ}

private def emptyLangMuller : DA.Muller Unit Bool where
  tr _ _ := ()
  start := ()
  accept := ∅

private theorem mem_language_trivialMuller (w : ωSequence Bool) : w ∈ language trivialMuller := by
  change (trivialMuller.run w).infOcc ∈ ({Set.univ} : Set (Set Unit))
  rw [Set.mem_singleton_iff]
  ext u
  simp only [Set.mem_univ, iff_true]
  exact Filter.Frequently.of_forall fun _ => Subsingleton.elim _ _

private example (w : ωSequence Bool) : w ∈ language trivialMuller.toParity :=
  Muller.toParity_language_eq trivialMuller ▸ mem_language_trivialMuller w

private example (w : ωSequence Bool) : w ∉ language trivialMuller.toParity.compl := by
  rw [Parity.compl_language_eq, Muller.toParity_language_eq]
  exact not_not.mpr (mem_language_trivialMuller w)

private example (w : ωSequence Bool) : w ∉ language emptyLangMuller.toParity.toRabin := by
  rw [Parity.toRabin_language_eq, Muller.toParity_language_eq]
  exact Set.notMem_empty _

private example (w : ωSequence Bool) : w ∈ language trivialMuller.toParity.toStreett.toMuller := by
  rw [Streett.toMuller_language_eq, Parity.toStreett_language_eq, Muller.toParity_language_eq]
  exact mem_language_trivialMuller w

end Cslib.Automata.DA

namespace Cslib.ωLanguage

open Cslib.Automata Cslib.Automata.ωAcceptor

/-- An ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is accepted
by a finite-state deterministic max-parity automaton, combining McNaughton's theorem
(`IsRegular.iff_da_muller`) with the Gurevich–Harrington LAR construction
[GurevichHarrington1982, Thomas1997]. -/
theorem IsRegular.iff_da_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Parity State Symbol), language da = p :=
  IsRegular.iff_da_muller.trans DA.exists_muller_iff_parity

/-- An ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is accepted
by a finite-state deterministic Streett automaton, combining McNaughton's theorem
(`IsRegular.iff_da_muller`) with deterministic Streett/parity equivalence
[GurevichHarrington1982, Thomas1990, Thomas1997]. -/
theorem IsRegular.iff_da_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Streett State Symbol), language da = p :=
  IsRegular.iff_da_muller.trans DA.exists_muller_iff_streett

end Cslib.ωLanguage
