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
import Mathlib.Data.Finset.Lattice.Fold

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
    language P.toNAParity = language P :=
  ωLanguage.mem_ext fun _ => by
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
    language S.toNAStreett = language S :=
  ωLanguage.mem_ext fun _ => by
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
    (S : DA.Streett State Symbol) : language S.toMuller = language S :=
  ωLanguage.mem_ext fun _ => by
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toMuller, Set.mem_ofPred_eq,
      ωSequence.frequently_mem_iff_infOcc_inter]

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
  obtain ⟨q₀, hq₀, hq₀sup⟩ := Finset.exists_mem_eq_sup I
    ⟨r N₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀ N₀ le_rfl⟩⟩ prio
  exact ⟨I.sup prio, (Finset.mem_filter.mp hq₀).2.mono fun _ h => by rw [h, ← hq₀sup],
    Filter.eventually_atTop.mpr ⟨N₀, fun k hk =>
      Finset.le_sup (f := prio) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀ k hk⟩)⟩⟩

private theorem eq_of_limSupPrio {f : ℕ → ℕ} {p₁ p₂ : ℕ}
    (h1i : ∃ᶠ k in atTop, f k = p₁) (h1b : ∀ᶠ k in atTop, f k ≤ p₁)
    (h2i : ∃ᶠ k in atTop, f k = p₂) (h2b : ∀ᶠ k in atTop, f k ≤ p₂) : p₁ = p₂ := by
  obtain ⟨_, h1, h2⟩ := (h1i.and_eventually h2b).exists
  obtain ⟨_, h3, h4⟩ := (h2i.and_eventually h1b).exists
  omega

/-- Over a finite state space, `P.compl` recognizes `(language P)ᶜ` [Thomas1997]. -/
@[simp] theorem Parity.compl_language_eq {State Symbol : Type*} [Finite State]
    (P : DA.Parity State Symbol) : language P.compl = (language P)ᶜ := by
  refine ωLanguage.mem_ext fun xs => ?_
  obtain ⟨p, hinf, hbd⟩ := exists_limSupPrio P.prio (P.run xs)
  have hi' : ∃ᶠ k in atTop, P.prio (P.run xs k) + 1 = p + 1 := hinf.mono fun _ h => by omega
  have hb' : ∀ᶠ k in atTop, P.prio (P.run xs k) + 1 ≤ p + 1 := hbd.mono fun _ h => by omega
  exact ⟨fun ⟨_, hev', h1, h2⟩ ⟨_, hev'', h3, h4⟩ =>
      Nat.even_add_one.mp (eq_of_limSupPrio h1 h2 hi' hb' ▸ hev')
        (eq_of_limSupPrio h3 h4 hinf hbd ▸ hev''),
    fun hnot => ⟨p + 1, Nat.even_add_one.mpr fun hev => hnot ⟨p, hev, hinf, hbd⟩, hi', hb'⟩⟩

/-- Convert a deterministic max-parity automaton to a deterministic Rabin automaton on the same
state space [Thomas1997]. -/
@[expose] def Parity.toRabin {State Symbol : Type*} (P : DA.Parity State Symbol) :
    DA.Rabin State Symbol where
  toDA := P.toDA
  pairs := Set.range fun e : ℕ => ({q | P.prio q = 2 * e}, {q | 2 * e < P.prio q})

/-- `P.toRabin` recognizes the exact ω-language of `P` [Thomas1997]. -/
@[simp] theorem Parity.toRabin_language_eq {State Symbol : Type*}
    (P : DA.Parity State Symbol) : language P.toRabin = language P :=
  ωLanguage.mem_ext fun xs =>
    ⟨fun ⟨_, ⟨e, rfl⟩, hinf, hnot⟩ =>
        ⟨2 * e, ⟨e, by omega⟩, hinf, hnot.mono fun _ h => not_lt.mp h⟩,
     fun ⟨p, ⟨e, he⟩, hinf, hbd⟩ =>
        ⟨_, ⟨e, rfl⟩, (show p = 2 * e by omega) ▸ hinf,
          hbd.mono fun _ h => show ¬ 2 * e < P.prio (P.run xs _) by omega⟩⟩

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
  refine ωLanguage.mem_ext fun xs => ?_
  obtain ⟨p, hinf, hbd⟩ := exists_limSupPrio P.prio (P.run xs)
  refine ⟨fun hst => ⟨p, by_contra fun hnotEv => ?_, hinf, hbd⟩, ?_⟩
  · obtain ⟨e, rfl⟩ := Nat.not_even_iff_odd.mp hnotEv
    obtain ⟨_, hlt, hle⟩ := ((hst _ ⟨e, rfl⟩ hinf).and_eventually hbd).exists
    exact absurd hle (not_le.mpr hlt)
  · rintro ⟨_, hev', hinf', hbd'⟩ _ ⟨e, rfl⟩ hodd
    obtain ⟨_, hkodd, hle⟩ := (hodd.and_eventually hbd).exists
    have hne : 2 * e + 1 ≠ p := fun h =>
      Nat.even_add_one.mp (h ▸ eq_of_limSupPrio hinf' hbd' hinf hbd ▸ hev') ⟨e, by omega⟩
    exact hinf.mono fun _ hj =>
      show 2 * e + 1 < P.prio (P.run xs _) from hj.symm ▸ lt_of_le_of_ne (hkodd ▸ hle) hne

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

@[local grind =]
private theorem larMove_idxOf {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) (x y : State) :
    (larMove s y).perm.idxOf x =
      if x = y then 0
      else if s.perm.idxOf x < s.perm.idxOf y then s.perm.idxOf x + 1
      else s.perm.idxOf x := by
  have herase : ∀ {l : List State}, x ∈ l → y ∈ l → x ≠ y →
      (l.erase y).idxOf x = if l.idxOf x < l.idxOf y then l.idxOf x else l.idxOf x - 1 :=
    fun {l} => by
    induction l with
    | nil => exact fun h => nomatch h
    | cons a t ih =>
      intro hx hy hxy
      simp only [List.erase_cons, List.idxOf_cons, beq_iff_eq]
      by_cases hay : a = y
      · simp only [hay, hxy.symm, ↓reduceIte, Nat.not_lt_zero, Nat.succ_sub_one]
      · by_cases hxa : a = x
        · simp only [hxa, hxy, ↓reduceIte, List.idxOf_cons, beq_iff_eq, Nat.zero_lt_succ]
        · have hxt := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
          have := mt (List.idxOf_inj hxt).mp hxy
          simp only [hay, hxa, ↓reduceIte, List.idxOf_cons, beq_iff_eq,
            ih hxt ((List.mem_cons.mp hy).resolve_left (Ne.symm hay)) hxy]
          split_ifs <;> omega
  by_cases hxy : x = y
  · simp only [larMove, hxy, List.idxOf_cons_self, ↓reduceIte]
  · have := mt (List.idxOf_inj (mem_larPerm s x)).mp hxy
    simp only [larMove, List.idxOf_cons_ne _ (Ne.symm hxy),
      herase (mem_larPerm s x) (mem_larPerm s y) hxy, hxy, ↓reduceIte]
    split_ifs <;> omega

private theorem idxOf_lt_card_iff_of_lt {State : Type*} [Fintype State] [DecidableEq State]
    (s : LARState State) {I : Finset State}
    (hprec : ∀ x ∈ I, ∀ y, y ∉ I → s.perm.idxOf x < s.perm.idxOf y) (q : State) :
    s.perm.idxOf q < I.card ↔ q ∈ I := by
  have hcard (m : ℕ) : (s.perm.take m).toFinset.card = min m (Fintype.card State) := by
    rw [List.toFinset_card_of_nodup s.nodup.take, List.length_take, s.length_eq]
  have hsub : (s.perm.take I.card).toFinset = I :=
    Finset.eq_of_subset_of_card_le (fun x hx => by_contra fun hxI => by
      have h1 := (List.mem_take_iff_idxOf_lt (mem_larPerm s x)).mp (List.mem_toFinset.mp hx)
      have h2 : I ⊆ (s.perm.take (s.perm.idxOf x)).toFinset := fun z hz =>
        List.mem_toFinset.mpr
          ((List.mem_take_iff_idxOf_lt (mem_larPerm s z)).mpr (hprec z hz x hxI))
      have := (Finset.card_le_card h2).trans_eq (hcard _)
      omega) (by rw [hcard, Nat.min_eq_left (Finset.card_le_univ I)])
  rw [← List.mem_take_iff_idxOf_lt (mem_larPerm s q), ← List.mem_toFinset, hsub]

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
  have hhead : ∀ n, (M.toParity.run xs n).perm[0]'(by
      rw [(M.toParity.run xs n).length_eq]; exact Fintype.card_pos_iff.mpr ⟨M.start⟩) =
      M.run xs n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (M.tr · (xs n)) ih
  exact congrArg (fun q => larMove (M.toParity.run xs k) (M.tr q (xs k))) (hhead k)

open scoped Classical in
/-- Exactness of the Latest Appearance Record compilation: `M.toParity` accepts the exact
ω-language of `M` [GurevichHarrington1982, Thomas1997]. -/
@[simp] theorem Muller.toParity_language_eq {State Symbol : Type*} [Fintype State]
    (M : DA.Muller State Symbol) :
    language M.toParity = language M := by
  refine ωLanguage.mem_ext fun xs => ?_
  let r := M.run xs
  let lar := M.toParity.run xs
  have hlar_succ := toParity_run_succ M xs
  have hinj {s : LARState State} {a b} : s.perm.idxOf a = s.perm.idxOf b ↔ a = b :=
    List.idxOf_inj (mem_larPerm s a)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ωSequence.eventually_mem_infOcc r)
  let I : Finset State := Finset.univ.filter (· ∈ r.infOcc)
  have hI_mem {q} : q ∈ I ↔ q ∈ r.infOcc := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
  have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨r N₀, hI_mem.mpr (hN₀ N₀ le_rfl)⟩
  obtain ⟨vis, hvis⟩ : ∃ vis : State → ℕ, ∀ q ∈ r.infOcc, N₀ + 1 ≤ vis q ∧ r (vis q) = q :=
    ⟨fun q => if hq : q ∈ r.infOcc then (frequently_atTop.mp hq (N₀ + 1)).choose else 0,
      fun q hq => by
        simpa only [hq, ↓reduceDIte] using (frequently_atTop.mp hq (N₀ + 1)).choose_spec⟩
  let N₁ : ℕ := max (N₀ + 1) (I.sup vis)
  have hprefix (k : ℕ) (hk : N₁ ≤ k) (q : State) : (lar k).perm.idxOf q < I.card ↔ q ∈ I :=
    idxOf_lt_card_iff_of_lt (lar k) (fun x hx y hy =>
      Nat.le_induction
        (by grind [hlar_succ (vis x - 1), hvis x (hI_mem.mp hx)])
        (fun m _ _ => by grind [hvis x (hI_mem.mp hx), hI_mem.mpr (hN₀ (m + 1) (by grind))])
        k (le_trans (le_trans (Finset.le_sup hx) (le_max_right _ _)) hk)) q
  let pStar : ℕ := if r.infOcc ∈ M.accept then 2 * (I.card - 1) + 2 else 2 * (I.card - 1) + 1
  have hprio_top {k} (hk : N₁ + 1 ≤ k) (hhit : (lar k).hit.val = I.card - 1) :
      M.toParity.prio (lar k) = pStar := by
    have hset : {q : State | (lar k).perm.idxOf q ≤ I.card - 1} = r.infOcc :=
      Set.ext fun q => by grind [hprefix k (by omega) q]
    simp only [Muller.toParity, pStar, hhit, hset]
  have hinfStar : ∃ᶠ k in atTop, M.toParity.prio (lar k) = pStar :=
    Filter.frequently_atTop.mpr fun N => by
      let K := max N (N₁ + 1)
      have hKlen : I.card - 1 < (lar K).perm.length :=
        lt_of_lt_of_le (by omega) ((lar K).length_eq ▸ Finset.card_le_univ I)
      let z := (lar K).perm[I.card - 1]'hKlen
      have hex : ∃ t, K < t ∧ r t = z :=
        Filter.frequently_atTop.mp (hI_mem.mp ((hprefix K (by omega) z).mp
          (by rw [(lar K).nodup.idxOf_getElem _ hKlen]; omega))) (K + 1)
      have hstay : ∀ n, K ≤ n → n < Nat.find hex → (lar n).perm.idxOf z = I.card - 1 := fun n hn =>
        Nat.le_induction (fun _ => (lar K).nodup.idxOf_getElem _ hKlen) (fun m hm ih hlt => by
          grind [ih (by omega), Nat.find_min hex hlt,
            (hprefix m (by omega) (r (m + 1))).mpr (hI_mem.mpr (hN₀ _ (by omega)))]) n hn
      have ht := Nat.find_spec hex
      refine ⟨Nat.find hex, by omega, hprio_top (by omega) ?_⟩
      grind [larMove, hlar_succ (Nat.find hex - 1), hstay (Nat.find hex - 1) (by omega) (by omega)]
  have hbdStar : ∀ᶠ k in atTop, M.toParity.prio (lar k) ≤ pStar :=
    Filter.eventually_atTop.mpr ⟨N₁ + 1, fun k hk => by
      have hle : (lar k).hit.val ≤ I.card - 1 := by
        grind [larMove, hlar_succ (k - 1),
          (hprefix (k - 1) (by omega) (r k)).mpr (hI_mem.mpr (hN₀ k (by omega)))]
      exact (Nat.eq_or_lt_of_le hle).elim (fun h => (hprio_top hk h).le) fun _ => by
        grind [Muller.toParity]⟩
  refine ⟨fun ⟨p, hev, hinf, hbd⟩ => by_contra fun hnot =>
      Nat.even_add_one.mp (by simpa only [eq_of_limSupPrio hinf hbd hinfStar hbdStar, pStar,
        show r.infOcc ∉ M.accept from hnot, ↓reduceIte] using hev) ⟨I.card - 1, by omega⟩,
    fun hacc => ⟨pStar, by
      simpa only [pStar, show r.infOcc ∈ M.accept from hacc, ↓reduceIte] using
        show Even (2 * (I.card - 1) + 2) from ⟨I.card, by omega⟩, hinfStar, hbdStar⟩⟩

/-! ### Part 3: Equivalence of Finite-State Deterministic Muller, Parity, and Streett Automata -/

/-- **Deterministic Muller–parity equivalence** [GurevichHarrington1982, Thomas1997]: an ω-language
is accepted by a finite-state deterministic Muller automaton iff it is accepted by a finite-state
deterministic max-parity automaton. -/
theorem exists_muller_iff_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    (∃ (State : Type u) (_ : Finite State) (M : DA.Muller State Symbol), language M = p) ↔
    (∃ (State : Type u) (_ : Finite State) (P : DA.Parity State Symbol), language P = p) :=
  ⟨fun ⟨State, _, M, hM⟩ =>
    letI : Fintype State := Fintype.ofFinite State
    ⟨LARState State, inferInstance, M.toParity, M.toParity_language_eq.trans hM⟩,
   fun ⟨State, hfin, P, hP⟩ =>
    ⟨State, hfin, P.toStreett.toMuller,
      (P.toStreett.toMuller_language_eq.trans P.toStreett_language_eq).trans hP⟩⟩

/-- **Deterministic Muller–Streett equivalence** [GurevichHarrington1982, Thomas1990, Thomas1997]:
an ω-language is accepted by a finite-state deterministic Muller automaton iff it is accepted by a
finite-state deterministic Streett automaton. -/
theorem exists_muller_iff_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    (∃ (State : Type u) (_ : Finite State) (M : DA.Muller State Symbol), language M = p) ↔
    (∃ (State : Type u) (_ : Finite State) (S : DA.Streett State Symbol), language S = p) :=
  ⟨fun h =>
    let ⟨State, hfin, P, hP⟩ := exists_muller_iff_parity.mp h
    ⟨State, hfin, P.toStreett, P.toStreett_language_eq.trans hP⟩,
   fun ⟨State, hfin, S, hS⟩ => ⟨State, hfin, S.toMuller, S.toMuller_language_eq.trans hS⟩⟩

/-! ### Checked Boundary Witnesses -/

private def trivialMuller : DA.Muller Unit Bool where
  tr _ _ := ()
  start := ()
  accept := {Set.univ}

private def emptyLangMuller : DA.Muller Unit Bool where
  tr _ _ := ()
  start := ()
  accept := ∅

private theorem mem_language_trivialMuller (w : ωSequence Bool) : w ∈ language trivialMuller :=
  Set.ext fun _ => by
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
