/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Automata.NA.Map

/-!
# Nondeterministic ω-Automata Acceptance Hierarchy, Co-Büchi Separation, and Lasso Emptiness

Extends `Cslib.Automata.NA` and `Cslib.ωLanguage.IsRegular` with the classical ω-automata
acceptance hierarchy, dual co-Büchi separation, sharp bounded-lasso emptiness, and computable
Boolean nonemptiness decision [Buchi1962, Thomas1990]:

1. **Acceptance conditions extending `Cslib.Automata.NA`:** `NA.GenBuchi` (with counting
   compilation `GenBuchi.toBuchi` forwarding computable `Decidable` instances), `NA.CoBuchi`
   (with `2 * |Q|` compilation `CoBuchi.toBuchi`), `NA.Parity`, `NA.Rabin` (using the
   `(accept, reject)` pair convention and `Set (Set State × Set State)` collection matching
   upstream `DA.Rabin`, together with `DA.Rabin.toNARabin`), and `NA.Streett`,
   complementing `NA.Buchi` and `NA.Muller`.
2. **Nondeterministic equivalence across the hierarchy:** `ωLanguage.IsRegular` coincides with
   finite-state acceptance by `NA.GenBuchi`, `NA.Parity`, `NA.Rabin`, `NA.Streett`, and
   `NA.Muller` (`IsRegular.iff_na_*`).
3. **Dual separation `DA.Buchi ⊈ NA.CoBuchi` (hence `NA.CoBuchi ⊊ NA.Buchi`):**
   `coBuchi_strict_separation` shows `{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is
   accepted by a 2-state `DA.Buchi`, yet by no finite-state `NA.CoBuchi`, dual to the classical
   deterministic Büchi example excluding the eventually-`b` language from all ω-limits
   ([Thomas1990], Example 4.2, p. 148), which motivates `IsRegular.not_da_buchi`. From the Lean
   results (`coBuchi_strict_separation`, `NA.CoBuchi.toBuchi_language_eq`, and
   `DA.Buchi.toNABuchi_language_eq`), `NA.CoBuchi ⊊ NA.Buchi`, while finite-state `NA.CoBuchi`
   and `DA.Buchi` are incomparable and correspond under pointwise language complementation
   (`exists_na_coBuchi_iff_compl_da_buchi`; they intersect, e.g. on the universal language).
4. **Sharp bounded-lasso emptiness and computable decision:** `NA.Buchi.nonempty_iff_bounded_lasso`
   (`|u| < |Q|`, `1 ≤ |v| ≤ |Q|`) and `NA.Buchi.decideNonempty` with exact soundness and
   completeness (`NA.Buchi.decideNonempty_eq_true_iff`).

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

namespace Cslib.ωSequence

/-- Infinite periodic repetition `v^ω` of a nonempty finite word `v`. -/
@[expose] def cycle {α : Type*} (v : List α) (hv : v ≠ []) : ωSequence α :=
  ⟨fun i => v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv))⟩

/-- Indexing into `ωSequence.cycle v hv` reduces modulo `v.length`. -/
@[simp] theorem get_cycle {α : Type*} (v : List α) (hv : v ≠ []) (i : ℕ) :
    cycle v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv)) := rfl

/-- Over a finite type, an ω-sequence visits `F` infinitely often iff `ss.infOcc ∩ F` is
nonempty. -/
theorem frequently_mem_iff_infOcc_inter {State : Type*} [Finite State]
    (ss : ωSequence State) (F : Set State) :
    (∃ᶠ k in atTop, ss k ∈ F) ↔ (ss.infOcc ∩ F).Nonempty := by
  rw [ωSequence.frequently_in_finite_type]
  exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩⟩

/-- Eventually every position of an ω-sequence over a finite type belongs to its infinity set. -/
theorem eventually_mem_infOcc {State : Type*} [Finite State] (ss : ωSequence State) :
    ∀ᶠ k in atTop, ss k ∈ ss.infOcc := by
  by_contra h
  obtain ⟨q, hqinf, hqnot⟩ := (frequently_mem_iff_infOcc_inter ss ss.infOccᶜ).mp
    (Filter.not_eventually.mp h)
  exact hqnot hqinf

end Cslib.ωSequence

namespace Cslib.LTS

open ωSequence

private def LayeredPath {State Symbol : Type*} (lts : LTS State Symbol) (w : ωSequence Symbol)
    (P : ℕ → Set State) : ℕ → State → ℕ → Prop
  | k, q, 0 => q ∈ P k
  | k, q, d + 1 => q ∈ P k ∧ ∃ q', lts.Tr q (w k) q' ∧ LayeredPath lts w P (k + 1) q' d

/-- **Finite-state König lemma for layered transition systems:** if each layer `P k` is nonempty
and every state in `P (k + 1)` has a `w k`-predecessor in `P k`, then `lts` admits an infinite
execution on `w` staying inside `P`. -/
theorem exists_omegaExecution_in_pred_closed {State Symbol : Type*} [Finite State]
    (lts : LTS State Symbol) (w : ωSequence Symbol) (P : ℕ → Set State)
    (hne : ∀ k, (P k).Nonempty)
    (hpred : ∀ k q', q' ∈ P (k + 1) → ∃ q ∈ P k, lts.Tr q (w k) q') :
    ∃ ρ : ωSequence State, (∀ k, ρ k ∈ P k) ∧ lts.OmegaExecution ρ w := by
  classical
  have hmono : ∀ {d₁ d₂ k q},
      d₁ ≤ d₂ → LayeredPath lts w P k q d₂ → LayeredPath lts w P k q d₁ := fun {d₁} => by
    induction d₁ with
    | zero => rintro (_ | _) _ _ _ h <;> first | exact h | exact h.1
    | succ _ ih =>
      rintro (_ | _) _ _ hle h
      · omega
      · exact ⟨h.1, h.2.choose, h.2.choose_spec.1, ih (by omega) h.2.choose_spec.2⟩
  have hfin {k} {Q : State → Prop} (hex : ∀ d, ∃ q, Q q ∧ LayeredPath lts w P k q d) :
      ∃ q, Q q ∧ ∀ d, LayeredPath lts w P k q d := by
    choose f hfQ hfP using hex
    obtain ⟨q, -, hinf⟩ :=
      (frequently_in_finite_type (s := univ) (xs := ⟨f⟩)).mp (.of_forall fun _ => trivial)
    obtain ⟨d₀, -, hd₀⟩ := frequently_atTop.mp hinf 0
    refine ⟨q, hd₀ ▸ hfQ d₀, fun d => ?_⟩
    obtain ⟨d', hd', hfd'⟩ := frequently_atTop.mp hinf d
    exact hmono hd' (hfd' ▸ hfP d')
  have hex : ∀ d k, ∃ q ∈ P k, LayeredPath lts w P k q d := fun d => by
    induction d with
    | zero => exact fun k => (hne k).imp fun _ h => ⟨h, h⟩
    | succ _ ih =>
      intro k
      obtain ⟨q', hq', hp⟩ := ih (k + 1)
      obtain ⟨q, hq, ht⟩ := hpred k q' hq'
      exact ⟨q, hq, hq, q', ht, hp⟩
  obtain ⟨q₀, -, hq₀⟩ := hfin (fun d => hex d 0)
  have hstep (k : ℕ) (s : {q : State // ∀ d, LayeredPath lts w P k q d}) :
      ∃ q', lts.Tr s.val (w k) q' ∧ ∀ d, LayeredPath lts w P (k + 1) q' d :=
    hfin fun d => let ⟨_, q', htr, hr⟩ := s.property (d + 1)
      ⟨q', htr, hr⟩
  let seq : (k : ℕ) → {q : State // ∀ d, LayeredPath lts w P k q d} :=
    Nat.rec ⟨q₀, hq₀⟩ fun k prev =>
      ⟨Classical.choose (hstep k prev), (Classical.choose_spec (hstep k prev)).2⟩
  exact ⟨⟨fun k => (seq k).val⟩, fun k => (seq k).property 0,
    fun k => (Classical.choose_spec (hstep k (seq k))).1⟩

end Cslib.LTS

namespace Cslib.Automata.NA

open ωSequence ωLanguage ωAcceptor

/-! ### Part 1: Generalized Büchi, co-Büchi, parity, Rabin, and Streett automata -/

/-- Nondeterministic generalized Büchi automaton (NGBA) with acceptance family
`accept : Index → Set State`. -/
structure GenBuchi (State Index Symbol : Type*) extends NA State Symbol where
  /-- Indexed family of acceptance sets, each visited infinitely often by an accepting run. -/
  accept : Index → Set State

namespace GenBuchi

/-- An infinite run of a generalized Büchi automaton is accepting iff every acceptance set is
visited infinitely often. -/
@[simp]
instance {State Index Symbol : Type*} : ωAcceptor (GenBuchi State Index Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧ ∀ i : Index, ∃ᶠ k in atTop, ss k ∈ a.accept i

/-- Counting compilation of a `k`-condition NGBA into an equivalent NBA on `State × Fin (k + 1)`
(uniform across `k = 0` and `k ≥ 1`, computable when `G`'s fields are decidable)
[Thomas1990]. -/
@[expose] def toBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) : NA.Buchi (State × Fin (k + 1)) Symbol where
  Tr s a s' := G.Tr s.1 a s'.1 ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0
  start := {s | s.1 ∈ G.start ∧ s.2.val = 0}
  accept := {s | s.2.val = k}

instance instDecidableMemStartToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) [DecidablePred (· ∈ G.start)] :
    DecidablePred (· ∈ G.toBuchi.start) := fun s =>
  decidable_of_iff (s.1 ∈ G.start ∧ s.2.val = 0) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance instDecidableMemAcceptToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) :
    DecidablePred (· ∈ G.toBuchi.accept) := fun s =>
  decidable_of_iff (s.2.val = k) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance instDecidableTrToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) [∀ s a t, Decidable (G.Tr s a t)]
    [∀ i, DecidablePred (· ∈ G.accept i)] (s : State × Fin (k + 1)) (a : Symbol)
    (s' : State × Fin (k + 1)) : Decidable (G.toBuchi.Tr s a s') :=
  inferInstanceAs (Decidable (G.Tr s.1 a s'.1 ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0))

/-- Exact equivalence of `GenBuchi.toBuchi` for every `k : ℕ` [Thomas1990]. -/
@[simp] theorem toBuchi_language_eq {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) : language G.toBuchi = language G := by
  classical
  refine ωLanguage.mem_ext fun xs =>
    ⟨fun ⟨R, ⟨h0, hstep⟩, hinf⟩ => ?_, fun ⟨ss, ⟨h0, hstep⟩, hinf⟩ => ?_⟩
  · refine ⟨R.map Prod.fst, ⟨h0.1, fun n => (hstep n).1⟩, fun i => frequently_atTop.mpr fun N => ?_⟩
    obtain ⟨m₁, hm₁, (hcm₁ : (R m₁).2.val = k)⟩ := frequently_atTop.mp hinf N
    have h0' : (R (m₁ + 1)).2.val = 0 := by
      simpa only [show ¬ (R m₁).2.val < k by omega, ↓reduceDIte] using (hstep m₁).2
    obtain ⟨m₂, hm₂, (hcm₂ : (R m₂).2.val = k)⟩ := frequently_atTop.mp hinf (m₁ + 1)
    have hex : ∃ t, m₁ + 1 ≤ t ∧ i.val < (R t).2.val := ⟨m₂, hm₂, by omega⟩
    obtain ⟨ht1, hgt⟩ := Nat.find_spec hex
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (by omega)
    have hs1 : m₁ + 1 ≤ s := by_contra fun _ => by grind
    have hle : (R s).2.val ≤ i.val := by grind [Nat.find_min hex (show s < Nat.find hex by omega)]
    have hlt : (R s).2.val < k := lt_of_le_of_lt hle i.isLt
    have htr := (hstep s).2
    simp only [hlt, ↓reduceDIte] at htr
    rcases htr with ⟨hacc, _⟩ | ⟨_, _⟩
    · exact ⟨s, by omega, (Fin.ext (by grind) : (⟨(R s).2.val, hlt⟩ : Fin k) = i) ▸ hacc⟩
    · grind
  · let nextC (n : ℕ) (c : Fin (k + 1)) : Fin (k + 1) :=
      if h : c.val < k then
        if ss n ∈ G.accept ⟨c.val, h⟩ then ⟨c.val + 1, Nat.succ_lt_succ h⟩ else c
      else ⟨0, Nat.zero_lt_succ k⟩
    let c : ℕ → Fin (k + 1) := Nat.rec ⟨0, Nat.zero_lt_succ k⟩ nextC
    have hc_lt {m} (hm : (c m).val < k) :
        (c (m + 1)).val = if ss m ∈ G.accept ⟨(c m).val, hm⟩ then (c m).val + 1 else (c m).val := by
      change (nextC m (c m)).val = _
      simp only [nextC, hm, ↓reduceDIte]
      split_ifs <;> rfl
    refine ⟨⟨fun n => (ss n, c n)⟩, ⟨⟨h0, rfl⟩, fun n => ⟨hstep n, ?_⟩⟩,
      frequently_atTop.mpr fun N => by_contra fun hno => ?_⟩
    · simp only [ωSequence.get_fun]
      split_ifs with hlt
      · rw [hc_lt hlt]
        split_ifs with hacc
        · exact .inl ⟨hacc, rfl⟩
        · exact .inr ⟨hacc, rfl⟩
      · change (nextC n (c n)).val = 0
        simp only [nextC, hlt, ↓reduceDIte]
    · have hlt {m} (hm : N ≤ m) : (c m).val < k :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (c m).isLt) fun heq => hno ⟨m, hm, heq⟩
      have hex : ∃ v, ∃ m ≥ N, k - (c m).val = v := ⟨_, N, le_rfl, rfl⟩
      obtain ⟨m₀, hm₀, hm₀eq⟩ := Nat.find_spec hex
      have hmax {m} (hm : N ≤ m) : (c m).val ≤ (c m₀).val := by
        grind [hm₀eq ▸ Nat.find_min' hex ⟨m, hm, rfl⟩, hlt hm, hlt hm₀]
      have hconst (m : ℕ) (hm : m₀ ≤ m) : (c m).val = (c m₀).val :=
        Nat.le_induction rfl (fun m _ _ => by
          grind [hmax (show N ≤ m + 1 by omega), hc_lt (hlt (by omega))]) m hm
      obtain ⟨t, ht, hacc⟩ := frequently_atTop.mp (hinf ⟨(c m₀).val, hlt hm₀⟩) m₀
      have hlt_t := hlt (show N ≤ t by omega)
      have hacc' : ss t ∈ G.accept ⟨(c t).val, hlt_t⟩ :=
        (Fin.ext (hconst t ht) : (⟨(c t).val, hlt_t⟩ : Fin k) = ⟨(c m₀).val, hlt hm₀⟩).symm ▸ hacc
      grind [hc_lt hlt_t, hconst t ht, hmax (show N ≤ t + 1 by omega)]

end GenBuchi

/-- Nondeterministic co-Büchi automaton: accepts iff some run eventually stays in `safe`. -/
structure CoBuchi (State Symbol : Type*) extends NA State Symbol where
  /-- Safe state set within which an accepting run must eventually remain. -/
  safe : Set State

namespace CoBuchi

/-- An infinite run of a co-Büchi automaton is accepting iff it eventually stays in `safe`. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (CoBuchi State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧ ∀ᶠ k in atTop, ss k ∈ a.safe

/-- Compile a co-Büchi automaton on `State` to an equivalent NBA on `State × Bool`
(`2 * |Q|` states) [Thomas1990]. -/
@[expose] def toBuchi {State Symbol : Type*} (C : CoBuchi State Symbol) :
    NA.Buchi (State × Bool) Symbol where
  Tr s a s' := C.Tr s.1 a s'.1 ∧
    if s.2 = false then s'.2 = false ∨ s'.1 ∈ C.safe else s'.2 = true ∧ s'.1 ∈ C.safe
  start := {s | s.1 ∈ C.start ∧ (s.2 = false ∨ s.1 ∈ C.safe)}
  accept := {s | s.2 = true ∧ s.1 ∈ C.safe}

/-- `C.toBuchi` accepts the exact ω-language of `C` [Thomas1990]. -/
@[simp] theorem toBuchi_language_eq {State Symbol : Type*} (C : CoBuchi State Symbol) :
    language C.toBuchi = language C := by
  refine ωLanguage.mem_ext fun xs =>
    ⟨fun ⟨R, ⟨h0, hstep⟩, hinf⟩ => ?_, fun ⟨ss, ⟨h0, hstep⟩, hsafe⟩ => ?_⟩
  · obtain ⟨N, -, hNtrue, hNsafe⟩ := frequently_atTop.mp hinf 0
    have hstay : ∀ k ≥ N, (R k).2 = true ∧ (R k).1 ∈ C.safe := fun k hk =>
      Nat.le_induction ⟨hNtrue, hNsafe⟩
        (fun k _ ih => by simpa only [ih.1, Bool.true_eq_false, ↓reduceIte] using (hstep k).2) k hk
    exact ⟨R.map Prod.fst, ⟨h0.1, fun n => (hstep n).1⟩,
      eventually_atTop.mpr ⟨N, fun k hk => (hstay k hk).2⟩⟩
  · obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
    refine ⟨⟨fun n => (ss n, decide (N ≤ n))⟩, ⟨⟨h0, ?_⟩, fun n => ⟨hstep n, ?_⟩⟩,
      frequently_atTop.mpr fun M => ⟨max M N, le_max_left _ _,
        decide_eq_true (le_max_right _ _), hsafe _ (le_max_right _ _)⟩⟩
    · exact (em (N ≤ 0)).elim (fun h => .inr (hsafe 0 h)) (fun h => .inl (decide_eq_false h))
    · simp only [ωSequence.get_fun]
      split_ifs with h1
      · exact (em (N ≤ n + 1)).elim (fun h => .inr (hsafe _ h)) (fun h => .inl (decide_eq_false h))
      · have := of_decide_eq_true (Bool.eq_true_of_not_eq_false h1)
        exact ⟨decide_eq_true (by omega), hsafe _ (by omega)⟩

end CoBuchi

/-- Nondeterministic max-parity automaton with priority map `prio : State → ℕ`. -/
structure Parity (State Symbol : Type*) extends NA State Symbol where
  /-- Priority of each state (accepts when the maximum infinitely-occurring priority is even). -/
  prio : State → ℕ

namespace Parity

/-- An infinite run of a max-parity automaton is accepting iff some even priority occurs
infinitely often and dominates all priorities eventually. -/
@[simp, scoped grind =]
instance {State Symbol : Type*} : ωAcceptor (Parity State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∃ p : ℕ, Even p ∧ (∃ᶠ k in atTop, a.prio (ss k) = p) ∧ (∀ᶠ k in atTop, a.prio (ss k) ≤ p)

end Parity

/-- Nondeterministic Rabin automaton with `(accept, reject)` acceptance pairs, matching
`Cslib.Automata.DA.Rabin`. -/
structure Rabin (State Symbol : Type*) extends NA State Symbol where
  /-- The set of `(accept, reject)` pairs: accepts if some pair visits `accept` infinitely often
  and avoids `reject` eventually. -/
  pairs : Set (Set State × Set State)

namespace Rabin

/-- An infinite run of a Rabin automaton is accepting iff there exists an `(accept, reject)` pair
such that the states in `accept` appear infinitely often and the states in `reject` cease to appear
from some point onward. -/
@[simp, scoped grind =]
instance {State Symbol : Type*} : ωAcceptor (Rabin State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∃ p ∈ a.pairs, let ⟨accept, reject⟩ := p
      (∃ᶠ k in atTop, ss k ∈ accept) ∧
      (∀ᶠ k in atTop, ss k ∉ reject)

end Rabin

/-- Nondeterministic Streett automaton with fairness pairs `(req, grant)`, matching
`Cslib.Automata.DA.Streett`. -/
structure Streett (State Symbol : Type*) extends NA State Symbol where
  /-- The set of `(req, grant)` fairness pairs: every pair satisfies that visiting `req`
  infinitely often implies visiting `grant` infinitely often. -/
  pairs : Set (Set State × Set State)

namespace Streett

/-- An infinite run of a Streett automaton is accepting iff every pair `(req, grant)` visits
`grant` infinitely often whenever it visits `req` infinitely often. -/
@[simp, scoped grind =]
instance {State Symbol : Type*} : ωAcceptor (Streett State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∀ p ∈ a.pairs, (∃ᶠ k in atTop, ss k ∈ p.1) → (∃ᶠ k in atTop, ss k ∈ p.2)

end Streett

/-! ### Part 2: Translations across the nondeterministic acceptance hierarchy -/

private theorem buchi_to_rabin {State Symbol : Type*} (A : Buchi State Symbol) :
    ∃ R : Rabin State Symbol, language R = language A := by
  refine ⟨⟨A.toNA, {(A.accept, ∅)}⟩, ωLanguage.mem_ext fun _ => ?_⟩
  exact ⟨fun ⟨ss, hr, _, hp, hi, _⟩ => ⟨ss, hr, by rwa [Set.mem_singleton_iff.mp hp] at hi⟩,
    fun ⟨ss, hr, hi⟩ => ⟨ss, hr, (A.accept, ∅), rfl, hi, .of_forall fun _ => Set.notMem_empty _⟩⟩

private theorem rabin_to_muller {State Symbol : Type*} [Finite State] (R : Rabin State Symbol) :
    ∃ M : Muller State Symbol, language M = language R := by
  refine ⟨⟨R.toNA, {S | ∃ p ∈ R.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2}⟩,
    ωLanguage.mem_ext fun _ => ?_⟩
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, Set.mem_ofPred_eq, ← Filter.not_frequently,
    frequently_mem_iff_infOcc_inter, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]

private theorem muller_to_isRegular {State : Type} [Finite State] {Symbol : Type*}
    (M : Muller State Symbol) : (language M).IsRegular := by
  classical
  have : Fintype State := Fintype.ofFinite State
  let e := Fintype.equivFin State
  let Acc := {F : Finset State // (F : Set State) ∈ M.accept}
  let G : GenBuchi (State × Acc × Bool) (Fin (Fintype.card State)) Symbol :=
    { Tr s a s' := M.Tr s.1 a s'.1 ∧ s'.2.1 = s.2.1 ∧
        (s.2.2 = true → s'.2.2 = true) ∧ (s'.2.2 = true → s'.1 ∈ s'.2.1.val)
      start := {s | s.1 ∈ M.start ∧ s.2.2 = false}
      accept i := {s | s.2.2 = true ∧ (e.symm i ∈ s.2.1.val → s.1 = e.symm i)} }
  refine ⟨_, inferInstance, G.toBuchi, ?_⟩
  rw [GenBuchi.toBuchi_language_eq]
  refine ωLanguage.mem_ext fun xs =>
    ⟨fun ⟨R, ⟨h0, hstep⟩, hinf⟩ => ?_, fun ⟨ss, ⟨h0, hstep⟩, htable⟩ => ?_⟩
  · have hF : ∀ k, (R k).2.1 = (R 0).2.1 := Nat.rec rfl fun k ih => (hstep k).2.1.trans ih
    obtain ⟨N₀, -, hN₀, -⟩ :=
      frequently_atTop.mp (hinf ⟨0, Fintype.card_pos_iff.mpr ⟨(R 0).1⟩⟩) 0
    have htrue : ∀ k ≥ N₀, (R k).2.2 = true := fun k hk =>
      Nat.le_induction hN₀ (fun k _ ih => (hstep k).2.2.1 ih) k hk
    have hinf_eq : (R.map Prod.fst).infOcc = ((R 0).2.1.val : Set State) := Set.ext fun x =>
      ⟨fun hx => by
        obtain ⟨k, hk, hkx⟩ := frequently_atTop.mp hx (N₀ + 1)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
        exact hkx ▸ hF (k + 1) ▸ (hstep k).2.2.2 (htrue (k + 1) (by omega)),
       fun hx => frequently_atTop.mpr fun N => by
        obtain ⟨k, hk, -, hacc⟩ := frequently_atTop.mp (hinf (e x)) N
        have hx' : e.symm (e x) ∈ (R k).2.1.val := by
          simpa only [hF k, Equiv.symm_apply_apply] using Finset.mem_coe.mp hx
        exact ⟨k, hk, by simpa only [ωSequence.get_map, Equiv.symm_apply_apply] using hacc hx'⟩⟩
    exact ⟨R.map Prod.fst, ⟨h0.1, fun k => (hstep k).1⟩, hinf_eq ▸ (R 0).2.1.property⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_mem_infOcc ss)
    let F : Finset State := univ.filter (· ∈ ss.infOcc)
    have hFset : (F : Set State) = ss.infOcc := Set.ext fun _ => by
      simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hFacc : (F : Set State) ∈ M.accept := hFset ▸ htable
    refine ⟨⟨fun n => (ss n, ⟨F, hFacc⟩, decide (N₀ + 1 ≤ n))⟩,
      ⟨⟨h0, decide_eq_false (by omega)⟩, fun k => ⟨hstep k, rfl,
        fun h => decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true h)),
        fun h => Finset.mem_coe.mp
          (hFset.symm ▸ hN₀ (k + 1) (Nat.le_of_succ_le (of_decide_eq_true h)))⟩⟩,
      fun i => frequently_atTop.mpr fun N =>
        if hmem : e.symm i ∈ F then
          let ⟨k, hk, hkx⟩ := frequently_atTop.mp
            (show e.symm i ∈ ss.infOcc from hFset ▸ Finset.mem_coe.mpr hmem) (max N (N₀ + 1))
          ⟨k, le_trans (le_max_left _ _) hk,
            decide_eq_true (le_trans (le_max_right _ _) hk), fun _ => hkx⟩
        else ⟨max N (N₀ + 1), le_max_left _ _, decide_eq_true (le_max_right _ _), (hmem · |>.elim)⟩⟩

/-! ### Part 3: Sharp bounded-lasso emptiness and computable decision for `NA.Buchi` -/

private theorem exists_short_mTr {State Symbol : Type*} [Fintype State]
    (lts : LTS State Symbol) {q₀ qf : State} {u : List Symbol} (h : lts.MTr q₀ u qf) :
    ∃ u' : List Symbol, u'.length < Fintype.card State ∧ lts.MTr q₀ u' qf := by
  classical
  have hsplit : ∀ {q u q'}, lts.MTr q u q' → ∃ s : Fin (u.length + 1) → State,
      ∀ k : Fin (u.length + 1),
        lts.MTr q (u.take k.val) (s k) ∧ lts.MTr (s k) (u.drop k.val) q' := by
    intro q u q' hu
    induction hu with
    | @refl s =>
      exact ⟨fun _ => s, fun _ => by simp only [List.take_nil, List.drop_nil]; exact ⟨.refl, .refl⟩⟩
    | @stepL s1 a s2 us s3 htr hrest ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨Fin.cons s1 s, Fin.cases ⟨.refl, .stepL htr hrest⟩ fun k => ?_⟩
      exact ⟨.stepL htr (hs k).1, (hs k).2⟩
  have hex : ∃ n : ℕ, ∃ u' : List Symbol, u'.length = n ∧ lts.MTr q₀ u' qf := ⟨u.length, u, rfl, h⟩
  obtain ⟨u', hu'len, hu'mTr⟩ := Nat.find_spec hex
  refine ⟨u', by_contra fun hge => ?_, hu'mTr⟩
  obtain ⟨s, hs⟩ := hsplit hu'mTr
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt s (by simp only [Fintype.card_fin]; omega)
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (u'.length + 1), a.val < b.val ∧ s a = s b :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (fun h => ⟨i, j, h, hfeq⟩)
      (fun h => ⟨j, i, h, hfeq.symm⟩)
  have hlt : (u'.take a.val ++ u'.drop b.val).length < Nat.find hex := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  exact Nat.find_min hex hlt ⟨_, rfl, (hs a).1.comp lts (heq ▸ (hs b).2)⟩

private theorem lasso_mem_of_mTr {State Symbol : Type*} (A : Buchi State Symbol)
    {q₀ qf : State} (hq₀ : q₀ ∈ A.start) (hqf : qf ∈ A.accept)
    {u v : List Symbol} (hv : v ≠ []) (hu : A.MTr q₀ u qf) (hvMTr : A.MTr qf v qf) :
    u ++ω ωSequence.cycle v hv ∈ language A := by
  obtain ⟨sV, hV⟩ := LTS.Execution.of_mTr hvMTr
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let rv : ωSequence State :=
    ⟨fun k => sV[k % v.length]'(by have := hV.length; have := Nat.mod_lt k hvpos; omega)⟩
  have hrv : A.OmegaExecution rv (ωSequence.cycle v hv) := fun k => by
    have hd : k % v.length < v.length := Nat.mod_lt k hvpos
    have htr := hV.trans (k % v.length) hd
    have hnext : rv (k + 1) = sV[k % v.length + 1]'(by have := hV.length; omega) := by
      simp only [rv, ωSequence.get_fun, show (k + 1) % v.length = (k % v.length + 1) % v.length by
        rw [Nat.add_mod (k % v.length), Nat.mod_mod, ← Nat.add_mod]]
      by_cases h1 : k % v.length + 1 < v.length
      · simp only [Nat.mod_eq_of_lt h1]
      · have heq : k % v.length + 1 = v.length := by omega
        simp only [heq, Nat.mod_self, hV.start, hV.last']
    simpa only [rv, ωSequence.get_fun, ωSequence.get_cycle, hnext] using htr
  obtain ⟨r, hrexec, hr0, -, hrdrop⟩ := hrv.append hu hV.start
  refine ⟨r, ⟨hr0 ▸ hq₀, hrexec⟩, frequently_atTop.mpr fun N =>
    ⟨u.length + N * v.length, by have := Nat.le_mul_of_pos_right N hvpos; omega, ?_⟩⟩
  have h1 : r (u.length + N * v.length) = rv (N * v.length) := by
    rw [← hrdrop, ωSequence.get_drop]
  simpa only [h1, rv, ωSequence.get_fun, Nat.mul_mod_left, hV.start] using hqf

private theorem exists_lasso_mTr_of_nonempty {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) (h : (language A).toSet.Nonempty) :
    ∃ (q₀ qf : State) (u v : List Symbol), q₀ ∈ A.start ∧ qf ∈ A.accept ∧ v ≠ [] ∧
      u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
      A.MTr q₀ u qf ∧ A.MTr qf v qf := by
  obtain ⟨xs, ss, ⟨h0, hstep⟩, hinf⟩ := h
  obtain ⟨qf, hqinf, hqf⟩ := (frequently_mem_iff_infOcc_inter ss A.accept).mp hinf
  obtain ⟨i₁, -, hi₁⟩ := frequently_atTop.mp hqinf 0
  obtain ⟨i₂, hi₂ge, hi₂⟩ := frequently_atTop.mp hqinf (i₁ + 1)
  obtain ⟨u, hulen, huMTr⟩ := exists_short_mTr A.toLTS (hi₁ ▸ hstep.extract_mTr (Nat.zero_le i₁))
  obtain ⟨v₁, hv₁len, hv₁MTr⟩ := exists_short_mTr A.toLTS (hi₂ ▸ hstep.extract_mTr hi₂ge)
  exact ⟨ss 0, qf, u, xs i₁ :: v₁, h0, hqf, List.cons_ne_nil _ _, hulen,
    by simp only [List.length_cons]; omega, huMTr, .stepL (hi₁ ▸ hstep i₁) hv₁MTr⟩

namespace Buchi

/-- Sharp bounded-lasso emptiness theorem: a finite-state NBA is nonempty iff it accepts a lasso
word `u ++ω v^ω` with `|u| < |Q|` and `1 ≤ |v| ≤ |Q|` [Buchi1962, Thomas1990]. -/
theorem nonempty_iff_bounded_lasso {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) :
    (language A).toSet.Nonempty ↔
      ∃ (u v : List Symbol) (hv : v ≠ []),
        u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
        u ++ω ωSequence.cycle v hv ∈ language A :=
  ⟨fun hne =>
    let ⟨_, _, u, v, hq₀, hqf, hv, hulen, hvlen, huMTr, hvMTr⟩ := exists_lasso_mTr_of_nonempty A hne
    ⟨u, v, hv, hulen, hvlen, lasso_mem_of_mTr A hq₀ hqf hv huMTr hvMTr⟩,
   fun ⟨u, v, hv, _, _, hmem⟩ => ⟨u ++ω ωSequence.cycle v hv, hmem⟩⟩

private theorem mem_reachStep_iterate_iff {State Symbol : Type*} [Fintype State]
    [DecidableEq State] [Fintype Symbol] (A : Buchi State Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] (m : ℕ) (S : Finset State) (q' : State) :
    q' ∈ (fun R => R ∪ univ.filter fun q'' => ∃ q ∈ R, ∃ a : Symbol, A.Tr q a q'')^[m] S ↔
      ∃ q ∈ S, ∃ u : List Symbol, u.length ≤ m ∧ A.MTr q u q' := by
  induction m generalizing q' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero, List.length_eq_zero_iff,
      exists_eq_left, LTS.MTr.nil_iff]
    exact ⟨fun h => ⟨q', h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim (fun hp => let ⟨q, hqS, u, hl, hm⟩ := (ih q').mp hp
        ⟨q, hqS, u, Nat.le_succ_of_le hl, hm⟩)
      fun ⟨q₁, hq₁, a, hs⟩ => let ⟨q, hqS, u, hl, hm⟩ := (ih q₁).mp hq₁
        ⟨q, hqS, u ++ [a], by simp only [List.length_append, List.length_singleton]; omega,
          LTS.MTr.stepR A.toLTS hm hs⟩,
      fun ⟨q, hqS, u, hl, hm⟩ => ?_⟩
    by_cases hle : u.length ≤ m
    · exact .inl ((ih q').mpr ⟨q, hqS, u, hle, hm⟩)
    · rcases List.eq_nil_or_concat u with rfl | ⟨u₀, a, rfl⟩
      · simp only [List.length_nil] at hle
        omega
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl hm
        obtain ⟨q₁, hu₀, ha⟩ := LTS.MTr.split hm
        exact .inr ⟨q₁, (ih q₁).mpr ⟨q, hqS, u₀, by omega, hu₀⟩, a,
          (LTS.MTr.singleton_iff A.toLTS q₁ a q').mp ha⟩

/-- Computable Boolean lasso-emptiness decision procedure for a finite NBA
[Buchi1962, Thomas1990]. -/
@[expose] def decideNonempty {State Symbol : Type*} [Fintype State] [DecidableEq State]
    [Fintype Symbol] (A : Buchi State Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] : Bool :=
  let step : Finset State → Finset State :=
    fun R => R ∪ univ.filter fun q' => ∃ q ∈ R, ∃ a : Symbol, A.Tr q a q'
  let initR := step^[Fintype.card State] (univ.filter (· ∈ A.start))
  decide <| ∃ qf ∈ initR, qf ∈ A.accept ∧
    qf ∈ step^[Fintype.card State] (univ.filter fun q₁ => ∃ a : Symbol, A.Tr qf a q₁)

/-- Exact soundness and completeness of `NA.Buchi.decideNonempty` [Buchi1962, Thomas1990]. -/
theorem decideNonempty_eq_true_iff {State Symbol : Type*} [Fintype State] [DecidableEq State]
    [Fintype Symbol] (A : Buchi State Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] :
    A.decideNonempty = true ↔ (language A).toSet.Nonempty := by
  simp only [decideNonempty, decide_eq_true_eq, mem_reachStep_iterate_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qf, ⟨q₀, hq₀, u, _, huMTr⟩, hqf, ⟨q₁, ⟨a, hq₁⟩, v₁, _, hv₁MTr⟩⟩
    exact ⟨_, lasso_mem_of_mTr A hq₀ hqf (List.cons_ne_nil _ _) huMTr (.stepL hq₁ hv₁MTr)⟩
  · intro hne
    obtain ⟨q₀, qf, u, _ | ⟨a, v₁⟩, hq₀, hqf, hv, hulen, hvlen, huMTr, hvMTr⟩ :=
      exists_lasso_mTr_of_nonempty A hne
    · exact (hv rfl).elim
    · obtain ⟨q₁, hq₁, hv₁MTr⟩ := LTS.MTr.cons_iff.mp hvMTr
      exact ⟨qf, ⟨q₀, hq₀, u, le_of_lt hulen, huMTr⟩, hqf,
        ⟨q₁, ⟨a, hq₁⟩, v₁, by simp only [List.length_cons] at hvlen; omega, hv₁MTr⟩⟩

end Buchi

end Cslib.Automata.NA

namespace Cslib.Automata.DA.Rabin

open ωLanguage ωAcceptor

/-- View a deterministic Rabin automaton as a nondeterministic Rabin automaton. -/
@[expose, scoped grind =]
def toNARabin {State Symbol : Type*} (a : DA.Rabin State Symbol) : NA.Rabin State Symbol where
  toNA := a.toNA
  pairs := a.pairs

/-- `a.toNARabin` accepts the exact ω-language of `a`. -/
@[simp, scoped grind =]
theorem toNARabin_language_eq {State Symbol : Type*} (a : DA.Rabin State Symbol) :
    language a.toNARabin = language a :=
  ωLanguage.mem_ext fun _ => by
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNARabin, DA.toNA_run, exists_eq_left']

end Cslib.Automata.DA.Rabin

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor

/-! ### Part 4: Nondeterministic ω-automata equivalence, projection, and co-Büchi separation -/

/-- Closure of ω-regular languages under letter-map images (projection) [Thomas1997]. -/
theorem IsRegular.map {Symbol Symbol' : Type*} (f : Symbol → Symbol') {p : ωLanguage Symbol}
    (h : p.IsRegular) : (p.map f).IsRegular :=
  let ⟨State, hfin, nba, hp⟩ := h
  ⟨State, hfin, nba.map f, hp ▸ nba.map_language_eq f⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state generalized Büchi automaton
[Thomas1990]. -/
theorem IsRegular.iff_na_genBuchi {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (k : ℕ) (na : NA.GenBuchi State (Fin k) Symbol),
        language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    refine ⟨State, hfin, 1, ⟨A.toNA, fun _ => A.accept⟩, ωLanguage.mem_ext fun _ => ?_⟩
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, Fin.forall_fin_one]
  · rintro ⟨State, hfin, k, G, rfl⟩
    exact ⟨State × Fin (k + 1), inferInstance, G.toBuchi, NA.GenBuchi.toBuchi_language_eq G⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic max-parity
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Parity State Symbol), language na = p := by
  classical
  refine ⟨fun ⟨State, hfin, A, hA⟩ =>
      ⟨State, hfin, ⟨A.toNA, fun q => if q ∈ A.accept then 2 else 1⟩,
        hA ▸ ωLanguage.mem_ext fun _ =>
        ⟨fun ⟨ss, hr, _, ⟨m, hm⟩, hi, _⟩ => ⟨ss, hr, hi.mono fun _ hk => by_contra fun h => by
            simp only [h, ↓reduceIte] at hk
            omega⟩,
         fun ⟨ss, hr, hi⟩ => ⟨ss, hr, 2, ⟨1, rfl⟩,
          hi.mono fun _ hk => by simp only [hk, ↓reduceIte],
          .of_forall fun _ => by grind⟩⟩⟩,
    fun ⟨State, _, P, hP⟩ => ?_⟩
  let R : NA.Rabin State Symbol :=
    ⟨P.toNA, Set.range fun e : ℕ => ({q | P.prio q = 2 * e}, {q | 2 * e < P.prio q})⟩
  have hR : language R = language P := ωLanguage.mem_ext fun _ =>
    ⟨fun ⟨ss, hr, _, ⟨e, rfl⟩, hi, hnot⟩ =>
        ⟨ss, hr, 2 * e, ⟨e, by omega⟩, hi, hnot.mono fun _ h => not_lt.mp h⟩,
     fun ⟨ss, hr, p, ⟨e, he⟩, hi, hle⟩ =>
        ⟨ss, hr, _, ⟨e, rfl⟩, (show p = 2 * e by omega) ▸ hi,
          hle.mono fun _ h => show ¬ 2 * e < P.prio _ by omega⟩⟩
  obtain ⟨M, hM⟩ := NA.rabin_to_muller R
  exact (hM.trans (hR.trans hP)) ▸ NA.muller_to_isRegular M

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Rabin
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_rabin {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Rabin State Symbol), language na = p :=
  ⟨fun ⟨State, hfin, A, hp⟩ => let ⟨R, hR⟩ := NA.buchi_to_rabin A; ⟨State, hfin, R, hR.trans hp⟩,
   fun ⟨_, _, R, hp⟩ =>
    let ⟨M, hM⟩ := NA.rabin_to_muller R
    (hM.trans hp) ▸ NA.muller_to_isRegular M⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Streett
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Streett State Symbol), language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    refine ⟨State, hfin, ⟨A.toNA, {(Set.univ, A.accept)}⟩, ?_⟩
    ext xs
    exact ⟨fun ⟨ss, hr, hp⟩ => ⟨ss, hr, hp _ rfl (.of_forall fun _ => trivial)⟩,
      fun ⟨ss, hr, hi⟩ => ⟨ss, hr, fun _ hp _ => (Set.mem_singleton_iff.mp hp) ▸ hi⟩⟩
  · rintro ⟨State, _, S, rfl⟩
    let M : NA.Muller State Symbol :=
      ⟨S.toNA, {T | ∀ p ∈ S.pairs, (T ∩ p.1).Nonempty → (T ∩ p.2).Nonempty}⟩
    have hM : language M = language S := ωLanguage.mem_ext fun _ => by
      simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, Set.mem_ofPred_eq,
        frequently_mem_iff_infOcc_inter, M]
    exact hM ▸ NA.muller_to_isRegular M

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Muller
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_muller {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Muller State Symbol), language na = p :=
  ⟨fun ⟨State, hfin, A, hp⟩ =>
    let ⟨R, hR⟩ := NA.buchi_to_rabin A
    let ⟨M, hM⟩ := NA.rabin_to_muller R
    ⟨State, hfin, M, (hM.trans hR).trans hp⟩,
   fun ⟨_, _, M, hp⟩ => hp ▸ NA.muller_to_isRegular M⟩

/-- Dual separation `DA.Buchi ⊈ NA.CoBuchi`:
`{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is accepted by a 2-state deterministic
Büchi automaton, yet by no finite-state nondeterministic co-Büchi automaton. This is dual to
the classical deterministic Büchi example excluding the eventually-`b` language from all
ω-limits ([Thomas1990], Example 4.2, p. 148), which motivates `IsRegular.not_da_buchi`.
The co-Büchi side and class inclusions follow from the Lean results
(`NA.CoBuchi.toBuchi_language_eq` and `DA.Buchi.toNABuchi_language_eq`), yielding
`NA.CoBuchi ⊊ NA.Buchi`; finite-state `NA.CoBuchi` and `DA.Buchi` are incomparable and
correspond under pointwise language complementation (`exists_na_coBuchi_iff_compl_da_buchi`,
intersecting e.g. on the universal language). -/
theorem coBuchi_strict_separation :
    (∃ D : DA.Buchi Bool Bool, language D = ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩) ∧
    ∀ (State : Type*) [Finite State] (C : NA.CoBuchi State Bool),
      language C ≠ ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩ := by
  constructor
  · refine ⟨{ tr := fun _ a => a, start := false, accept := {q | q = true} },
      ωLanguage.mem_ext fun xs => ⟨fun h => frequently_atTop.mpr fun N => ?_,
        fun h => frequently_atTop.mpr fun N => ?_⟩⟩
    · obtain ⟨_ | k, hk, ht⟩ := frequently_atTop.mp h (N + 1)
      · omega
      · exact ⟨k, by omega, ht⟩
    · obtain ⟨k, hk, ht⟩ := frequently_atTop.mp h N
      exact ⟨k + 1, by omega, ht⟩
  · intro State _ C hC
    have : Fintype State := Fintype.ofFinite State
    let m : ℕ := Fintype.card State
    let w : ωSequence Bool := ⟨fun k => decide (k % (m + 1) = 0)⟩
    obtain ⟨ss, hrun, hsafe⟩ : w ∈ language C := hC ▸ frequently_atTop.mpr fun N =>
      ⟨N * (m + 1), Nat.le_mul_of_pos_right N (by omega), by
        simp only [w, ωSequence.get_fun, Nat.mul_mod_left, decide_true]⟩
    obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
    let base : ℕ := N * (m + 1) + 1
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (m + 1) => ss (base + k.val)) (by simp only [Fintype.card_fin]; omega)
    obtain ⟨a, b, hab, hreq⟩ :
        ∃ a b : Fin (m + 1), a.val < b.val ∧ ss (base + a.val) = ss (base + b.val) :=
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (⟨i, j, ·, hfeq⟩) (⟨j, i, ·, hfeq.symm⟩)
    let p : ℕ := base + a.val
    let L : ℕ := b.val - a.val
    let rv : ωSequence State := ⟨fun k => ss (p + k % L)⟩
    have hrv : C.OmegaExecution rv (ωSequence.const false) := fun k => by
      have hd : k % L < L := Nat.mod_lt k (by omega)
      have hw : w (p + k % L) = false := by
        simp only [w, ωSequence.get_fun]
        refine decide_eq_false ?_
        rw [show p + k % L = N * (m + 1) + (a.val + k % L + 1) by omega,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have hnext : rv (k + 1) = ss (p + k % L + 1) := by
        simp only [rv, ωSequence.get_fun, show (k + 1) % L = (k % L + 1) % L by
          rw [Nat.add_mod (k % L), Nat.mod_mod, ← Nat.add_mod]]
        by_cases h1 : k % L + 1 < L
        · simp only [Nat.mod_eq_of_lt h1, Nat.add_assoc]
        · rw [show k % L + 1 = L by omega, Nat.mod_self, Nat.add_zero,
            show p + k % L + 1 = base + b.val by omega, ← hreq]
      simpa only [rv, ωSequence.get_fun, ωSequence.get_const, hnext, hw] using
        hrun.trans (p + k % L)
    obtain ⟨r', hr'exec, hr'0, -, hr'drop⟩ := hrv.append (hrun.trans.extract_mTr (Nat.zero_le p))
      (by simp only [rv, ωSequence.get_fun, Nat.zero_mod, Nat.add_zero])
    have hr'_in : w.extract 0 p ++ω ωSequence.const false ∈ language C :=
      ⟨r', ⟨hr'0 ▸ hrun.start, hr'exec⟩, eventually_atTop.mpr ⟨p, fun k hk => by
        have h1 : r' k = rv (k - p) := by
          simpa only [ωSequence.get_drop, ωSequence.length_extract, Nat.sub_zero,
            show p + (k - p) = k by omega] using congrArg (· (k - p)) hr'drop
        have := Nat.le_mul_of_pos_right N (show 0 < m + 1 by omega)
        exact h1 ▸ hsafe (p + (k - p) % L) (by omega)⟩⟩
    obtain ⟨k, hk, hkt⟩ := frequently_atTop.mp (hC ▸ hr'_in) p
    rw [ωSequence.get_append_right'
        (by simpa only [ωSequence.length_extract, Nat.sub_zero] using hk),
      ωSequence.get_const] at hkt
    exact Bool.false_ne_true hkt

end Cslib.ωLanguage
