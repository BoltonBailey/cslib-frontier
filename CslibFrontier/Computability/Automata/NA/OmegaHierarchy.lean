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
3. **Dual strict separation `NA.CoBuchi ⊊ DA.Buchi ⊆ NA.Buchi`:** `coBuchi_strict_separation`
   shows `{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is accepted by a 2-state
   `DA.Buchi`, yet by no finite-state `NA.CoBuchi` (dual to `IsRegular.not_da_buchi`).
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
  exact ⟨fun ⟨q, hqF, hqinf⟩ => ⟨q, hqinf, hqF⟩, fun ⟨q, hqinf, hqF⟩ => ⟨q, hqF, hqinf⟩⟩

/-- Eventually every position of an ω-sequence over a finite type belongs to its infinity set. -/
theorem eventually_mem_infOcc {State : Type*} [Finite State] (ss : ωSequence State) :
    ∀ᶠ k in atTop, ss k ∈ ss.infOcc := by
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨q, hqinf, hqnot⟩ := (frequently_mem_iff_infOcc_inter ss ss.infOccᶜ).mp h
  exact hqnot hqinf

end Cslib.ωSequence

namespace Cslib.LTS

open ωSequence

private def LayeredPath {State Symbol : Type*} (lts : LTS State Symbol) (w : ωSequence Symbol)
    (P : ℕ → Set State) : ℕ → State → ℕ → Prop
  | k, q, 0 => q ∈ P k
  | k, q, d + 1 => q ∈ P k ∧ ∃ q', lts.Tr q (w k) q' ∧ LayeredPath lts w P (k + 1) q' d

private theorem layeredPath_mono {State Symbol : Type*} {lts : LTS State Symbol}
    {w : ωSequence Symbol} {P : ℕ → Set State} {k : ℕ} {q : State} :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → LayeredPath lts w P k q d₂ → LayeredPath lts w P k q d₁
  | 0, 0, _, h => h
  | 0, _ + 1, _, h => h.1
  | _ + 1, 0, hle, _ => by omega
  | _ + 1, _ + 1, hle, ⟨hq, q', htr, hrest⟩ =>
    ⟨hq, q', htr, layeredPath_mono (Nat.le_of_succ_le_succ hle) hrest⟩

/-- **Finite-state König lemma for layered transition systems:** if each layer `P k` is nonempty
and every state in `P (k + 1)` has a `w k`-predecessor in `P k`, then `lts` admits an infinite
execution on `w` staying inside `P`. -/
theorem exists_omegaExecution_in_pred_closed {State Symbol : Type*} [Finite State]
    (lts : LTS State Symbol) (w : ωSequence Symbol) (P : ℕ → Set State)
    (hne : ∀ k, (P k).Nonempty)
    (hpred : ∀ k q', q' ∈ P (k + 1) → ∃ q ∈ P k, lts.Tr q (w k) q') :
    ∃ ρ : ωSequence State, (∀ k, ρ k ∈ P k) ∧ lts.OmegaExecution ρ w := by
  classical
  have hfin : ∀ {k : ℕ} {Q : State → Prop},
      (∀ d, ∃ q, Q q ∧ LayeredPath lts w P k q d) →
      ∃ q, Q q ∧ ∀ d, LayeredPath lts w P k q d := by
    intro k Q hex
    choose f hfQ hfP using hex
    obtain ⟨q, -, hinf⟩ := (ωSequence.frequently_in_finite_type (s := Set.univ) (xs := ⟨f⟩)).mp
      (Frequently.of_forall fun _ => Set.mem_univ _)
    simp only [ωSequence.get_fun, frequently_atTop] at hinf
    obtain ⟨d₀, -, hd₀⟩ := hinf 0
    refine ⟨q, hd₀ ▸ hfQ d₀, fun d => ?_⟩
    obtain ⟨d', hd', hfd'⟩ := hinf d
    exact layeredPath_mono hd' (hfd' ▸ hfP d')
  have hex : ∀ d k, ∃ q ∈ P k, LayeredPath lts w P k q d := by
    intro d
    induction d with
    | zero =>
      intro k
      obtain ⟨q, hq⟩ := hne k
      exact ⟨q, hq, hq⟩
    | succ d ih =>
      intro k
      obtain ⟨q', hq', hpath⟩ := ih (k + 1)
      obtain ⟨q, hq, htr⟩ := hpred k q' hq'
      exact ⟨q, hq, hq, q', htr, hpath⟩
  obtain ⟨q₀, -, hq₀⟩ := hfin (fun d => hex d 0)
  have hstep : ∀ (k : ℕ) (s : {q : State // ∀ d, LayeredPath lts w P k q d}),
      ∃ q', lts.Tr s.val (w k) q' ∧ ∀ d, LayeredPath lts w P (k + 1) q' d := fun k s =>
    hfin fun d => by
      obtain ⟨_, q', htr, hrest⟩ := s.property (d + 1)
      exact ⟨q', htr, hrest⟩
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

private theorem exists_counter_hit {c : ℕ → ℕ} {a b target : ℕ}
    (hab : a ≤ b) (hca : c a ≤ target) (hcb : target < c b)
    (hstep : ∀ t, a ≤ t → t < b → c t ≤ target → c (t + 1) ≤ c t + 1) :
    ∃ t, a ≤ t ∧ t < b ∧ c t = target ∧ c (t + 1) = target + 1 := by
  induction d : b - a generalizing a with
  | zero =>
    have heq : b = a := by omega
    subst heq
    omega
  | succ d ih =>
    by_cases h1 : c (a + 1) ≤ target
    · obtain ⟨t, hat, htb, hct, hct1⟩ :=
        ih (by omega) h1 (fun t h1' h2' => hstep t (by omega) h2') (by omega)
      exact ⟨t, by omega, htb, hct, hct1⟩
    · have hle : c (a + 1) ≤ c a + 1 := hstep a le_rfl (by omega) hca
      exact ⟨a, le_rfl, by omega, by omega, by omega⟩

private theorem toBuchi_mp {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) {xs : ωSequence Symbol}
    (h : xs ∈ language G.toBuchi) : xs ∈ language G := by
  rcases h with ⟨R, ⟨h0, hstep⟩, hinf⟩
  refine ⟨R.map Prod.fst, ⟨h0.1, fun n => (hstep n).1⟩, fun i => ?_⟩
  rw [frequently_atTop] at hinf ⊢
  intro N
  obtain ⟨m₁, hm₁, hcm₁⟩ := hinf N
  have hcm₁' : (R m₁).2.val = k := hcm₁
  have hcm₁_next : (R (m₁ + 1)).2.val = 0 := by
    have hs := (hstep m₁).2
    have hnot : ¬ (R m₁).2.val < k := by omega
    simp only [hnot, ↓reduceDIte] at hs
    exact hs
  obtain ⟨m₂, hm₂, hcm₂⟩ := hinf (m₁ + 1)
  have hcm₂' : (R m₂).2.val = k := hcm₂
  have hstep_le : ∀ t, m₁ + 1 ≤ t → t < m₂ → (R t).2.val ≤ i.val →
      (R (t + 1)).2.val ≤ (R t).2.val + 1 := by
    intro t _ _ hle
    have hlt : (R t).2.val < k := lt_of_le_of_lt hle i.isLt
    have hs := (hstep t).2
    simp only [hlt, ↓reduceDIte] at hs
    rcases hs with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
  obtain ⟨t, ht1, _, hct, hct1⟩ := exists_counter_hit (c := fun n => (R n).2.val)
    (a := m₁ + 1) (b := m₂) (target := i.val) hm₂ (by omega) (by omega) hstep_le
  have hlt : (R t).2.val < k := by omega
  have hs := (hstep t).2
  simp only [hlt, ↓reduceDIte] at hs
  rcases hs with ⟨hacc, _⟩ | ⟨_, heq⟩
  · refine ⟨t, by omega, ?_⟩
    have hfin : (⟨(R t).2.val, hlt⟩ : Fin k) = i := Fin.ext hct
    rwa [hfin] at hacc
  · omega

private theorem toBuchi_counter_step {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) [∀ i, DecidablePred (· ∈ G.accept i)]
    (ss : ωSequence State) (hinf : ∀ i : Fin k, ∃ᶠ m in atTop, ss m ∈ G.accept i)
    (c : ℕ → Fin (k + 1))
    (hc : ∀ n, c (n + 1) =
      if h : (c n).val < k then
        if ss n ∈ G.accept ⟨(c n).val, h⟩ then ⟨(c n).val + 1, Nat.succ_lt_succ h⟩ else c n
      else ⟨0, Nat.zero_lt_succ k⟩)
    {n : ℕ} (hlt : (c n).val < k) :
    ∃ m ≥ n, (c m).val = (c n).val + 1 := by
  obtain ⟨t, htn, hacc⟩ := frequently_atTop.mp (hinf ⟨(c n).val, hlt⟩) n
  have hwalk : ∀ d : ℕ, (c (n + d)).val = (c n).val ∨
      ∃ m ≥ n, (c m).val = (c n).val + 1 := by
    intro d
    induction d with
    | zero => exact Or.inl rfl
    | succ d ihd =>
      rcases ihd with heq | hex
      · have hlt' : (c (n + d)).val < k := by omega
        by_cases ha : ss (n + d) ∈ G.accept ⟨(c (n + d)).val, hlt'⟩
        · refine Or.inr ⟨n + d + 1, by omega, ?_⟩
          rw [hc (n + d)]
          simp only [hlt', ha, ↓reduceDIte, ↓reduceIte]
          omega
        · refine Or.inl ?_
          rw [← Nat.add_assoc, hc (n + d)]
          simp only [hlt', ha, ↓reduceDIte, ↓reduceIte]
          exact heq
      · exact Or.inr hex
  rcases hwalk (t - n) with heq | hex
  · have htn' : n + (t - n) = t := by omega
    rw [htn'] at heq
    have hlt' : (c t).val < k := by omega
    have ha : ss t ∈ G.accept ⟨(c t).val, hlt'⟩ := by
      have hfin : (⟨(c t).val, hlt'⟩ : Fin k) = ⟨(c n).val, hlt⟩ := Fin.ext heq
      rwa [hfin]
    refine ⟨t + 1, by omega, ?_⟩
    rw [hc t]
    simp only [hlt', ha, ↓reduceDIte, ↓reduceIte]
    omega
  · exact hex

private theorem toBuchi_mpr {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) {xs : ωSequence Symbol}
    (h : xs ∈ language G) : xs ∈ language G.toBuchi := by
  classical
  rcases h with ⟨ss, ⟨h0, hstep⟩, hinf⟩
  let nextC : ℕ → Fin (k + 1) → Fin (k + 1) := fun n c =>
    if h : c.val < k then
      if ss n ∈ G.accept ⟨c.val, h⟩ then ⟨c.val + 1, Nat.succ_lt_succ h⟩ else c
    else ⟨0, Nat.zero_lt_succ k⟩
  let c : ℕ → Fin (k + 1) := Nat.rec ⟨0, Nat.zero_lt_succ k⟩ nextC
  have hc : ∀ n, c (n + 1) = nextC n (c n) := fun _ => rfl
  refine ⟨⟨fun n => (ss n, c n)⟩, ⟨⟨h0, rfl⟩, fun n => ?_⟩, ?_⟩
  · refine ⟨hstep n, ?_⟩
    simp only [ωSequence.get_fun]
    rw [hc n]
    dsimp only [nextC]
    split_ifs with hlt hacc
    · exact Or.inl ⟨hacc, rfl⟩
    · exact Or.inr ⟨hacc, rfl⟩
    · rfl
  · rw [frequently_atTop]
    intro N
    have hreach : ∀ j : ℕ, j ≤ k → ∀ n : ℕ, (c n).val = k - j → ∃ m ≥ n, (c m).val = k := by
      intro j
      induction j with
      | zero => intro _ n hn; exact ⟨n, le_rfl, by omega⟩
      | succ j ih =>
        intro hjk n hn
        obtain ⟨m, hmn, hcm⟩ := toBuchi_counter_step G ss hinf c hc (n := n) (by omega)
        obtain ⟨m', hm'm, hcm'⟩ := ih (by omega) m (by omega)
        exact ⟨m', le_trans hmn hm'm, hcm'⟩
    have hle : (c N).val ≤ k := Nat.lt_succ_iff.mp (c N).isLt
    exact hreach (k - (c N).val) (Nat.sub_le k _) N (by omega)

/-- Exact equivalence of `GenBuchi.toBuchi` for every `k : ℕ` [Thomas1990]. -/
@[simp] theorem toBuchi_language_eq {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) : language G.toBuchi = language G := by
  ext xs
  exact ⟨toBuchi_mp G, toBuchi_mpr G⟩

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
  ext xs
  constructor
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
    obtain ⟨N, _, hNtrue, hNsafe⟩ := frequently_atTop.mp hinf 0
    have hstay : ∀ d : ℕ, (R (N + d)).2 = true ∧ (R (N + d)).1 ∈ C.safe := by
      intro d
      induction d with
      | zero => exact ⟨hNtrue, hNsafe⟩
      | succ d ih =>
        have hs := (hstep (N + d)).2
        simp only [ih.1, Bool.true_eq_false, ↓reduceIte] at hs
        exact hs
    refine ⟨R.map Prod.fst, ⟨h0.1, fun n => (hstep n).1⟩, eventually_atTop.mpr ⟨N, fun k hk => ?_⟩⟩
    have h := (hstay (k - N)).2
    have hk' : N + (k - N) = k := by omega
    rwa [hk'] at h
  · rintro ⟨ss, ⟨h0, hstep⟩, hsafe⟩
    obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
    refine ⟨⟨fun n => (ss n, decide (N ≤ n))⟩, ⟨⟨h0, ?_⟩, fun n => ?_⟩, ?_⟩
    · by_cases hN : N ≤ 0
      · exact Or.inr (hsafe 0 hN)
      · exact Or.inl (decide_eq_false hN)
    · refine ⟨hstep n, ?_⟩
      simp only [ωSequence.get_fun]
      by_cases hn : N ≤ n
      · simp only [decide_eq_true hn, Bool.true_eq_false, ↓reduceIte,
          decide_eq_true (show N ≤ n + 1 by omega), true_and]
        exact hsafe (n + 1) (by omega)
      · simp only [decide_eq_false hn, ↓reduceIte]
        by_cases hn1 : N ≤ n + 1
        · exact Or.inr (hsafe (n + 1) hn1)
        · exact Or.inl (decide_eq_false hn1)
    · rw [frequently_atTop]
      intro M
      exact ⟨max M N, le_max_left M N, decide_eq_true (le_max_right M N),
        hsafe (max M N) (le_max_right M N)⟩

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

private theorem buchi_to_parity {State Symbol : Type*} (A : Buchi State Symbol) :
    ∃ P : Parity State Symbol, language P = language A := by
  classical
  refine ⟨⟨A.toNA, fun q => if q ∈ A.accept then 2 else 1⟩, ?_⟩
  ext xs
  constructor
  · rintro ⟨ss, hrun, p, heven, hinf, _⟩
    refine ⟨ss, hrun, hinf.mono fun k hpk => ?_⟩
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hpk
    rw [← hpk] at heven
    obtain ⟨m, hm⟩ := heven
    omega
  · rintro ⟨ss, hrun, hinf⟩
    refine ⟨ss, hrun, 2, ⟨1, rfl⟩, hinf.mono fun k hk => by simp only [hk, ↓reduceIte],
      Eventually.of_forall fun k => by dsimp only; split_ifs <;> omega⟩

private theorem buchi_to_rabin {State Symbol : Type*} (A : Buchi State Symbol) :
    ∃ R : Rabin State Symbol, language R = language A := by
  refine ⟨⟨A.toNA, {(A.accept, ∅)}⟩, ?_⟩
  ext xs
  constructor
  · rintro ⟨ss, hrun, p, hp, hinf, _⟩
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨ss, hrun, hinf⟩
  · rintro ⟨ss, hrun, hinf⟩
    exact ⟨ss, hrun, (A.accept, ∅), Set.mem_singleton _,
      hinf, Eventually.of_forall fun _ => Set.notMem_empty _⟩

private theorem buchi_to_streett {State Symbol : Type*} (A : Buchi State Symbol) :
    ∃ S : Streett State Symbol, language S = language A := by
  refine ⟨⟨A.toNA, {(Set.univ, A.accept)}⟩, ?_⟩
  ext xs
  constructor
  · rintro ⟨ss, hrun, hpair⟩
    exact ⟨ss, hrun, hpair (Set.univ, A.accept) (Set.mem_singleton _)
      (Frequently.of_forall fun _ => Set.mem_univ _)⟩
  · rintro ⟨ss, hrun, hinf⟩
    refine ⟨ss, hrun, fun p hp _ => ?_⟩
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact hinf

private theorem parity_to_rabin {State Symbol : Type*} (P : Parity State Symbol) :
    ∃ R : Rabin State Symbol, language R = language P := by
  refine ⟨⟨P.toNA, Set.range fun e : ℕ => ({q | P.prio q = 2 * e}, {q | 2 * e < P.prio q})⟩, ?_⟩
  ext xs
  constructor
  · rintro ⟨ss, hrun, _, ⟨e, rfl⟩, hinf, hnot⟩
    exact ⟨ss, hrun, 2 * e, ⟨e, by omega⟩, hinf, hnot.mono fun k hk => not_lt.mp hk⟩
  · rintro ⟨ss, hrun, p, ⟨e, he⟩, hinf, hle⟩
    have hp : p = 2 * e := by omega
    subst hp
    exact ⟨ss, hrun, _, ⟨e, rfl⟩, hinf, hle.mono fun k hk => not_lt.mpr hk⟩

private theorem rabin_to_muller {State Symbol : Type*} [Finite State] (R : Rabin State Symbol) :
    ∃ M : Muller State Symbol, language M = language R := by
  refine ⟨⟨R.toNA, {S | ∃ p ∈ R.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2}⟩, ?_⟩
  ext xs
  change (∃ ss, R.Run xs ss ∧
      ∃ p ∈ R.pairs, (ss.infOcc ∩ p.1).Nonempty ∧ Disjoint ss.infOcc p.2) ↔
    (∃ ss, R.Run xs ss ∧
      ∃ p ∈ R.pairs, (∃ᶠ k in atTop, ss k ∈ p.1) ∧ (∀ᶠ k in atTop, ss k ∉ p.2))
  simp only [← Filter.not_frequently, frequently_mem_iff_infOcc_inter,
    Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]

private theorem streett_to_muller {State Symbol : Type*} [Finite State]
    (S : Streett State Symbol) :
    ∃ M : Muller State Symbol, language M = language S := by
  refine ⟨⟨S.toNA, {T | ∀ p ∈ S.pairs, (T ∩ p.1).Nonempty → (T ∩ p.2).Nonempty}⟩, ?_⟩
  ext xs
  change (∃ ss, S.Run xs ss ∧
      ∀ p ∈ S.pairs, (ss.infOcc ∩ p.1).Nonempty → (ss.infOcc ∩ p.2).Nonempty) ↔
    (∃ ss, S.Run xs ss ∧
      ∀ p ∈ S.pairs, (∃ᶠ k in atTop, ss k ∈ p.1) → (∃ᶠ k in atTop, ss k ∈ p.2))
  simp only [frequently_mem_iff_infOcc_inter]

private noncomputable def mullerToGenBuchi {State Symbol : Type*} [Fintype State]
    (M : Muller State Symbol) :
    GenBuchi (State ⊕ (Finset State × State)) (Fin (Fintype.card State)) Symbol :=
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  { Tr s a s' := match s, s' with
      | .inl q, .inl q' => M.Tr q a q'
      | .inl q, .inr (F, q') => M.Tr q a q' ∧ (F : Set State) ∈ M.accept ∧ q' ∈ F
      | .inr (F, q), .inr (F', q') => F' = F ∧ M.Tr q a q' ∧ q' ∈ F
      | .inr _, .inl _ => False
    start := {s | match s with
      | .inl q => q ∈ M.start
      | .inr (F, q) => q ∈ M.start ∧ (F : Set State) ∈ M.accept ∧ q ∈ F}
    accept i := {s | match s with
      | .inl _ => False
      | .inr (F, q) => e.symm i ∈ F → q = e.symm i} }

private theorem mullerToGenBuchi_inr_inv {State Symbol : Type*} [Fintype State]
    (M : Muller State Symbol) {xs : ωSequence Symbol}
    {R : ωSequence (State ⊕ (Finset State × State))} (hrun : (mullerToGenBuchi M).Run xs R) :
    ∀ k F q, R k = .inr (F, q) → (F : Set State) ∈ M.accept ∧ q ∈ F := by
  intro k
  induction k with
  | zero =>
    intro F q hR0
    have h0 := hrun.start
    simp only [mullerToGenBuchi, hR0, Set.mem_ofPred_eq] at h0
    exact h0.2
  | succ k ih =>
    intro F q hRk1
    have hs := hrun.trans k
    rcases hRk : R k with q₀ | ⟨F₀, q₀⟩ <;> simp only [mullerToGenBuchi, hRk, hRk1] at hs
    · exact hs.2
    · rcases hs with ⟨rfl, _, hqF⟩
      exact ⟨(ih F q₀ hRk).1, hqF⟩

private theorem mullerToGenBuchi_proj_run {State Symbol : Type*} [Fintype State]
    (M : Muller State Symbol) {xs : ωSequence Symbol}
    {R : ωSequence (State ⊕ (Finset State × State))} (hrun : (mullerToGenBuchi M).Run xs R) :
    M.Run xs (R.map (Sum.elim id Prod.snd)) := by
  refine ⟨?_, fun k => ?_⟩
  · have h0 := hrun.start
    rcases hR0 : R 0 with q | ⟨F, q⟩ <;>
      simp only [get_map, mullerToGenBuchi, hR0, Sum.elim_inl, Sum.elim_inr, id_eq,
        Set.mem_ofPred_eq] at h0 ⊢
    · exact h0
    · exact h0.1
  · have hs := hrun.trans k
    rcases hRk : R k with q | ⟨F, q⟩ <;> rcases hRk1 : R (k + 1) with q' | ⟨F', q'⟩ <;>
      simp only [get_map, mullerToGenBuchi, hRk, hRk1, Sum.elim_inl, Sum.elim_inr, id_eq] at hs ⊢
    · exact hs
    · exact hs.1
    · exact hs.2.1

private theorem mullerToGenBuchi_mp {State Symbol : Type*} [Fintype State]
    (M : Muller State Symbol) {xs : ωSequence Symbol}
    (h : xs ∈ language (mullerToGenBuchi M)) : xs ∈ language M := by
  rcases h with ⟨R, hrun, hinf⟩
  let r : ωSequence State := R.map (Sum.elim id Prod.snd)
  have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨r 0⟩
  obtain ⟨N₀, _, hacc0⟩ := frequently_atTop.mp (hinf ⟨0, hpos⟩) 0
  rcases hRN0 : R N₀ with q | ⟨F, q⟩
  · simp only [mullerToGenBuchi, hRN0, Set.mem_ofPred_eq] at hacc0
  · have hstay : ∀ d : ℕ, R (N₀ + d) = .inr (F, r (N₀ + d)) ∧ r (N₀ + d) ∈ F := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, r, get_map, hRN0, Sum.elim_inr]
        exact ⟨trivial, (mullerToGenBuchi_inr_inv M hrun N₀ F q hRN0).2⟩
      | succ d ih =>
        have hs := hrun.trans (N₀ + d)
        rcases hR1 : R (N₀ + d + 1) with q' | ⟨F', q'⟩ <;>
          simp only [mullerToGenBuchi, ih.1, hR1] at hs
        rcases hs with ⟨rfl, _, hq'F⟩
        have hr' : r (N₀ + (d + 1)) = q' := by
          simp only [r, get_map, ← Nat.add_assoc, hR1, Sum.elim_inr]
        rw [hr']
        exact ⟨rfl, hq'F⟩
    have hinf_eq : r.infOcc = (F : Set State) := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk, hkx⟩ := frequently_atTop.mp hx N₀
        have h := (hstay (k - N₀)).2
        have hk' : N₀ + (k - N₀) = k := by omega
        rwa [hk', hkx] at h
      · intro hx
        rw [ωSequence.infOcc, Set.mem_ofPred_eq, frequently_atTop]
        intro N
        obtain ⟨k, hk, hacc⟩ := frequently_atTop.mp (hinf (Fintype.equivFin State x)) (max N N₀)
        have hst := (hstay (k - N₀)).1
        have hk' : N₀ + (k - N₀) = k := by omega
        rw [hk'] at hst
        simp only [mullerToGenBuchi, hst, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hacc
        exact ⟨k, le_trans (le_max_left N N₀) hk, hacc hx⟩
    exact ⟨r, mullerToGenBuchi_proj_run M hrun,
      hinf_eq ▸ (mullerToGenBuchi_inr_inv M hrun N₀ F q hRN0).1⟩

private theorem mullerToGenBuchi_mpr {State Symbol : Type*} [Fintype State]
    (M : Muller State Symbol) {xs : ωSequence Symbol}
    (h : xs ∈ language M) : xs ∈ language (mullerToGenBuchi M) := by
  classical
  rcases h with ⟨ss, ⟨h0, hstep⟩, htable⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_mem_infOcc ss)
  let F : Finset State := univ.filter (· ∈ ss.infOcc)
  have hFset : (F : Set State) = ss.infOcc := by
    ext q; simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hFtable : (F : Set State) ∈ M.accept := hFset ▸ htable
  let R : ωSequence (State ⊕ (Finset State × State)) :=
    ⟨fun n => if n < N₀ then Sum.inl (ss n) else Sum.inr (F, ss n)⟩
  refine ⟨R, ⟨?_, fun k => ?_⟩, fun i => ?_⟩
  · by_cases hlt : 0 < N₀
    · simp only [R, mullerToGenBuchi, ωSequence.get_fun, hlt, ↓reduceIte, Set.mem_ofPred_eq]
      exact h0
    · simp only [R, mullerToGenBuchi, ωSequence.get_fun, hlt, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨h0, hFtable, Finset.mem_coe.mp (hFset.symm ▸ hN₀ 0 (by omega))⟩
  · by_cases hk : k < N₀
    · by_cases hk1 : k + 1 < N₀
      · simp only [R, mullerToGenBuchi, ωSequence.get_fun, hk, hk1, ↓reduceIte]
        exact hstep k
      · simp only [R, mullerToGenBuchi, ωSequence.get_fun, hk, hk1, ↓reduceIte]
        exact ⟨hstep k, hFtable, Finset.mem_coe.mp (hFset.symm ▸ hN₀ (k + 1) (by omega))⟩
    · have hk1 : ¬ k + 1 < N₀ := by omega
      simp only [R, mullerToGenBuchi, ωSequence.get_fun, hk, hk1, ↓reduceIte]
      exact ⟨trivial, hstep k, Finset.mem_coe.mp (hFset.symm ▸ hN₀ (k + 1) (by omega))⟩
  · rw [frequently_atTop]
    intro N
    by_cases hmem : (Fintype.equivFin State).symm i ∈ F
    · have hinf_i : (Fintype.equivFin State).symm i ∈ ss.infOcc := hFset ▸ Finset.mem_coe.mpr hmem
      obtain ⟨k, hk, hreq⟩ := frequently_atTop.mp hinf_i (max N N₀)
      have hnot : ¬ k < N₀ := by omega
      refine ⟨k, le_trans (le_max_left N N₀) hk, ?_⟩
      simp only [R, mullerToGenBuchi, ωSequence.get_fun, hnot, ↓reduceIte, Set.mem_ofPred_eq]
      exact fun _ => hreq
    · have hnot : ¬ max N N₀ < N₀ := not_lt.mpr (le_max_right N N₀)
      refine ⟨max N N₀, le_max_left N N₀, ?_⟩
      simp only [R, mullerToGenBuchi, ωSequence.get_fun, hnot, ↓reduceIte, Set.mem_ofPred_eq]
      exact fun h => (hmem h).elim

private theorem muller_to_isRegular {State : Type} [Finite State] {Symbol : Type*}
    (M : Muller State Symbol) : (language M).IsRegular := by
  have : Fintype State := Fintype.ofFinite State
  refine ⟨(State ⊕ (Finset State × State)) × Fin (Fintype.card State + 1), inferInstance,
    (mullerToGenBuchi M).toBuchi, ?_⟩
  rw [GenBuchi.toBuchi_language_eq]
  ext xs
  exact ⟨mullerToGenBuchi_mp M, mullerToGenBuchi_mpr M⟩

/-! ### Part 3: Sharp bounded-lasso emptiness and computable decision for `NA.Buchi` -/

private theorem exists_lt_map_eq {Q : Type*} [Fintype Q] {n : ℕ} (f : Fin n → Q)
    (hlt : Fintype.card Q < n) : ∃ a b : Fin n, a.val < b.val ∧ f a = f b := by
  have hcard : Fintype.card Q < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact hlt
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
  · exact ⟨i, j, h1, hfeq⟩
  · exact ⟨j, i, h2, hfeq.symm⟩

private theorem list_splice_getElem_lt {α : Type*} {l : List α} {a b k : ℕ}
    (ha : a ≤ l.length) (hka : k < a) (hk : k < (l.take a ++ l.drop b).length) :
    (l.take a ++ l.drop b)[k] = l[k]'(lt_of_lt_of_le hka ha) := by
  have hlt : k < (l.take a).length := by
    simp only [List.length_take]
    omega
  rw [List.getElem_append_left hlt, List.getElem_take]

private theorem list_splice_getElem_ge {α : Type*} {l : List α} {a b k : ℕ}
    (ha : a ≤ l.length) (hka : a ≤ k) (hk : k < (l.take a ++ l.drop b).length) :
    (l.take a ++ l.drop b)[k] =
      l[b + (k - a)]'(by
        simp only [List.length_append, List.length_take, List.length_drop] at hk
        omega) := by
  have ht : (l.take a).length = a := by
    simp only [List.length_take]
    omega
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1
  omega

private theorem execution_splice {State Symbol : Type*} {lts : LTS State Symbol}
    {q₀ qf : State} {u : List Symbol} {ss : List State} (hexec : lts.Execution q₀ u qf ss)
    {a b : ℕ} (hab : a < b) (hb : b ≤ u.length)
    (heq : ss[a]'(by have := hexec.length; omega) = ss[b]'(by have := hexec.length; omega)) :
    lts.Execution q₀ (u.take a ++ u.drop b) qf (ss.take a ++ ss.drop b) := by
  have hsslen : ss.length = u.length + 1 := hexec.length
  have hlen : (ss.take a ++ ss.drop b).length = (u.take a ++ u.drop b).length + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  refine LTS.Execution.mk hlen ?_ ?_ (fun k hk => ?_)
  · by_cases ha0 : 0 < a
    · rw [list_splice_getElem_lt (by omega) ha0]
      exact hexec.start
    · have ha : a = 0 := by omega
      subst ha
      simp only [List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
      exact heq.symm.trans hexec.start
  · have hlen_s : (ss.take a ++ ss.drop b).length = a + (ss.length - b) := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    rw [list_splice_getElem_ge (by omega) (by omega)]
    have hidx : b + ((ss.take a ++ ss.drop b).length - 1 - a) = ss.length - 1 := by omega
    simp only [hidx, hexec.last]
  · by_cases hk1 : k < a
    · rw [list_splice_getElem_lt (by omega) hk1, list_splice_getElem_lt (by omega) hk1]
      have hs1 : (ss.take a ++ ss.drop b)[k + 1]'(by omega) = ss[k + 1]'(by omega) := by
        by_cases hk2 : k + 1 < a
        · exact list_splice_getElem_lt (by omega) hk2 _
        · have hka : k + 1 = a := by omega
          rw [list_splice_getElem_ge (by omega) (by omega)]
          simp only [hka, Nat.sub_self, Nat.add_zero, heq]
      rw [hs1]
      exact hexec.trans k (by omega)
    · have hkb : b + (k - a) < u.length := by
        simp only [List.length_append, List.length_take, List.length_drop] at hk
        omega
      rw [list_splice_getElem_ge (by omega) (by omega),
        list_splice_getElem_ge (by omega) (by omega),
        list_splice_getElem_ge (by omega) (by omega)]
      have hsub : b + (k + 1 - a) = b + (k - a) + 1 := by omega
      simp only [hsub]
      exact hexec.trans (b + (k - a)) hkb

private theorem exists_short_mTr {State Symbol : Type*} [Fintype State]
    (lts : LTS State Symbol) {q₀ qf : State} {u : List Symbol} (h : lts.MTr q₀ u qf) :
    ∃ u' : List Symbol, u'.length < Fintype.card State ∧ lts.MTr q₀ u' qf := by
  classical
  have hex : ∃ n : ℕ, ∃ u' : List Symbol, u'.length = n ∧ lts.MTr q₀ u' qf := ⟨u.length, u, rfl, h⟩
  obtain ⟨u', hu'len, hu'mTr⟩ := Nat.find_spec hex
  refine ⟨u', ?_, hu'mTr⟩
  by_contra hge
  obtain ⟨ss, hexec⟩ := LTS.Execution.of_mTr hu'mTr
  let f : Fin (u'.length + 1) → State := fun i => ss[i.val]'(by have := hexec.length; omega)
  obtain ⟨a, b, hab, hrab⟩ := exists_lt_map_eq f (by omega)
  have hb : b.val ≤ u'.length := Nat.lt_succ_iff.mp b.isLt
  have hu''len : (u'.take a.val ++ u'.drop b.val).length < Nat.find hex := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  exact Nat.find_min hex hu''len
    ⟨u'.take a.val ++ u'.drop b.val, rfl, (execution_splice hexec hab hb hrab).to_mTr⟩

private theorem lasso_step_of_exec {State Symbol : Type*} (A : Buchi State Symbol)
    {q₀ qf : State} {u v : List Symbol} (hv : v ≠ [])
    {sU sV : List State} (hU : A.Execution q₀ u qf sU) (hV : A.Execution qf v qf sV) (k : ℕ) :
    let hvpos : 0 < v.length := List.length_pos_iff.mpr hv
    let r : ωSequence State := ⟨fun n =>
      if h : n < u.length then sU[n]'(by have := hU.length; omega)
      else sV[(n - u.length) % v.length]'(by
        have := hV.length
        have := Nat.mod_lt (n - u.length) hvpos
        omega)⟩
    A.Tr (r k) ((u ++ω ωSequence.cycle v hv) k) (r (k + 1)) := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  dsimp only
  by_cases hk : k < u.length
  · rw [ωSequence.get_append_left k u (ωSequence.cycle v hv) hk]
    by_cases hk1 : k + 1 < u.length
    · simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
      exact hU.trans k hk
    · have hku : k + 1 = u.length := by omega
      simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
      simp only [hku, Nat.sub_self, Nat.zero_mod, hV.start]
      have ht := hU.trans k hk
      simpa only [hku, hU.last'] using ht
  · have hk1 : ¬ k + 1 < u.length := by omega
    rw [ωSequence.get_append_right' (not_lt.mp hk), ωSequence.get_cycle]
    simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
    let d := (k - u.length) % v.length
    have hd : d < v.length := Nat.mod_lt _ hvpos
    have hmod : (k + 1 - u.length) % v.length = (d + 1) % v.length := by
      have heq : k + 1 - u.length = (k - u.length) + 1 := by omega
      rw [heq]
      simp only [d, Nat.mod_add_mod]
    simp only [hmod]
    by_cases hd1 : d + 1 < v.length
    · simp only [Nat.mod_eq_of_lt hd1]
      exact hV.trans d hd
    · have hdlen : d + 1 = v.length := by omega
      simp only [hdlen, Nat.mod_self, hV.start]
      have hs := hV.trans d hd
      simpa only [hdlen, hV.last'] using hs

private theorem lasso_mem_of_mTr {State Symbol : Type*} (A : Buchi State Symbol)
    {q₀ qf : State} (hq₀ : q₀ ∈ A.start) (hqf : qf ∈ A.accept)
    {u v : List Symbol} (hv : v ≠ []) (hu : A.MTr q₀ u qf) (hvMTr : A.MTr qf v qf) :
    u ++ω ωSequence.cycle v hv ∈ language A := by
  obtain ⟨sU, hU⟩ := LTS.Execution.of_mTr hu
  obtain ⟨sV, hV⟩ := LTS.Execution.of_mTr hvMTr
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let r : ωSequence State := ⟨fun k =>
    if hk : k < u.length then sU[k]'(by have := hU.length; omega)
    else sV[(k - u.length) % v.length]'(by
      have := hV.length
      have := Nat.mod_lt (k - u.length) hvpos
      omega)⟩
  refine ⟨r, ⟨?_, lasso_step_of_exec A hv hU hV⟩, ?_⟩
  · by_cases h0 : 0 < u.length
    · simp only [r, ωSequence.get_fun, h0, ↓reduceDIte, hU.start]
      exact hq₀
    · have hu0 : u.length = 0 := by omega
      simp only [r, ωSequence.get_fun, hu0, lt_irrefl, ↓reduceDIte, Nat.sub_zero, Nat.zero_mod,
        hV.start]
      have hnil : u = [] := List.eq_nil_of_length_eq_zero hu0
      exact (LTS.MTr.nil_eq A.toLTS (hnil ▸ hu)) ▸ hq₀
  · rw [frequently_atTop]
    intro N
    have hmul : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
    refine ⟨u.length + N * v.length, by omega, ?_⟩
    have hnot : ¬ u.length + N * v.length < u.length := by omega
    simp only [r, ωSequence.get_fun, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_mod_left,
      hV.start]
    exact hqf

private theorem exists_lasso_mTr_of_nonempty {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) (h : (language A).toSet.Nonempty) :
    ∃ (q₀ qf : State) (u v : List Symbol), q₀ ∈ A.start ∧ qf ∈ A.accept ∧ v ≠ [] ∧
      u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
      A.MTr q₀ u qf ∧ A.MTr qf v qf := by
  obtain ⟨xs, ss, ⟨h0, hstep⟩, hinf⟩ := h
  obtain ⟨qf, hqinf, hqf⟩ := (frequently_mem_iff_infOcc_inter ss A.accept).mp hinf
  obtain ⟨i₁, _, hi₁⟩ := frequently_atTop.mp hqinf 0
  obtain ⟨i₂, hi₂ge, hi₂⟩ := frequently_atTop.mp hqinf (i₁ + 1)
  have hu₀ : A.MTr (ss 0) (xs.extract 0 i₁) qf := hi₁ ▸ hstep.extract_mTr (Nat.zero_le i₁)
  obtain ⟨u, hulen, huMTr⟩ := exists_short_mTr A.toLTS hu₀
  have hv₁₀ : A.MTr (ss (i₁ + 1)) (xs.extract (i₁ + 1) i₂) qf := hi₂ ▸ hstep.extract_mTr hi₂ge
  obtain ⟨v₁, hv₁len, hv₁MTr⟩ := exists_short_mTr A.toLTS hv₁₀
  refine ⟨ss 0, qf, u, xs i₁ :: v₁, h0, hqf, List.cons_ne_nil _ _, hulen, ?_, huMTr, ?_⟩
  · simp only [List.length_cons]; omega
  · exact LTS.MTr.stepL (hi₁ ▸ hstep i₁) hv₁MTr

namespace Buchi

/-- Sharp bounded-lasso emptiness theorem: a finite-state NBA is nonempty iff it accepts a lasso
word `u ++ω v^ω` with `|u| < |Q|` and `1 ≤ |v| ≤ |Q|` [Buchi1962, Thomas1990]. -/
theorem nonempty_iff_bounded_lasso {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) :
    (language A).toSet.Nonempty ↔
      ∃ (u v : List Symbol) (hv : v ≠ []),
        u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
        u ++ω ωSequence.cycle v hv ∈ language A := by
  constructor
  · intro hne
    obtain ⟨q₀, qf, u, v, hq₀, hqf, hv, hulen, hvlen, huMTr, hvMTr⟩ :=
      exists_lasso_mTr_of_nonempty A hne
    exact ⟨u, v, hv, hulen, hvlen, lasso_mem_of_mTr A hq₀ hqf hv huMTr hvMTr⟩
  · rintro ⟨u, v, hv, _, _, hmem⟩
    exact ⟨u ++ω ωSequence.cycle v hv, hmem⟩

private theorem mem_reachStep_iterate_iff {State Symbol : Type*} [Fintype State]
    [DecidableEq State] [Fintype Symbol] (A : Buchi State Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] (m : ℕ) (S : Finset State) (q' : State) :
    q' ∈ (fun R => R ∪ univ.filter fun q'' => ∃ q ∈ R, ∃ a : Symbol, A.Tr q a q'')^[m] S ↔
      ∃ q ∈ S, ∃ u : List Symbol, u.length ≤ m ∧ A.MTr q u q' := by
  induction m generalizing q' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero]
    constructor
    · intro hq'; exact ⟨q', hq', [], rfl, LTS.MTr.refl⟩
    · rintro ⟨q, hqS, u, hu, hMTr⟩
      obtain rfl : u = [] := List.eq_nil_of_length_eq_zero hu
      exact LTS.MTr.nil_eq A.toLTS hMTr ▸ hqS
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hprev | ⟨q₁, hq₁, a, hstep1⟩)
      · obtain ⟨q, hqS, u, hulen, hMTr⟩ := (ih q').mp hprev
        exact ⟨q, hqS, u, Nat.le_succ_of_le hulen, hMTr⟩
      · obtain ⟨q, hqS, u, hulen, hMTr⟩ := (ih q₁).mp hq₁
        refine ⟨q, hqS, u ++ [a], ?_, LTS.MTr.stepR A.toLTS hMTr hstep1⟩
        simp only [List.length_append, List.length_singleton]; omega
    · rintro ⟨q, hqS, u, hulen, hMTr⟩
      by_cases hle : u.length ≤ m
      · exact Or.inl ((ih q').mpr ⟨q, hqS, u, hle, hMTr⟩)
      · rcases List.eq_nil_or_concat u with rfl | ⟨u₀, a, rfl⟩
        · simp only [List.length_nil] at hle; omega
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hulen
          obtain ⟨q₁, hu₀, ha⟩ := LTS.MTr.split (by simpa only [List.concat_eq_append] using hMTr)
          exact Or.inr ⟨q₁, (ih q₁).mpr ⟨q, hqS, u₀, by omega, hu₀⟩, a,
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
    exact ⟨u ++ω ωSequence.cycle (a :: v₁) (List.cons_ne_nil _ _),
      lasso_mem_of_mTr A hq₀ hqf (List.cons_ne_nil _ _) huMTr (LTS.MTr.stepL hq₁ hv₁MTr)⟩
  · intro hne
    obtain ⟨q₀, qf, u, v, hq₀, hqf, hv, hulen, hvlen, huMTr, hvMTr⟩ :=
      exists_lasso_mTr_of_nonempty A hne
    cases v with
    | nil => exact (hv rfl).elim
    | cons a v₁ =>
      obtain ⟨q₁, hq₁, hv₁MTr⟩ := LTS.MTr.cons_iff.mp hvMTr
      simp only [List.length_cons] at hvlen
      exact ⟨qf, ⟨q₀, hq₀, u, le_of_lt hulen, huMTr⟩, hqf,
        ⟨q₁, ⟨a, hq₁⟩, v₁, by omega, hv₁MTr⟩⟩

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
    language a.toNARabin = language a := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNARabin, DA.toNA_run, exists_eq_left']

end Cslib.Automata.DA.Rabin

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor

/-! ### Part 4: Nondeterministic ω-automata equivalence, projection, and co-Büchi separation -/

/-- Closure of ω-regular languages under letter-map images (projection) [Thomas1997]. -/
theorem IsRegular.map {Symbol Symbol' : Type*} (f : Symbol → Symbol') {p : ωLanguage Symbol}
    (h : p.IsRegular) : (p.map f).IsRegular := by
  obtain ⟨State, hfin, nba, rfl⟩ := h
  exact ⟨State, hfin, nba.map f, nba.map_language_eq f⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state generalized Büchi automaton
[Thomas1990]. -/
theorem IsRegular.iff_na_genBuchi {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (k : ℕ) (na : NA.GenBuchi State (Fin k) Symbol),
        language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    refine ⟨State, hfin, 1, ⟨A.toNA, fun _ => A.accept⟩, ?_⟩
    ext xs
    change (∃ ss, A.Run xs ss ∧ ∀ _ : Fin 1, ∃ᶠ k in atTop, ss k ∈ A.accept) ↔
      (∃ ss, A.Run xs ss ∧ ∃ᶠ k in atTop, ss k ∈ A.accept)
    simp only [Fin.forall_fin_one]
  · rintro ⟨State, hfin, k, G, rfl⟩
    exact ⟨State × Fin (k + 1), inferInstance, G.toBuchi, NA.GenBuchi.toBuchi_language_eq G⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic max-parity
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Parity State Symbol), language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    obtain ⟨P, hP⟩ := NA.buchi_to_parity A
    exact ⟨State, hfin, P, hP⟩
  · rintro ⟨State, _, P, rfl⟩
    obtain ⟨R, hR⟩ := NA.parity_to_rabin P
    obtain ⟨M, hM⟩ := NA.rabin_to_muller R
    rw [← hR, ← hM]
    exact NA.muller_to_isRegular M

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Rabin
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_rabin {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Rabin State Symbol), language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    obtain ⟨R, hR⟩ := NA.buchi_to_rabin A
    exact ⟨State, hfin, R, hR⟩
  · rintro ⟨State, _, R, rfl⟩
    obtain ⟨M, hM⟩ := NA.rabin_to_muller R
    rw [← hM]
    exact NA.muller_to_isRegular M

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Streett
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Streett State Symbol), language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    obtain ⟨S, hS⟩ := NA.buchi_to_streett A
    exact ⟨State, hfin, S, hS⟩
  · rintro ⟨State, _, S, rfl⟩
    obtain ⟨M, hM⟩ := NA.streett_to_muller S
    rw [← hM]
    exact NA.muller_to_isRegular M

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Muller
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_muller {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Muller State Symbol), language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    obtain ⟨R, hR⟩ := NA.buchi_to_rabin A
    obtain ⟨M, hM⟩ := NA.rabin_to_muller R
    exact ⟨State, hfin, M, hM.trans hR⟩
  · rintro ⟨State, _, M, rfl⟩
    exact NA.muller_to_isRegular M

private theorem coBuchi_pumped_mem {State : Type*} (C : NA.CoBuchi State Bool)
    {w : ωSequence Bool} {ss : ωSequence State} (hrun : C.Run w ss)
    {N p L : ℕ} (hp0 : 0 < p) (hNp : N ≤ p) (hLpos : 0 < L)
    (hsafe : ∀ k ≥ N, ss k ∈ C.safe) (hloop : ss (p + L) = ss p)
    (hfalse : ∀ d < L, w (p + d) = false) :
    (⟨fun k => if k < p then w k else false⟩ : ωSequence Bool) ∈ language C := by
  let r' : ωSequence State := ⟨fun k => if k < p then ss k else ss (p + (k - p) % L)⟩
  refine ⟨r', ⟨?_, fun k => ?_⟩, eventually_atTop.mpr ⟨p, fun k hk => ?_⟩⟩
  · simp only [r', ωSequence.get_fun, hp0, ↓reduceIte]
    exact hrun.start
  · by_cases hk : k < p
    · by_cases hk1 : k + 1 < p
      · simp only [r', ωSequence.get_fun, hk, hk1, ↓reduceIte]
        exact hrun.trans k
      · have hkp : k + 1 = p := by omega
        simp only [r', ωSequence.get_fun, hk, hk1, ↓reduceIte]
        rw [hkp, Nat.sub_self, Nat.zero_mod, Nat.add_zero, ← hkp]
        exact hrun.trans k
    · have hk1 : ¬ k + 1 < p := by omega
      simp only [r', ωSequence.get_fun, hk, hk1, ↓reduceIte]
      let d := (k - p) % L
      have hd : d < L := Nat.mod_lt _ hLpos
      have hstep_d : C.Tr (ss (p + d)) false (ss (p + d + 1)) := by
        have hs := hrun.trans (p + d)
        rwa [hfalse d hd] at hs
      have hmod_next : (k + 1 - p) % L = (d + 1) % L := by
        have heq : k + 1 - p = (k - p) + 1 := by omega
        rw [heq]
        simp only [d, Nat.mod_add_mod]
      rw [hmod_next]
      by_cases hd1 : d + 1 < L
      · rw [Nat.mod_eq_of_lt hd1]
        simpa only [Nat.add_assoc] using hstep_d
      · have hdL : d + 1 = L := by omega
        rw [hdL, Nat.mod_self, Nat.add_zero, ← hloop]
        have heqL : p + d + 1 = p + L := by omega
        rwa [heqL] at hstep_d
  · simp only [r', ωSequence.get_fun, not_lt.mpr hk, ↓reduceIte]
    exact hsafe (p + (k - p) % L) (by omega)

private theorem exists_coBuchi_false_pump {State : Type*} [Finite State]
    (C : NA.CoBuchi State Bool) (hC : language C = ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩) :
    False := by
  have : Fintype State := Fintype.ofFinite State
  let m : ℕ := Fintype.card State
  let v : List Bool := true :: List.replicate m false
  have hv : v ≠ [] := List.cons_ne_nil _ _
  have hvlen : v.length = m + 1 := by simp only [v, List.length_cons, List.length_replicate]
  let w : ωSequence Bool := ωSequence.cycle v hv
  have hw_in : w ∈ language C := by
    rw [hC]
    change ∃ᶠ k in atTop, w k = true
    rw [frequently_atTop]
    intro N
    refine ⟨N * (m + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos m), ?_⟩
    simp only [w, ωSequence.get_cycle, hvlen, Nat.mul_mod_left, v, List.getElem_cons_zero]
  obtain ⟨ss, hrun, hsafe⟩ := hw_in
  obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
  let base : ℕ := N * (m + 1) + 1
  have hbase_ge : N ≤ base := by
    have : N ≤ N * (m + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos m)
    omega
  obtain ⟨a, b, hab, hreq⟩ :=
    NA.exists_lt_map_eq (fun i : Fin (m + 1) => ss (base + i.val)) (Nat.lt_succ_self m)
  let p : ℕ := base + a.val
  let L : ℕ := b.val - a.val
  have hloop : ss (p + L) = ss p := by
    have heq : p + L = base + b.val := by omega
    rw [heq, hreq]
  have hw'_false : ∀ d < L, w (p + d) = false := by
    intro d hd
    have hidx : (p + d) % v.length = a.val + d + 1 := by
      rw [hvlen]
      have heq : p + d = N * (m + 1) + (a.val + d + 1) := by omega
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [w, ωSequence.get_cycle, hidx, v, List.getElem_cons_succ, List.getElem_replicate]
  have hr'_in := coBuchi_pumped_mem C hrun (by omega) (by omega) (by omega) hsafe hloop hw'_false
  rw [hC] at hr'_in
  obtain ⟨k, hk, hktrue⟩ := frequently_atTop.mp hr'_in p
  simp only [ωSequence.get_fun, not_lt.mpr hk, ↓reduceIte] at hktrue
  exact Bool.false_ne_true hktrue

/-- Dual strict separation `NA.CoBuchi ⊊ DA.Buchi ⊆ NA.Buchi`:
`{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is accepted by a 2-state deterministic
Büchi automaton, yet by no finite-state nondeterministic co-Büchi automaton (dual to
`IsRegular.not_da_buchi`) [Thomas1990]. -/
theorem coBuchi_strict_separation :
    (∃ D : DA.Buchi Bool Bool, language D = ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩) ∧
    ∀ (State : Type*) [Finite State] (C : NA.CoBuchi State Bool),
      language C ≠ ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩ := by
  constructor
  · refine ⟨{ tr := fun _ a => a, start := false, accept := {q | q = true} }, ?_⟩
    ext xs
    change (∃ᶠ k in atTop, (DA.run _ xs k) = true) ↔ ∃ᶠ k in atTop, xs k = true
    simp only [frequently_atTop]
    constructor
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf (N + 1)
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega, hktrue⟩
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf N
      exact ⟨k + 1, by omega, hktrue⟩
  · intro State _ C hC
    exact exists_coBuchi_false_pump C hC

end Cslib.ωLanguage
