/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Automata.NA.Map
import CslibFrontier.Computability.Automata.Omega.Konig
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Kupferman–Vardi `2^{O(n log n)}` Büchi Complementation and Michel's `n!` Lower Bound

Zero-`Complex` (`assert_not_exists Complex`) resolution of the tight `2^{Θ(n log n)}`
state-complexity pincer for `NA.Buchi` complementation:

1. **Kupferman–Vardi (2001) Odd-Ranking + Miyano–Hayashi (1984) Complementation:** Ramsey-free
   `NA.Buchi.kvComplement` of exact state count `(4 * |Q| + 4) ^ |Q|` accepting
   `(language A)ᶜ` over any alphabet (including empty `Q` and empty or infinite `α`), yielding
   universe-polymorphic complement closure `ωLanguage.IsRegular.compl_kv` (without
   `[Inhabited Symbol]`) and Büchi–McNaughton lasso extensionality
   `NA.Buchi.language_eq_iff_lasso`.
2. **Michel's (1988) Factorial Lower Bound:** Explicit `(n + 1)`-state NBA `michelNBA n` over
   `Option (Fin n)` whose complement requires `≥ n!` states in every NBA for all `n : ℕ`, its
   `m`-state `Fin m` corollary (`≥ (m - 1)!` for `m ≥ 1`), and the combined
   `n! ≤ sc(¬ michelNBA n) ≤ (4 * n + 8) ^ (n + 1)` state-complexity pincer.
-/

assert_not_exists Complex

public section

open Filter Finset Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Omega

/-! ### Part 1: Kupferman–Vardi (2001) odd-ranking `2^{O(n log n)}` NBA complementation -/

/-- Kupferman–Vardi level ranking assigning active states a rank in `0 .. 2 * |Q|`. -/
abbrev LevelRanking (Q : Type*) [Fintype Q] : Type _ :=
  Q → Option (Fin (2 * Fintype.card Q + 1))

/-- State space `(g, o)` of Kupferman–Vardi complementation: level ranking `g` paired with
Miyano–Hayashi even-rank obligation indicator `o : Q → Bool`. -/
abbrev KVState (Q : Type*) [Fintype Q] : Type _ :=
  LevelRanking Q × (Q → Bool)

/-- Exact `2^{O(n log n)}` state count `|KVState Q| = (4 * |Q| + 4) ^ |Q|` for all finite `Q`. -/
theorem card_kvState (Q : Type*) [Fintype Q] [DecidableEq Q] :
    Fintype.card (KVState Q) = (4 * Fintype.card Q + 4) ^ Fintype.card Q := by
  simp only [KVState, LevelRanking, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool, ← mul_pow]
  congr 1
  omega

end Cslib.Automata.Omega

namespace Cslib.Automata.NA.Buchi

open Cslib.Automata.Omega

/-- Accepting states of `A` receive only even ranks in `g`. -/
@[expose] def IsAcceptEven {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (g : LevelRanking Q) : Prop :=
  ∀ q ∈ A.accept, ∀ r : Fin (2 * Fintype.card Q + 1), g q = some r → Even r.val

/-- Transition monotonicity of level ranking `g'` over `g` under input symbol `a`. -/
@[expose] def CoversRank {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (a : α) (g g' : LevelRanking Q) : Prop :=
  ∀ (q q' : Q) (r : Fin (2 * Fintype.card Q + 1)),
    g q = some r → A.Tr q a q' →
      ∃ r' : Fin (2 * Fintype.card Q + 1), g' q' = some r' ∧ r' ≤ r

/-- Miyano–Hayashi breakpoint update for even-ranked obligations from `(g, o)` to `(g', o')`. -/
@[expose] def NextOblig {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (a : α) (g' : LevelRanking Q) (o o' : Q → Bool) : Prop :=
  ((∀ q, o q = false) ∧ ∀ q', (o' q' = true ↔ ∃ r', g' q' = some r' ∧ Even r'.val)) ∨
  ((∃ q, o q = true) ∧ ∀ q', (o' q' = true ↔
    (∃ q, o q = true ∧ A.Tr q a q') ∧ ∃ r', g' q' = some r' ∧ Even r'.val))

/-- Kupferman–Vardi (2001) odd-ranking complementation NBA of `A` on `KVState Q`. -/
@[expose] def kvComplement {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) : NA.Buchi (KVState Q) α where
  Tr s a s' := A.IsAcceptEven s'.1 ∧ A.CoversRank a s.1 s'.1 ∧ A.NextOblig a s'.1 s.2 s'.2
  start := {s | A.IsAcceptEven s.1 ∧ (∀ q ∈ A.start, (s.1 q).isSome) ∧ ∀ q, s.2 q = false}
  accept := {s | ∀ q, s.2 q = false}

instance instDecidableIsAcceptEven {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.accept)] (g : LevelRanking Q) : Decidable (A.IsAcceptEven g) :=
  inferInstanceAs (Decidable
    (∀ q, q ∈ A.accept → ∀ r : Fin (2 * Fintype.card Q + 1), g q = some r → Even r.val))

instance instDecidableCoversRank {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [∀ q a q', Decidable (A.Tr q a q')] (a : α) (g g' : LevelRanking Q) :
    Decidable (A.CoversRank a g g') :=
  inferInstanceAs (Decidable (∀ (q q' : Q) (r : Fin (2 * Fintype.card Q + 1)),
    g q = some r → A.Tr q a q' → ∃ r' : Fin (2 * Fintype.card Q + 1), g' q' = some r' ∧ r' ≤ r))

instance instDecidableNextOblig {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [∀ q a q', Decidable (A.Tr q a q')] (a : α) (g' : LevelRanking Q) (o o' : Q → Bool) :
    Decidable (A.NextOblig a g' o o') :=
  inferInstanceAs (Decidable
    (((∀ q, o q = false) ∧ ∀ q', (o' q' = true ↔ ∃ r', g' q' = some r' ∧ Even r'.val)) ∨
    ((∃ q, o q = true) ∧ ∀ q', (o' q' = true ↔
      (∃ q, o q = true ∧ A.Tr q a q') ∧ ∃ r', g' q' = some r' ∧ Even r'.val))))

instance instDecidableMemStartKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] :
    DecidablePred (· ∈ A.kvComplement.start) := fun s =>
  decidable_of_iff
    (A.IsAcceptEven s.1 ∧ (∀ q, q ∈ A.start → (s.1 q).isSome) ∧ ∀ q, s.2 q = false)
    (by simp only [kvComplement, Set.mem_ofPred_eq])

instance instDecidableMemAcceptKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α) :
    DecidablePred (· ∈ A.kvComplement.accept) := fun s =>
  decidable_of_iff (∀ q, s.2 q = false) (by simp only [kvComplement, Set.mem_ofPred_eq])

instance instDecidableTrKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.accept)] [∀ q a q', Decidable (A.Tr q a q')]
    (s : KVState Q) (a : α) (s' : KVState Q) : Decidable (A.kvComplement.Tr s a s') :=
  inferInstanceAs (Decidable
    (A.IsAcceptEven s'.1 ∧ A.CoversRank a s.1 s'.1 ∧ A.NextOblig a s'.1 s.2 s'.2))

end Cslib.Automata.NA.Buchi

namespace Cslib.Automata.Omega

private def kvReach {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) : ℕ → Set Q
  | 0 => A.start
  | k + 1 => {q' | ∃ q ∈ kvReach A w k, A.Tr q (w k) q'}

private theorem kvReach_hasRunSeg {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) :
    ∀ {k : ℕ} {q : Q}, q ∈ kvReach A w k → ∃ q₀ ∈ A.start, HasRunSeg A w 0 k q₀ q
  | 0, q, hq => ⟨q, hq, hasRunSeg_refl A w 0 q⟩
  | k + 1, _, ⟨_, hq, hstep⟩ =>
    let ⟨q₀, hq₀, hseg⟩ := kvReach_hasRunSeg A w hq
    ⟨q₀, hq₀, hasRunSeg_step (Nat.zero_le k) hseg hstep⟩

private def PathIn {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) (V : ℕ → Set Q)
    (q : Q) (k₁ : ℕ) (q' : Q) (k₂ : ℕ) : Prop :=
  k₁ ≤ k₂ ∧ ∃ r : ℕ → Q, r k₁ = q ∧ r k₂ = q' ∧
    (∀ t, k₁ ≤ t → t ≤ k₂ → r t ∈ V t) ∧
    (∀ t, k₁ ≤ t → t < k₂ → A.Tr (r t) (w t) (r (t + 1)))

private theorem pathIn_refl {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α} {V : ℕ → Set Q}
    {q : Q} {k : ℕ} (hq : q ∈ V k) : PathIn A w V q k q k :=
  ⟨le_rfl, fun _ => q, rfl, rfl,
    fun t h1 h2 => by rwa [show t = k by omega], fun _ h1 h2 => by omega⟩

private theorem pathIn_mem_right {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α}
    {V : ℕ → Set Q} {q q' : Q} {k₁ k₂ : ℕ} (h : PathIn A w V q k₁ q' k₂) : q' ∈ V k₂ :=
  let ⟨hle, _, _, hr2, hV, _⟩ := h
  hr2 ▸ hV k₂ hle le_rfl

private theorem pathIn_cons {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α} {V : ℕ → Set Q}
    {q q₁ q' : Q} {k k' : ℕ} (hq : q ∈ V k) (hstep : A.Tr q (w k) q₁)
    (hrest : PathIn A w V q₁ (k + 1) q' k') : PathIn A w V q k q' k' := by
  obtain ⟨hle, r, hr1, hr2, hV, htr⟩ := hrest
  exact ⟨by omega, fun t => if t = k then q else r t, by simp, by grind,
    fun t ht1 ht2 => by grind, fun t ht1 ht2 => by grind⟩

private theorem pathIn_trans {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α} {V : ℕ → Set Q}
    {q q₁ q₂ : Q} {k k₁ k₂ : ℕ}
    (h₁ : PathIn A w V q k q₁ k₁) (h₂ : PathIn A w V q₁ k₁ q₂ k₂) :
    PathIn A w V q k q₂ k₂ := by
  obtain ⟨hle1, r₁, hr1a, hr1b, hV1, htr1⟩ := h₁
  obtain ⟨hle2, r₂, hr2a, hr2b, hV2, htr2⟩ := h₂
  exact ⟨le_trans hle1 hle2, fun t => if t < k₁ then r₁ t else r₂ t, by grind, by grind,
    fun t ht1 ht2 => by grind, fun t ht1 ht2 => by grind⟩

private def Endangered {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (V : ℕ → Set Q) (q : Q) (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k' ≥ B, ∀ q' : Q, ¬ PathIn A w V q k q' k'

private def AcceptFree {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (V : ℕ → Set Q) (q : Q) (k : ℕ) : Prop :=
  ∀ (k' : ℕ) (q' : Q), PathIn A w V q k q' k' → q' ∉ A.accept

private def kvLayer {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) : ℕ → ℕ → Set Q
  | 0, k => kvReach A w k
  | m + 1, k =>
    if Even m then
      {q | q ∈ kvLayer A w m k ∧ ¬ Endangered A w (kvLayer A w m) q k}
    else
      {q | q ∈ kvLayer A w m k ∧ ¬ AcceptFree A w (kvLayer A w m) q k}

private theorem mem_kvLayer_odd {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (j k : ℕ) (q : Q) :
    q ∈ kvLayer A w (2 * j + 1) k ↔
      q ∈ kvLayer A w (2 * j) k ∧ ¬ Endangered A w (kvLayer A w (2 * j)) q k := by
  simp only [kvLayer, even_two, Even.mul_right, ↓reduceIte, Set.mem_ofPred_eq]

private theorem kvLayer_succ_subset {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (m k : ℕ) : kvLayer A w (m + 1) k ⊆ kvLayer A w m k := fun _ hq => by
  simp only [kvLayer] at hq
  split_ifs at hq <;> exact hq.1

private theorem kvLayer_antitone {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (k : ℕ) : kvLayer A w m₂ k ⊆ kvLayer A w m₁ k := by
  induction m₂, hle using Nat.le_induction with
  | base => exact subset_rfl
  | succ _ _ ih => exact subset_trans (kvLayer_succ_subset A w _ k) ih

private theorem kvLayer_backward {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (m : ℕ) : ∀ {k : ℕ} {q q' : Q},
      q ∈ kvReach A w k → A.Tr q (w k) q' →
      q' ∈ kvLayer A w m (k + 1) → q ∈ kvLayer A w m k := by
  induction m with
  | zero => exact fun hq _ _ => hq
  | succ m ih =>
    intro k q q' hq hstep hq'
    have hqm := ih hq hstep (kvLayer_succ_subset A w m (k + 1) hq')
    simp only [kvLayer] at hq' ⊢
    split_ifs at hq' ⊢
    · exact ⟨hqm, fun ⟨B, hB⟩ => hq'.2 ⟨B, fun k' hk' q'' hpath =>
        hB k' hk' q'' (pathIn_cons hqm hstep hpath)⟩⟩
    · exact ⟨hqm, fun hfree => hq'.2 fun k' q'' hpath =>
        hfree k' q'' (pathIn_cons hqm hstep hpath)⟩

private theorem exists_nonEndangered_step {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) (w : ωSequence α) (V : ℕ → Set Q) {q : Q} {k : ℕ}
    (hne : ¬ Endangered A w V q k) :
    ∃ q', A.Tr q (w k) q' ∧ q' ∈ V (k + 1) ∧ ¬ Endangered A w V q' (k + 1) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  by_contra hall
  have hbound : ∀ q' : Q, ∃ B : ℕ,
      A.Tr q (w k) q' → q' ∈ V (k + 1) → ∀ k' ≥ B, ∀ q'', ¬ PathIn A w V q' (k + 1) q'' k' :=
    fun q' => by
      by_cases h : A.Tr q (w k) q' ∧ q' ∈ V (k + 1)
      · obtain ⟨B, hB⟩ : Endangered A w V q' (k + 1) := by
          by_contra hnot
          exact hall ⟨q', h.1, h.2, hnot⟩
        exact ⟨B, fun _ _ => hB⟩
      · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose B hB using hbound
  refine hne ⟨max (k + 1) (univ.sup B), fun k' hk' q'' ⟨_, r, hr1, hr2, hV, htr⟩ => ?_⟩
  exact hB (r (k + 1)) (hr1 ▸ htr k le_rfl (by omega)) (hV (k + 1) (by omega) (by omega))
    k' (le_trans (le_trans (Finset.le_sup (mem_univ _)) (le_max_right _ _)) hk') q''
    ⟨by omega, r, rfl, hr2, fun t ht1 ht2 => hV t (by omega) ht2,
      fun t ht1 ht2 => htr t (by omega) ht2⟩

private theorem exists_inf_path_in_odd_layer {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) (w : ωSequence α) (j : ℕ) {q₀ : Q} {k₀ : ℕ}
    (hq₀ : q₀ ∈ kvLayer A w (2 * j + 1) k₀) :
    ∃ π : ℕ → Q, π k₀ = q₀ ∧
      ∀ k ≥ k₀, π k ∈ kvLayer A w (2 * j + 1) k ∧ A.Tr (π k) (w k) (π (k + 1)) := by
  classical
  have hstep : ∀ k (s : {q // q ∈ kvLayer A w (2 * j + 1) k}),
      ∃ q', A.Tr s.val (w k) q' ∧ q' ∈ kvLayer A w (2 * j + 1) (k + 1) := fun k ⟨q, hq⟩ => by
    obtain ⟨q', hst, hq'V, hq'ne⟩ :=
      exists_nonEndangered_step A w (kvLayer A w (2 * j)) ((mem_kvLayer_odd ..).mp hq).2
    exact ⟨q', hst, (mem_kvLayer_odd ..).mpr ⟨hq'V, hq'ne⟩⟩
  let seq : ∀ d, {q // q ∈ kvLayer A w (2 * j + 1) (k₀ + d)} :=
    Nat.rec ⟨q₀, hq₀⟩ fun d s =>
      ⟨(hstep (k₀ + d) s).choose, by
        simpa only [Nat.add_assoc] using (hstep (k₀ + d) s).choose_spec.2⟩
  have hval : ∀ {a b}, a = b → (seq a).val = (seq b).val := fun h => h ▸ rfl
  refine ⟨fun k => (seq (k - k₀)).val, hval (Nat.sub_self k₀), fun k hk => ?_⟩
  have hkd : k₀ + (k - k₀) = k := by omega
  refine ⟨by have h := (seq (k - k₀)).property; simpa only [hkd] using h, ?_⟩
  dsimp only
  rw [hval (show k + 1 - k₀ = k - k₀ + 1 by omega)]
  exact congrArg w hkd ▸ (hstep (k₀ + (k - k₀)) (seq (k - k₀))).choose_spec.1

private theorem exists_acceptFree_reachable {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A)
    (j : ℕ) {q₀ : Q} {k₀ : ℕ} (hq₀ : q₀ ∈ kvLayer A w (2 * j + 1) k₀) :
    ∃ (kStar : ℕ) (qStar : Q), PathIn A w (kvLayer A w (2 * j + 1)) q₀ k₀ qStar kStar ∧
      AcceptFree A w (kvLayer A w (2 * j + 1)) qStar kStar := by
  classical
  by_contra hno
  push Not at hno
  let V := kvLayer A w (2 * j + 1)
  have hnext : ∀ (k : ℕ) (q : Q), PathIn A w V q₀ k₀ q k →
      ∃ (k' : ℕ) (q' : Q), PathIn A w V q₀ k₀ q' k' ∧ HasAccSeg A w k k' q q' := by
    intro k q hpath
    have hqV : q ∈ V k := pathIn_mem_right hpath
    obtain ⟨q₁, hstep1, hq₁G, hq₁ne⟩ :=
      exists_nonEndangered_step A w (kvLayer A w (2 * j)) ((mem_kvLayer_odd ..).mp hqV).2
    have hq₁V : q₁ ∈ V (k + 1) := (mem_kvLayer_odd ..).mpr ⟨hq₁G, hq₁ne⟩
    have hnotfree := hno (k + 1) q₁ (pathIn_trans hpath (pathIn_cons hqV hstep1 (pathIn_refl hq₁V)))
    simp only [AcceptFree, not_forall, not_not] at hnotfree
    obtain ⟨k', q', hpath', hacc'⟩ := hnotfree
    have hseg := pathIn_cons hqV hstep1 hpath'
    have ⟨_, r, hr1, hr2, _, htr⟩ := hseg
    exact ⟨k', q', pathIn_trans hpath hseg, r, hr1, hr2, htr, k', hpath'.1, le_rfl,
      hr2.symm ▸ hacc'⟩
  let Seg := Σ' (k : ℕ) (q : Q), PathIn A w V q₀ k₀ q k
  let segs : ℕ → Seg := Nat.rec ⟨k₀, q₀, pathIn_refl hq₀⟩ fun _ s =>
    let h := hnext s.1 s.2.1 s.2.2
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩
  obtain ⟨qInit, hqInit, hinit⟩ :=
    kvReach_hasRunSeg A w (kvLayer_antitone A w (Nat.zero_le _) k₀ hq₀)
  exact hw (run_of_inf_accSegs (m := fun m => (segs m).1) (q := fun m => (segs m).2.1)
    hqInit hinit fun m => (hnext (segs m).1 (segs m).2.1 (segs m).2.2).choose_spec.choose_spec.2)

open Classical in
private theorem kvLayer_width_drop {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A) :
    ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (univ.filter (fun q => q ∈ kvLayer A w (2 * j) k)).card ≤ Fintype.card Q - j := by
  intro j
  induction j with
  | zero =>
    exact ⟨0, fun k _ => by
      simpa only [Finset.card_univ, Nat.sub_zero] using Finset.card_filter_le (univ : Finset Q) _⟩
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hempty : ∀ k ≥ N, ∀ q : Q, q ∉ kvLayer A w (2 * j + 1) k
    · refine ⟨N, fun k hk => ?_⟩
      have hsub : univ.filter (fun q => q ∈ kvLayer A w (2 * (j + 1)) k) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun q _ hq =>
          hempty k hk q (kvLayer_succ_subset A w (2 * j + 1) k hq)
      simp [hsub]
    · push Not at hempty
      obtain ⟨k₀, hk₀, q₀, hq₀⟩ := hempty
      obtain ⟨kStar, qStar, hpathStar, hfreeStar⟩ := exists_acceptFree_reachable A hw j hq₀
      obtain ⟨π, hπ0, hπ⟩ := exists_inf_path_in_odd_layer A w j (pathIn_mem_right hpathStar)
      refine ⟨kStar, fun k hk => ?_⟩
      have hπk_free : AcceptFree A w (kvLayer A w (2 * j + 1)) (π k) k := fun k' q' hpath' =>
        hfreeStar k' q' (pathIn_trans ⟨hk, π, hπ0, rfl, fun t ht _ => (hπ t ht).1,
          fun t ht _ => (hπ t ht).2⟩ hpath')
      have hπk_not_next : π k ∉ kvLayer A w (2 * (j + 1)) k := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
        simp only [kvLayer, Nat.not_even_iff_odd.mpr ⟨j, rfl⟩, ↓reduceIte, Set.mem_ofPred_eq,
          not_and, not_not]
        exact fun _ => hπk_free
      have hssub : univ.filter (fun q => q ∈ kvLayer A w (2 * (j + 1)) k) ⊂
          univ.filter (fun q => q ∈ kvLayer A w (2 * j) k) :=
        (Finset.ssubset_iff_of_subset fun q hq => Finset.mem_filter.mpr ⟨mem_univ _,
          kvLayer_antitone A w (by omega) k (Finset.mem_filter.mp hq).2⟩).mpr
          ⟨π k, Finset.mem_filter.mpr ⟨mem_univ _, kvLayer_succ_subset A w (2 * j) k (hπ k hk).1⟩,
            fun h => hπk_not_next (Finset.mem_filter.mp h).2⟩
      have := Finset.card_lt_card hssub
      have := hN k (by have := hpathStar.1; omega)
      omega

private theorem kvLayer_top_empty {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A) (k : ℕ) (q : Q) :
    q ∉ kvLayer A w (2 * Fintype.card Q + 1) k := by
  classical
  obtain ⟨N, hN⟩ := kvLayer_width_drop A hw (Fintype.card Q)
  rw [mem_kvLayer_odd, not_and, not_not]
  refine fun _ => ⟨N, fun k' hk' q' hpath => ?_⟩
  have hcard := hN k' hk'
  have hpos : 0 < (univ.filter (fun x => x ∈ kvLayer A w (2 * Fintype.card Q) k')).card :=
    Finset.card_pos.mpr ⟨q', Finset.mem_filter.mpr ⟨mem_univ _, pathIn_mem_right hpath⟩⟩
  omega

end Cslib.Automata.Omega

namespace Cslib.Automata.NA.Buchi

open Cslib.Automata.Omega

/-- Kupferman–Vardi NBA complementation theorem (2001): `A.kvComplement` accepts `(language A)ᶜ`
over any alphabet `α` (including empty `Q` and empty or infinite `α`). -/
@[simp] theorem kvComplement_language_eq {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) : language A.kvComplement = (language A)ᶜ := by
  classical
  refine ωLanguage.mem_ext fun w => ⟨?_, ?_⟩
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩ ⟨r, ⟨hr0, hrstep⟩, hrinf⟩
    simp only [kvComplement, Set.mem_ofPred_eq, frequently_atTop] at h0 hinf
    have hsome k : ∃ ρ, (R k).1 (r k) = some ρ :=
      Nat.rec (Option.isSome_iff_exists.mp (h0.2.1 (r 0) hr0))
        (fun k ih => ih.elim fun ρ hρ => ((hstep k).2.1 _ _ ρ hρ (hrstep k)).imp fun _ h => h.1) k
    choose ρ hρ using hsome
    obtain ⟨k₀, hk₀⟩ := WellFoundedLT.antitone_chain_condition
      (antitone_nat_of_succ_le (f := fun k => (ρ k).val) fun k =>
        ((hstep k).2.1 _ _ (ρ k) (hρ k) (hrstep k)).elim fun _ ⟨hρ', hle⟩ =>
          Option.some.inj ((hρ (k + 1)).symm.trans hρ') ▸ hle)
    obtain ⟨k₁, hk₁, hacc₁⟩ := frequently_atTop.mp hrinf k₀
    have heven_ge k (hk : k₀ ≤ k) : Even (ρ k).val :=
      (hk₀ k hk) ▸ (hk₀ k₁ hk₁).symm ▸
        (match k₁ with | 0 => h0.1 | k + 1 => (hstep k).1 : A.IsAcceptEven (R k₁).1)
          (r k₁) hacc₁ (ρ k₁) (hρ k₁)
    obtain ⟨t₁, ht₁, ht₁_empty⟩ := hinf k₀
    obtain ⟨t₂, ht₂, ht₂_empty⟩ := hinf (t₁ + 1)
    have hoblig k (hk : t₁ + 1 ≤ k) : (R k).2 (r k) = true := by
      induction k, hk using Nat.le_induction with
      | base =>
        rcases (hstep t₁).2.2 with ⟨_, h⟩ | ⟨⟨q, hq⟩, _⟩ <;> grind [heven_ge (t₁ + 1), hρ (t₁ + 1)]
      | succ k hk ih =>
        rcases (hstep k).2.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> grind [heven_ge (k + 1), hρ (k + 1), hrstep k]
    exact Bool.false_ne_true ((ht₂_empty (r t₂)).symm.trans (hoblig t₂ ht₂))
  · intro hw
    have hex k q : ∃ m, q ∉ kvLayer A w (m + 1) k :=
      ⟨2 * Fintype.card Q, kvLayer_top_empty A hw k q⟩
    let rk k q : Fin (2 * Fintype.card Q + 1) :=
      ⟨Nat.find (hex k q), Nat.lt_succ_of_le (Nat.find_min' (hex k q) (kvLayer_top_empty A hw k q))⟩
    have hrk_not k q : q ∉ kvLayer A w ((rk k q).val + 1) k := Nat.find_spec (hex k q)
    have hrk_mem {k q} (hq : q ∈ kvReach A w k) : q ∈ kvLayer A w (rk k q).val k := by
      cases hm : (rk k q).val with
      | zero => exact hq
      | succ m' =>
        exact not_not.mp (Nat.find_min (hex k q) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m') hm.symm))
    have hrk_step {k q q'} (hq : q ∈ kvReach A w k) (htr : A.Tr q (w k) q') :
        rk (k + 1) q' ≤ rk k q := by
      by_contra hgt
      exact hrk_not k q (kvLayer_backward A w ((rk k q).val + 1) hq htr
        (kvLayer_antitone A w (Fin.not_le.mp hgt) (k + 1) (hrk_mem ⟨q, hq, htr⟩)))
    let g : ℕ → LevelRanking Q := fun k q => if q ∈ kvReach A w k then some (rk k q) else none
    have hg_some {k q r} (hr : g k q = some r) : q ∈ kvReach A w k ∧ r = rk k q := by
      by_cases hq : q ∈ kvReach A w k <;> simp_all [g]
    have hg_even k : A.IsAcceptEven (g k) := fun q hqacc r hr => by
      obtain ⟨hq, rfl⟩ := hg_some hr
      by_contra hodd
      have hnot := hrk_not k q
      simp only [kvLayer, hodd, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not] at hnot
      exact hnot (hrk_mem hq) k q (pathIn_refl (hrk_mem hq)) hqacc
    have hg_covers k : A.CoversRank (w k) (g k) (g (k + 1)) := fun q q' r hr hstep =>
      (hg_some hr).elim fun hqR hr' => ⟨rk (k + 1) q',
        by simp only [g, show q' ∈ kvReach A w (k + 1) from ⟨q, hqR, hstep⟩, ↓reduceIte],
        hr' ▸ hrk_step hqR hstep⟩
    let o : ℕ → Q → Bool := Nat.rec (fun _ => false) fun k oc q' =>
      decide ((∃ r', g (k + 1) q' = some r' ∧ Even r'.val) ∧
        ((∀ q, oc q = false) ∨ ∃ q, oc q = true ∧ A.Tr q (w k) q'))
    have ho_iff k q' : o (k + 1) q' = true ↔ (∃ r', g (k + 1) q' = some r' ∧ Even r'.val) ∧
        ((∀ q, o k q = false) ∨ ∃ q, o k q = true ∧ A.Tr q (w k) q') := decide_eq_true_iff
    have ho_step k : A.NextOblig (w k) (g (k + 1)) (o k) (o (k + 1)) :=
      (Classical.em (∀ q, o k q = false)).elim
        (fun h => Or.inl ⟨h, fun q' => (ho_iff k q').trans ⟨(·.1), fun h' => ⟨h', Or.inl h⟩⟩⟩)
        fun hall => (not_forall.mp hall).elim fun q hq =>
          Or.inr ⟨⟨q, Bool.eq_true_of_not_eq_false hq⟩, fun q' =>
            (ho_iff k q').trans ⟨fun ⟨h1, h2⟩ => ⟨h2.resolve_left hall, h1⟩,
              fun ⟨h1, h2⟩ => ⟨h2, Or.inr h1⟩⟩⟩
    refine ⟨⟨fun k => (g k, o k)⟩, ⟨⟨hg_even 0, fun q hq => by simp [g, kvReach, hq],
      fun _ => rfl⟩, fun k => ⟨hg_even (k + 1), hg_covers k, ho_step k⟩⟩,
      frequently_atTop.mpr fun N => ?_⟩
    by_contra hno
    simp only [kvComplement, ωSequence.get_fun, Set.mem_ofPred_eq, not_exists, not_and,
      not_forall] at hno
    obtain ⟨ρ, hρP, hρtr⟩ := exists_inf_chain (L := fun d => {q | o (N + d) q = true})
      (E := fun d q q' => A.Tr q (w (N + d)) q')
      (fun d => (hno (N + d) (by omega)).imp fun _ hq => Bool.eq_true_of_not_eq_false hq)
      fun d q' hq' => ((ho_iff (N + d) q').mp hq').2.resolve_left fun hall =>
        (hno (N + d) (by omega)).elim fun q hq => hq (hall q)
    have hρinfo d : ρ (d + 1) ∈ kvReach A w (N + d + 1) ∧ Even (rk (N + d + 1) (ρ (d + 1))).val :=
      (((ho_iff (N + d) (ρ (d + 1))).mp (hρP (d + 1))).1).elim fun _ ⟨hr', hev⟩ =>
        let ⟨hqR, hr⟩ := hg_some hr'
        ⟨hqR, hr ▸ hev⟩
    obtain ⟨d₀, hd₀⟩ := WellFoundedLT.antitone_chain_condition
      (antitone_nat_of_succ_le (f := fun d => (rk (N + d + 1) (ρ (d + 1))).val) fun d => by
        simpa only [Nat.add_assoc] using Fin.le_def.mp (hrk_step (hρinfo d).1
          (by simpa only [Nat.add_assoc] using hρtr (d + 1))))
    have hnot0 := hrk_not (N + d₀ + 1) (ρ (d₀ + 1))
    simp only [kvLayer, (hρinfo d₀).2, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not] at hnot0
    obtain ⟨B, hB⟩ := hnot0 (hrk_mem (hρinfo d₀).1)
    exact hB (max B (N + d₀ + 1)) (le_max_left _ _) (ρ (max B (N + d₀ + 1) - N))
      ⟨le_max_right _ _, fun t => ρ (t - N), by simp [show N + d₀ + 1 - N = d₀ + 1 by omega], rfl,
      fun t ht1 _ => by
        have h := hrk_mem (hρinfo (t - N - 1)).1
        rw [← hd₀ (t - N - 1) (by omega)] at h
        rwa [show N + (t - N - 1) + 1 = t by omega, show t - N - 1 + 1 = t - N by omega] at h,
      fun t ht1 _ => by
        simpa only [show N + (t - N) = t by omega, show t - N + 1 = t + 1 - N by omega] using
          hρtr (t - N)⟩

end Cslib.Automata.NA.Buchi

namespace Cslib.ωLanguage

/-- Complement closure of ω-regular languages over an arbitrary (possibly empty,
universe-polymorphic) alphabet via Kupferman–Vardi complementation, generalizing upstream
`ωLanguage.IsRegular.compl` (which assumes `Symbol : Type` and `[Inhabited Symbol]`). -/
theorem IsRegular.compl_kv {Symbol : Type*} {p : ωLanguage Symbol} (h : p.IsRegular) :
    pᶜ.IsRegular := by
  classical
  obtain ⟨Q, _, A, rfl⟩ := h
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Automata.Omega.KVState Q, inferInstance, A.kvComplement, A.kvComplement_language_eq⟩

end Cslib.ωLanguage

namespace Cslib.Automata.NA.Buchi

private theorem language_le_of_lasso {P₁ P₂ α : Type*} [Finite P₁] [Finite P₂]
    (B₁ : NA.Buchi P₁ α) (B₂ : NA.Buchi P₂ α)
    (hL : ∀ (u v : List α) (hv : v ≠ []),
      u ++ω ωSequence.cycle v hv ∈ language B₁ → u ++ω ωSequence.cycle v hv ∈ language B₂) :
    language B₁ ≤ language B₂ := by
  classical
  obtain ⟨S, _, C, hC⟩ := (ωLanguage.isRegular_iff.mpr ⟨P₁, inferInstance, B₁, rfl⟩).inf
    (ωLanguage.isRegular_iff.mpr ⟨P₂, inferInstance, B₂, rfl⟩).compl_kv
  have : Fintype S := Fintype.ofFinite S
  intro w hw₁
  by_contra hw₂
  obtain ⟨u, v, hv, _, _, hmem⟩ := (nonempty_iff_bounded_lasso C).mp ⟨w, hC.symm ▸ ⟨hw₁, hw₂⟩⟩
  rw [hC, ωLanguage.mem_inf, ωLanguage.mem_compl] at hmem
  exact hmem.2 (hL u v hv hmem.1)

/-- Lasso extensionality: two finite NBAs have equal ω-languages iff they agree on every
ultimately periodic lasso word `u ++ω v^ω`. -/
theorem language_eq_iff_lasso {Q₁ Q₂ α : Type*} [Finite Q₁] [Finite Q₂]
    (A₁ : NA.Buchi Q₁ α) (A₂ : NA.Buchi Q₂ α) :
    language A₁ = language A₂ ↔
      ∀ (u v : List α) (hv : v ≠ []),
        u ++ω ωSequence.cycle v hv ∈ language A₁ ↔
          u ++ω ωSequence.cycle v hv ∈ language A₂ :=
  ⟨fun h _ _ _ => h ▸ Iff.rfl, fun h => le_antisymm
    (language_le_of_lasso A₁ A₂ fun u v hv => (h u v hv).mp)
    (language_le_of_lasso A₂ A₁ fun u v hv => (h u v hv).mpr)⟩

end Cslib.Automata.NA.Buchi

namespace Cslib.Automata.Omega

/-! ### Part 2: Michel's (1988) factorial state lower bound for Büchi complementation -/

/-- Michel's `(n + 1)`-state NBA over `Option (Fin n)` (`none` = separator `#` and sole accept
state; `some i` waits to witness a consecutive transition `some i → some j` inside `Fin n`). -/
@[expose] def michelNBA (n : ℕ) : NA.Buchi (Option (Fin n)) (Option (Fin n)) where
  Tr q a q' := match q with
    | none => ∃ j : Fin n, a = some j ∧ q' = some j
    | some i => q' = some i ∨ (a = some i ∧ q' = none)
  start := Set.univ
  accept := {q | q = none}

/-- Periodic fooling word `([some (π 0), …, some (π (n - 1)), none])^ω` for
`π : Equiv.Perm (Fin n)`. -/
@[expose] def michelPermWord {n : ℕ} (π : Equiv.Perm (Fin n)) : ωSequence (Option (Fin n)) :=
  ωSequence.cycle ((List.ofFn fun k : Fin n => some (π k)) ++ [none])
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil none []))

private theorem michelPermWord_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    michelPermWord π k =
      if h : k % (n + 1) < n then some (π ⟨k % (n + 1), h⟩) else none := by
  have hlen : ((List.ofFn fun j : Fin n => some (π j)) ++ [none]).length = n + 1 := by simp
  simp only [michelPermWord, ωSequence.get_cycle]
  split_ifs with h
  · rw [List.getElem_append_left (by simp [hlen, h]), List.getElem_ofFn]
    exact congrArg (some ∘ π) (Fin.ext (congrArg (k % ·) hlen))
  · rw [List.getElem_append_right (by simp [hlen]; omega)]
    have hlt : k % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
    simp [hlen, show k % (n + 1) - n = 0 by omega]

/-- Every permutation word `michelPermWord π` belongs to `(language (michelNBA n))ᶜ`. -/
theorem michelPermWord_mem_compl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    michelPermWord π ∈ (language (michelNBA n))ᶜ := by
  classical
  rintro ⟨r, ⟨_, hstep⟩, hinf⟩
  simp only [LTS.OmegaExecution, michelNBA] at hstep
  simp only [frequently_atTop, michelNBA, Set.mem_ofPred_eq] at hinf
  have hcontra : ∀ (d : ℕ) (t : ℕ) (j : Fin n), n - (π.symm j).val = d →
      r t = none → r (t + 1) = some j → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t j hd ht hnext
      have hex : ∃ t', t + 1 ≤ t' ∧ r t' = none := hinf (t + 1)
      let t' := Nat.find hex
      have ht'_ge : t + 1 ≤ t' := (Nat.find_spec hex).1
      have ht'_eq : r t' = none := (Nat.find_spec hex).2
      have ht'_gt : t + 1 < t' := by grind
      have hstay u (hu1 : t + 1 ≤ u) (hu2 : u < t') : r u = some j := by
        induction u, hu1 using Nat.le_induction with
        | base => exact hnext
        | succ u hu1 ihu =>
          have hs := hstep u
          rw [ihu (by omega)] at hs
          exact hs.resolve_right fun ⟨_, hn⟩ => Nat.find_min hex hu2 ⟨by omega, hn⟩
      have hs_prev := hstep (t' - 1)
      rw [hstay (t' - 1) (by omega) (by omega), show t' - 1 + 1 = t' by omega, ht'_eq] at hs_prev
      have hw_prev := (hs_prev.resolve_left (by simp)).1
      obtain ⟨j', hw_cur, hr_cur⟩ : ∃ j', michelPermWord π t' = some j' ∧ r (t' + 1) = some j' := by
        simpa only [ht'_eq] using hstep t'
      rw [michelPermWord_apply] at hw_prev hw_cur
      split_ifs at hw_prev with hp
      split_ifs at hw_cur with hc
      have hmod : t' % (n + 1) = (t' - 1) % (n + 1) + 1 := by
        conv_lhs => rw [show t' = (t' - 1) + 1 by omega]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt (by omega)]
      have := Equiv.symm_apply_apply π ⟨(t' - 1) % (n + 1), hp⟩
      have := Equiv.symm_apply_apply π ⟨t' % (n + 1), hc⟩
      exact ih (n - (π.symm j').val) (by grind) t' j' rfl ht'_eq hr_cur
  obtain ⟨t, _, ht⟩ := hinf 0
  obtain ⟨j, _, hnext⟩ : ∃ j, michelPermWord π t = some j ∧ r (t + 1) = some j := by
    simpa only [ht] using hstep t
  exact hcontra (n - (π.symm j).val) t j rfl ht hnext

private theorem exists_adj_descent_of_perm_ne {n : ℕ} {π σ : Equiv.Perm (Fin n)} (hne : π ≠ σ) :
    ∃ (k : ℕ) (hk : k + 1 < n),
      (σ.symm (π ⟨k + 1, hk⟩)).val < (σ.symm (π ⟨k, by omega⟩)).val := by
  by_contra hall
  push Not at hall
  let τ : Equiv.Perm (Fin n) := π.trans σ.symm
  have hge : ∀ i : Fin n, i.val ≤ (τ i).val := fun ⟨i, hi⟩ => by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (lt_of_le_of_ne (hall i hi) fun h =>
          Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val (τ.injective (Fin.ext h)))))
  have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (τ i).val := (Equiv.sum_comp τ Fin.val).symm
  have hτ : ∀ i : Fin n, τ i = i := fun i =>
    Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ => hge j).mp hsum i (mem_univ i)).symm
  exact hne (Equiv.ext fun i => σ.symm.injective ((hτ i).trans (Equiv.symm_apply_apply σ i).symm))

private theorem michel_hasAccSeg_of_adj {n : ℕ} {w : ωSequence (Option (Fin n))} {a L : ℕ}
    {i j : Fin n} (h : ∃ p, p + 1 < L ∧ w (a + p) = some i ∧ w (a + p + 1) = some j) :
    HasAccSeg (michelNBA n) w a (a + L) (some i) (some j) := by
  obtain ⟨p, hp, hwp, hwp1⟩ := h
  refine ⟨fun t => if t ≤ a + p then some i else if t = a + p + 1 then none else some j,
    by simp, by grind, fun t ht1 ht2 => ?_, a + p + 1, by omega, by omega, by grind [michelNBA]⟩
  dsimp only
  split_ifs <;> grind [michelNBA]

private theorem exists_perm_block_offset {n : ℕ} (π : Equiv.Perm (Fin n))
    (t₁ t₂ : ℕ) (hlen : 2 * (n + 1) ≤ t₂ - t₁) :
    ∃ off : ℕ, off + n ≤ t₂ - t₁ ∧
      ∀ (k : ℕ) (hk : k < n), michelPermWord π (t₁ + (off + k)) = some (π ⟨k, hk⟩) := by
  let q := (t₁ + n) / (n + 1)
  have hdiv : q * (n + 1) + (t₁ + n) % (n + 1) = t₁ + n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (t₁ + n) (n + 1)
  have hmod_lt : (t₁ + n) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
  refine ⟨q * (n + 1) - t₁, by omega, fun k hk => ?_⟩
  rw [show t₁ + (q * (n + 1) - t₁ + k) = q * (n + 1) + k by omega, michelPermWord_apply]
  have hmod : (q * (n + 1) + k) % (n + 1) = k := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp [hmod, hk]

/-- Michel's (1988) factorial lower bound: for every `n : ℕ`, every finite NBA accepting
`(language (michelNBA n))ᶜ` has at least `n!` states, whereas `michelNBA n` has `n + 1` states. -/
theorem michel_complement_card_ge_factorial (n : ℕ) {Q : Type*} [Fintype Q]
    (B : NA.Buchi Q (Option (Fin n))) (hB : language B = (language (michelNBA n))ᶜ) :
    n.factorial ≤ Fintype.card Q := by
  classical
  have hex_state (π : Equiv.Perm (Fin n)) : ∃ q ∈ B.accept,
      ∃ r : ωSequence Q, B.Run (michelPermWord π) r ∧ ∃ᶠ k in atTop, r k = q := by
    obtain ⟨r, hrun, hinf⟩ := hB.symm ▸ michelPermWord_mem_compl π
    exact (ωSequence.frequently_in_finite_type.mp hinf).imp fun _ ⟨hqacc, hqinf⟩ =>
      ⟨hqacc, r, hrun, hqinf⟩
  choose f hf_acc r_of hr_run hf_inf using hex_state
  have hinj : Function.Injective f := fun π σ hfeq => by
    by_contra hne
    have hinf_σ : ∃ᶠ k in atTop, r_of σ k = f π := hfeq.symm ▸ hf_inf σ
    obtain ⟨t₁, _, ht₁⟩ := frequently_atTop.mp (hf_inf π) 0
    obtain ⟨t₂, ht₂ge, ht₂⟩ := frequently_atTop.mp (hf_inf π) (t₁ + 2 * (n + 1))
    obtain ⟨s₁, _, hs₁⟩ := frequently_atTop.mp hinf_σ 0
    obtain ⟨s₂, hs₂ge, hs₂⟩ := frequently_atTop.mp hinf_σ (s₁ + 2 * (n + 1))
    let lx := t₂ - t₁
    let ly := s₂ - s₁
    let L := lx + ly
    let m j := t₁ + j * L
    have hm j : m (j + 1) = m j + L := by simp only [m, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    let segWord d := if d < lx then michelPermWord π (t₁ + d) else michelPermWord σ (s₁ + (d - lx))
    let wSplice : ωSequence (Option (Fin n)) := ⟨fun k =>
      if k < t₁ then michelPermWord π k else segWord ((k - t₁) % L)⟩
    have hw_seg j d (hd : d < L) : wSplice (m j + d) = segWord d := by
      simp only [wSplice, m, ωSequence.get_fun, show ¬ t₁ + j * L + d < t₁ by omega, ↓reduceIte,
        show t₁ + j * L + d - t₁ = j * L + d by omega, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hd]
    have hw_in_B : wSplice ∈ language B := by
      refine run_of_inf_accSegs (m := m) (q := fun _ => f π) (hr_run π).start
        ⟨r_of π, rfl, by simpa [m] using ht₁, fun t _ ht => by
          simpa only [wSplice, ωSequence.get_fun, show t < t₁ by grind, ↓reduceIte] using
            (hr_run π).trans t⟩ fun j => ?_
      refine ⟨fun t =>
          if t - m j < lx then r_of π (t₁ + (t - m j)) else r_of σ (s₁ + (t - m j - lx)),
        by grind, by grind [hm j], fun t ht1 ht2 => by
          have := hw_seg j (t - m j) (by grind [hm j])
          grind [(hr_run π).trans (t₁ + (t - m j)), (hr_run σ).trans (s₁ + (t - m j - lx)), hm j],
        m (j + 1), by grind [hm j], le_rfl, by grind [hm j, hf_acc π]⟩
    rw [hB] at hw_in_B
    apply hw_in_B
    obtain ⟨k, hk, hdesc⟩ := exists_adj_descent_of_perm_ne hne
    let i₁ := (σ.symm (π ⟨k + 1, hk⟩)).val
    let i₂ := (σ.symm (π ⟨k, by omega⟩)).val
    let M := i₂ - i₁ + 1
    have hMpos : 0 < M := by omega
    let stateOf c : Fin n := σ ⟨i₁ + c % M, by grind [Nat.mod_lt c hMpos]⟩
    obtain ⟨offX, hoffX, hgetX⟩ := exists_perm_block_offset π t₁ t₂ (by omega)
    obtain ⟨offY, hoffY, hgetY⟩ := exists_perm_block_offset σ s₁ s₂ (by omega)
    refine run_of_inf_accSegs (m := m) (q := fun j => some (stateOf j)) trivial
      ⟨fun _ => some (stateOf 0), rfl, rfl, fun _ _ _ => Or.inl rfl⟩ fun j => ?_
    rw [hm j]
    obtain ⟨p, hp, h1, h2⟩ : ∃ p, p + 1 < L ∧ segWord p = some (stateOf j) ∧
        segWord (p + 1) = some (stateOf (j + 1)) := by
      by_cases hlast : j % M < i₂ - i₁
      · have hmod1 : (j + 1) % M = j % M + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega)]
        exact ⟨lx + (offY + (i₁ + j % M)), by omega,
          by simpa [segWord, show ¬ lx + (offY + (i₁ + j % M)) < lx by omega] using
            hgetY (i₁ + j % M) (by omega),
          by simpa [segWord, stateOf, hmod1, Nat.add_assoc,
            show ¬ lx + (offY + (i₁ + j % M)) + 1 < lx by omega,
            show lx + (offY + (i₁ + j % M)) + 1 - lx = offY + (i₁ + j % M + 1) by omega] using
            hgetY (i₁ + j % M + 1) (by omega)⟩
      · have hjm : j % M = i₂ - i₁ := by grind [Nat.mod_lt j hMpos]
        have hmod1 : (j + 1) % M = 0 := by
          rw [Nat.add_mod, hjm, Nat.mod_eq_of_lt (by omega : 1 < M), show i₂ - i₁ + 1 = M from rfl,
            Nat.mod_self]
        have hst0 : stateOf j = π ⟨k, by omega⟩ := by
          grind [Equiv.apply_symm_apply σ (π ⟨k, by omega⟩), Fin.ext_iff]
        have hst1 : stateOf (j + 1) = π ⟨k + 1, hk⟩ := by
          grind [Equiv.apply_symm_apply σ (π ⟨k + 1, hk⟩), Fin.ext_iff]
        exact ⟨offX + k, by omega,
          by simpa [segWord, hst0, show offX + k < lx by omega] using hgetX k (by omega),
          by simpa [segWord, hst1, Nat.add_assoc, show offX + (k + 1) < lx by omega] using
            hgetX (k + 1) hk⟩
    exact michel_hasAccSeg_of_adj ⟨p, hp, by rw [hw_seg j p (by omega), h1],
      by rw [Nat.add_assoc, hw_seg j (p + 1) hp, h2]⟩
  exact (Fintype.card_perm.trans (by simp)).symm.trans_le (Fintype.card_le_of_injective f hinj)

/-- Reindexed `Fin m` form of Michel's lower bound: for every `m ≥ 1`, an explicit `m`-state NBA
over `Fin m` requires at least `(m - 1)!` states in every complementing NBA. -/
theorem exists_fin_nba_complement_ge_pred_factorial {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : NA.Buchi (Fin m) (Fin m),
      ∀ (Q : Type*) [Fintype Q] (B : NA.Buchi Q (Fin m)),
        language B = (language A)ᶜ → (m - 1).factorial ≤ Fintype.card Q := by
  let n := m - 1
  let e : Option (Fin n) ≃ Fin m := {
    toFun := fun | none => ⟨0, by omega⟩ | some i => ⟨i.val + 1, by omega⟩
    invFun := fun j => if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
    left_inv := fun | none => rfl | some i => by simp
    right_inv := fun j => by
      dsimp only
      split_ifs with h <;> ext <;> dsimp only <;> omega
  }
  let A₀ : NA.Buchi (Fin m) (Option (Fin n)) := {
    Tr := fun s x t => (michelNBA n).Tr (e.symm s) x (e.symm t)
    start := e.symm ⁻¹' (michelNBA n).start
    accept := e.symm ⁻¹' (michelNBA n).accept
  }
  have hA₀ : language A₀ = language (michelNBA n) := ωLanguage.mem_ext fun _ =>
    ⟨fun ⟨ss, ⟨h₀, hstep⟩, hacc⟩ => ⟨ss.map e.symm, ⟨h₀, hstep⟩, hacc⟩,
     fun ⟨ss, ⟨h₀, hstep⟩, hacc⟩ => ⟨ss.map e,
       ⟨by simpa [A₀] using h₀, fun k => by simpa [A₀] using hstep k⟩, by simpa [A₀] using hacc⟩⟩
  refine ⟨A₀.preimage e.symm, fun Q _ B hB =>
    michel_complement_card_ge_factorial n (B.preimage e) ?_⟩
  rw [NA.Buchi.preimage_language_eq, hB, NA.Buchi.preimage_language_eq, hA₀,
    ωLanguage.preimage_compl, ← ωLanguage.preimage_comp, Equiv.symm_comp_self,
    ωLanguage.preimage_id]

/-- Tight `2^{Θ(n log n)}` Büchi complementation state-complexity pincer combining
Kupferman–Vardi and Michel. -/
theorem buchi_complementation_tight_pincer (n : ℕ) :
    (∃ (Q : Type) (_ : Fintype Q) (B : NA.Buchi Q (Option (Fin n))),
      language B = (language (michelNBA n))ᶜ ∧
      Fintype.card Q = (4 * n + 8) ^ (n + 1)) ∧
    ∀ (Q : Type*) [Fintype Q] (B : NA.Buchi Q (Option (Fin n))),
      language B = (language (michelNBA n))ᶜ → n.factorial ≤ Fintype.card Q :=
  ⟨⟨KVState (Option (Fin n)), inferInstance, (michelNBA n).kvComplement,
    (michelNBA n).kvComplement_language_eq, by
      rw [card_kvState]
      simp only [Fintype.card_option, Fintype.card_fin]
      rw [show 4 * (n + 1) + 4 = 4 * n + 8 by omega]⟩,
    fun _ _ B hB => michel_complement_card_ge_factorial n B hB⟩

end Cslib.Automata.Omega
