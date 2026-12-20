/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# State Complexity of Catenation

Yu [Yu1997, §5.1.1] shows that the catenation of a language accepted by an `m`-state complete DFA
and a language accepted by an `n`-state complete DFA, `n ≥ 2`, is accepted by a DFA with
`m·2^n − 2^(n-1)` states (Theorem 5.2), that this is tight (Theorem 5.1), and that `m` states are
sufficient and necessary when `n = 1` (Theorem 5.3).

Yu's construction pairs a state of the first automaton with a set of states of the second. Here
the same pairs appear as the state `A.eval x` together with the set
`Cslib.ForMathlib.DFA.catStates A B x` of states that `B` reaches on the suffixes `v` of
`x = u v` with `u ∈ L(A)`. The left quotient of `L(A) L(B)` at `x` is determined by this pair
(`Cslib.ForMathlib.DFA.leftQuotient_mul_eq`), and the set contains the start state of `B` whenever
`A.eval x` is accepting. Counting such pairs gives the bound.

## Main definitions

* `Cslib.ForMathlib.DFA.catStates`: the states of the second automaton in Yu's catenation
  automaton, specified by `Cslib.ForMathlib.DFA.mem_catStates` and
  `Cslib.ForMathlib.DFA.mem_catStates_nil`.

## Main results

* `Cslib.ForMathlib.DFA.leftQuotient_mul_eq`,
  `Cslib.ForMathlib.DFA.mem_catStates_append_singleton`,
  `Cslib.ForMathlib.DFA.mem_mul_iff_catStates`: the left quotients of a catenation, the one-letter
  step of the catenation automaton, and its acceptance condition.
* `Cslib.ForMathlib.DFA.stateComplexity_accepts_mul_le_sub`: if the first DFA has `m` states, `k`
  of them accepting, and the second has `n` states, then the catenation has state complexity at
  most `m·2^n − k·2^(n-1)` [Yu1997, §5.1.1, Theorem 5.2];
  `Cslib.ForMathlib.DFA.stateComplexity_accepts_mul_le` is the bound `m·2^n − 2^(n-1)`.
* `Cslib.ForMathlib.Language.exists_stateComplexity_mul_eq`: over three distinct letters, the bound
  `m·2^n − 2^(n-1)` is attained for all `m ≥ 1` and `n ≥ 2` [Yu1997, §5.1.1, Theorem 5.1].
* `Cslib.ForMathlib.DFA.stateComplexity_accepts_mul_le_of_card_eq_one`,
  `Cslib.ForMathlib.Language.exists_stateComplexity_mul_top_eq`: if the second DFA has one state,
  the bound is `m`, and it is attained [Yu1997, §5.1.1, Theorem 5.3].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §5.1][Yu1997]
-/
public section

universe u v w

namespace Cslib.ForMathlib.DFA

open _root_.Language
open _root_.DFA (evalFrom_of_append eval_append_singleton mem_acceptsFrom)

variable {α : Type u} {σ : Type v} {τ : Type w} (A : DFA α σ) (B : DFA α τ)

/-- The states that `B` reaches on the suffixes `v` of `x = u ++ v` with `u ∈ A.accepts`: the
second component of Yu's catenation automaton [Yu1997, §5.1.1, proof of Theorem 5.2]. -/
def catStates (x : List α) : Set τ :=
  {p | ∃ u v, u ++ v = x ∧ u ∈ A.accepts ∧ B.eval v = p}

variable {A B}

theorem mem_catStates {x : List α} {p : τ} :
    p ∈ catStates A B x ↔ ∃ u v, u ++ v = x ∧ u ∈ A.accepts ∧ B.eval v = p :=
  Iff.rfl

theorem mem_catStates_nil {p : τ} :
    p ∈ catStates A B [] ↔ A.start ∈ A.accept ∧ p = B.start := by
  simp only [mem_catStates, List.append_eq_nil_iff, _root_.DFA.mem_accepts, _root_.DFA.eval]
  constructor
  · rintro ⟨u, v, ⟨rfl, rfl⟩, hu, rfl⟩
    exact ⟨hu, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨[], [], ⟨rfl, rfl⟩, h, rfl⟩

private theorem mem_sup_iff {L M : Language α} {x : List α} : x ∈ L ⊔ M ↔ x ∈ L ∨ x ∈ M :=
  Iff.rfl

private theorem mem_biSup_iff {C : Set τ} {f : τ → Language α} {x : List α} :
    x ∈ ⨆ p ∈ C, f p ↔ ∃ p ∈ C, x ∈ f p := by
  simp only [mem_iSup, exists_prop]

theorem start_mem_catStates {x : List α} (hx : A.eval x ∈ A.accept) :
    B.start ∈ catStates A B x :=
  ⟨x, [], List.append_nil x, hx, rfl⟩

/-- The left quotient of a catenation at `x` is determined by `A.eval x` and the catenation
states of `x`. -/
theorem leftQuotient_mul_eq (x : List α) :
    (A.accepts * B.accepts).leftQuotient x =
      A.acceptsFrom (A.eval x) * B.accepts ⊔ ⨆ p ∈ catStates A B x, B.acceptsFrom p := by
  ext y
  simp only [mem_leftQuotient, mem_mul, mem_sup_iff, mem_biSup_iff]
  constructor
  · rintro ⟨u, hu, w, hw, h⟩
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · refine Or.inr ⟨B.eval c, ⟨u, c, rfl, hu, rfl⟩, ?_⟩
      change B.evalFrom (B.evalFrom B.start c) y ∈ B.accept
      rw [← evalFrom_of_append]
      exact hw
    · refine Or.inl ⟨c, ?_, w, hw, rfl⟩
      change A.evalFrom (A.evalFrom A.start x) c ∈ A.accept
      rw [← evalFrom_of_append]
      exact hu
  · rintro (⟨c, hc, w, hw, rfl⟩ | ⟨p, ⟨u, v, rfl, hu, rfl⟩, hy⟩)
    · refine ⟨x ++ c, ?_, w, hw, by simp⟩
      change A.evalFrom A.start (x ++ c) ∈ A.accept
      rw [evalFrom_of_append]
      exact hc
    · refine ⟨u, hu, v ++ y, ?_, by simp⟩
      change B.evalFrom B.start (v ++ y) ∈ B.accept
      rw [evalFrom_of_append]
      exact hy

/-- One step of Yu's catenation automaton [Yu1997, §5.1.1, proof of Theorem 5.2]: move every
state of `B`, and add the start state of `B` when `A` reaches an accepting state. -/
theorem mem_catStates_append_singleton {x : List α} {c : α} {p : τ} :
    p ∈ catStates A B (x ++ [c]) ↔
      (∃ p' ∈ catStates A B x, B.step p' c = p) ∨
        (p = B.start ∧ A.eval (x ++ [c]) ∈ A.accept) := by
  constructor
  · rintro ⟨u, v, h, hu, rfl⟩
    rcases List.eq_nil_or_concat' v with rfl | ⟨v', c', rfl⟩
    · rw [List.append_nil] at h
      subst h
      exact Or.inr ⟨rfl, hu⟩
    · rw [← List.append_assoc] at h
      obtain ⟨rfl, hc⟩ := List.append_inj' h rfl
      obtain rfl : c' = c := by simpa using hc
      exact Or.inl ⟨B.eval v', ⟨u, v', rfl, hu, rfl⟩, (eval_append_singleton _ _ _).symm⟩
  · rintro (⟨p', ⟨u, v, rfl, hu, rfl⟩, rfl⟩ | ⟨rfl, hx⟩)
    · exact ⟨u, v ++ [c], by simp, hu, eval_append_singleton _ _ _⟩
    · exact start_mem_catStates hx

/-- A word lies in a catenation exactly when some catenation state is accepting. -/
theorem mem_mul_iff_catStates {x : List α} :
    x ∈ A.accepts * B.accepts ↔ ∃ p ∈ catStates A B x, p ∈ B.accept := by
  rw [_root_.Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨B.eval v, ⟨u, v, rfl, hu, rfl⟩, hv⟩
  · rintro ⟨_, ⟨u, v, rfl, hu, rfl⟩, hv⟩
    exact ⟨u, hu, v, hv, rfl⟩

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.DFA

open _root_.Language
open _root_.DFA (mem_acceptsFrom)

variable {α : Type u} {σ : Type v} {τ : Type w} {A : DFA α σ} {B : DFA α τ}

private theorem card_index [Fintype σ] [Fintype τ] (F : Set σ) (s : τ) :
    ENat.card ({q // q ∉ F} × Set τ ⊕ {q // q ∈ F} × Set {p // p ≠ s}) =
      (Fintype.card σ * 2 ^ Fintype.card τ - Nat.card {q // q ∈ F} * 2 ^ (Fintype.card τ - 1) :
        ℕ) := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
  have hk : Fintype.card {q // q ∈ F} ≤ Fintype.card σ := Fintype.card_subtype_le _
  have hpow : 2 ^ Fintype.card τ = 2 * 2 ^ (Fintype.card τ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]
  congr 1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_set, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  rw [hpow]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr, Nat.add_sub_cancel_left]
  exact (Nat.sub_eq_of_eq_add (by ring)).symm

/-- **State complexity of catenation** [Yu1997, §5.1.1, Theorem 5.2]: if `L₁` and `L₂` are
accepted by complete DFAs with `m` and `n` states, and the first has `k` accepting states, then
`L₁ L₂` has state complexity at most `m·2^n − k·2^(n-1)`. -/
theorem stateComplexity_accepts_mul_le_sub [Fintype σ] [Fintype τ] :
    (A.accepts * B.accepts).stateComplexity ≤
      Fintype.card σ * 2 ^ Fintype.card τ -
        Nat.card {q // q ∈ A.accept} * 2 ^ (Fintype.card τ - 1) := by
  classical
  let Φ : σ → Set τ → Language α := fun q C =>
    A.acceptsFrom q * B.accepts ⊔ ⨆ p ∈ C, B.acceptsFrom p
  let g : {q // q ∉ A.accept} × Set τ ⊕ {q // q ∈ A.accept} × Set {p // p ≠ B.start} →
      Language α
    | .inl (q, C) => Φ q C
    | .inr (q, T) => Φ q (insert B.start (Subtype.val '' T))
  refine (stateComplexity_le_of_forall_exists g fun x => ?_).trans ?_
  · by_cases hx : A.eval x ∈ A.accept
    · refine ⟨.inr (⟨_, hx⟩, Subtype.val ⁻¹' catStates A B x), ?_⟩
      rw [leftQuotient_mul_eq]
      simp only [g, Φ]
      congr 2
      ext p
      by_cases hp : p = B.start
      · subst hp
        simp [start_mem_catStates hx]
      · simp [hp]
    · exact ⟨.inl (⟨_, hx⟩, catStates A B x), leftQuotient_mul_eq x⟩
  · rw [card_index]
    norm_cast

/-- The bound of `stateComplexity_accepts_mul_le_sub` in the worst case of one accepting state:
the catenation of languages accepted by complete DFAs with `m` and `n` states has state
complexity at most `m·2^n − 2^(n-1)` [Yu1997, §5.1.1, Theorem 5.2]. -/
theorem stateComplexity_accepts_mul_le [Fintype σ] [Fintype τ] :
    (A.accepts * B.accepts).stateComplexity ≤
      Fintype.card σ * 2 ^ Fintype.card τ - 2 ^ (Fintype.card τ - 1) := by
  classical
  set m := Fintype.card σ
  set n := Fintype.card τ
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨B.start⟩
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  by_cases hf : ∃ f, f ∈ A.accept
  · obtain ⟨f, hf⟩ := hf
    have hk : 1 ≤ Nat.card {q // q ∈ A.accept} := Nat.card_pos_iff.mpr ⟨⟨⟨f, hf⟩⟩, inferInstance⟩
    refine stateComplexity_accepts_mul_le_sub.trans ?_
    have : m * 2 ^ n - Nat.card {q // q ∈ A.accept} * 2 ^ (n - 1) ≤
        m * 2 ^ n - 2 ^ (n - 1) :=
      Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hk) _
    exact_mod_cast this
  · push Not at hf
    have h0 : A.accepts = 0 := by
      ext x
      exact ⟨fun hx => hf _ hx, fun hx => absurd hx (Set.notMem_empty x)⟩
    rw [h0, zero_mul]
    refine stateComplexity_zero.le.trans ?_
    have key : 1 + 2 ^ (n - 1) ≤ m * 2 ^ n := by
      rw [hpow]
      have := Nat.one_le_two_pow (n := n - 1)
      nlinarith
    have := Nat.le_sub_of_add_le key
    exact_mod_cast this

/-- **Catenation with a one-state language** [Yu1997, §5.1.1, Theorem 5.3]: if the second DFA
has a single state, then `L₁ L₂` has state complexity at most `m`. -/
theorem stateComplexity_accepts_mul_le_of_card_eq_one [Fintype σ] [Fintype τ]
    (hB : Fintype.card τ = 1) : (A.accepts * B.accepts).stateComplexity ≤ Fintype.card σ := by
  classical
  have hτ : ∀ p : τ, p = B.start := fun p => Fintype.card_le_one_iff.mp hB.le p B.start
  by_cases hacc : B.start ∈ B.accept
  · have hfrom : ∀ p : τ, B.acceptsFrom p = ⊤ := fun p => by
      ext y
      simp only [mem_acceptsFrom, hτ (B.evalFrom p y)]
      exact ⟨fun _ => trivial, fun _ => hacc⟩
    let g : σ → Language α := fun q => if q ∈ A.accept then ⊤ else A.acceptsFrom q * B.accepts
    have := stateComplexity_le_of_forall_exists (L := A.accepts * B.accepts) g fun x => by
      rw [leftQuotient_mul_eq]
      by_cases hC : (catStates A B x).Nonempty
      · obtain ⟨p, u, v, rfl, hu, rfl⟩ := hC
        refine ⟨A.eval u, ?_⟩
        simp only [g, show A.eval u ∈ A.accept from hu, ↓reduceIte]
        refine eq_top_iff.mpr fun y _ => mem_sup_iff.mpr (Or.inr ?_)
        exact mem_biSup_iff.mpr ⟨B.eval v, ⟨u, v, rfl, hu, rfl⟩, by rw [hfrom]; trivial⟩
      · refine ⟨A.eval x, ?_⟩
        have hx : A.eval x ∉ A.accept := fun hx => hC ⟨_, start_mem_catStates hx⟩
        simp only [g, hx, ↓reduceIte]
        rw [Set.not_nonempty_iff_eq_empty.mp hC]
        simp
    simpa using this
  · have h0 : B.accepts = 0 := by
      ext x
      exact ⟨fun hx => hacc (hτ _ ▸ hx), fun hx => absurd hx (Set.notMem_empty x)⟩
    rw [h0, mul_zero]
    exact stateComplexity_zero.le.trans (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨A.start⟩)

end Cslib.ForMathlib.DFA

namespace DFA.CatWitness

open Language
open Cslib.ForMathlib.DFA (catStates mem_catStates_append_singleton mem_mul_iff_catStates
  card_index stateComplexity_accepts_mul_le stateComplexity_accepts_mul_le_of_card_eq_one)

variable {α : Type u}

/-- Successor modulo `k`. -/
private def cyc {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

private theorem val_cyc {k : ℕ} (hk : 0 < k) (i : Fin k) : (cyc hk i).val = (i.val + 1) % k :=
  rfl

private theorem val_evalFrom_replicate {k : ℕ} (hk : 0 < k) (M : DFA α (Fin k)) {d : α}
    (hd : ∀ q, M.step q d = cyc hk q) (q : Fin k) (s : ℕ) :
    (M.evalFrom q (List.replicate s d)).val = (q.val + s) % k := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ s ih =>
    rw [List.replicate_succ', evalFrom_append_singleton, hd, val_cyc, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private theorem two_pow_sub_two_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n - 2 ^ (n - 1) = 2 ^ (n - 1) := by
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

/-- Shift by `t` modulo `k`. -/
private def shift {k : ℕ} (hk : 0 < k) (t : ℕ) (p : Fin k) : Fin k :=
  ⟨(p.val + t) % k, Nat.mod_lt _ hk⟩

/-- Shifting by `k - 1 - i` moves exactly `i` to the last position. -/
private theorem exists_shift_eq_pred_iff {k : ℕ} (hk : 0 < k) (S : Set (Fin k)) (i : Fin k) :
    (∃ r ∈ shift hk (k - 1 - i.val) '' S, r.val = k - 1) ↔ i ∈ S := by
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hri⟩
    exact (Fin.ext ((Nat.add_sub_one_sub_mod_eq_sub_one_iff i.isLt r.isLt).mp hri) : r = i) ▸ hr
  · exact fun hi =>
      ⟨_, ⟨i, hi, rfl⟩, (Nat.add_sub_one_sub_mod_eq_sub_one_iff i.isLt i.isLt).mpr rfl⟩

/-- Every set avoiding `0` arises from `∅` by rotations `cyc`, each optionally preceded by
inserting `0`. Both reachability proofs of [Yu1997, §5.1.1, proof of Theorem 5.1] follow this
induction. -/
private theorem cyc_induction {k : ℕ} (hk : 0 < k) {P : Set (Fin k) → Prop} (hnil : P ∅)
    (hcyc : ∀ S, P S → P (cyc hk '' S))
    (hins : ∀ S, ⟨0, hk⟩ ∉ S → P S → P (cyc hk '' insert ⟨0, hk⟩ S)) (S : Set (Fin k))
    (hS : ⟨0, hk⟩ ∉ S) : P S := by
  suffices ∀ t, ∀ S : Set (Fin k), (∀ p ∈ S, p.val < t) → ⟨0, hk⟩ ∉ S → P S from
    this k S (fun p _ => p.isLt) hS
  intro t
  induction t with
  | zero =>
    intro S hS _
    convert hnil
    exact Set.eq_empty_of_forall_notMem fun p hp => absurd (hS p hp) (Nat.not_lt_zero _)
  | succ t ih =>
    intro S ht hS
    -- `S` is the rotation of its set of predecessors `S'`, which is bounded by `t`.
    set S' : Set (Fin k) := {p | cyc hk p ∈ S}
    have hS't : ∀ p ∈ S', p.val < t := by
      intro p hp
      have := p.isLt
      have hp1 : p.val + 1 < k := by
        by_contra hge
        exact hS (by rwa [show (⟨0, hk⟩ : Fin k) = cyc hk p from
          Fin.ext (by rw [val_cyc, show p.val + 1 = k by omega, Nat.mod_self])])
      have := ht _ hp
      rw [val_cyc, Nat.mod_eq_of_lt hp1] at this
      omega
    have hSS : cyc hk '' S' = S := by
      ext q
      refine ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ hp, fun hq => ?_⟩
      have hq0 : q.val ≠ 0 := fun h => hS (by rwa [show (⟨0, hk⟩ : Fin k) = q from Fin.ext h.symm])
      have hc : cyc hk ⟨q.val - 1, by omega⟩ = q :=
        Fin.ext (by rw [val_cyc, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt q.isLt])
      exact ⟨_, show cyc hk _ ∈ S by rwa [hc], hc⟩
    by_cases h0 : ⟨0, hk⟩ ∈ S'
    · have := hins (S' \ {⟨0, hk⟩}) (fun h => h.2 rfl)
        (ih _ (fun p hp => hS't p hp.1) (fun h => h.2 rfl))
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0, hSS] at this
    · exact hSS ▸ hcyc S' (ih S' hS't h0)

/-- A cyclic counter on the letter `d` that accepts in its last state has state complexity `k`. -/
private theorem stateComplexity_counter {k : ℕ} (hk : 0 < k) (M : DFA α (Fin k)) {d : α}
    (hd : ∀ q, M.step q d = cyc hk q) (hstart : M.start.val = 0)
    (hacc : ∀ q, q ∈ M.accept ↔ q.val = k - 1) : M.accepts.stateComplexity = k := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card M) ?_
  have key : ∀ i i' : Fin k, List.replicate (k - 1 - i.val) d ∈
      M.accepts.leftQuotient (List.replicate i'.val d) ↔ i' = i := by
    intro i i'
    rw [mem_leftQuotient, ← List.replicate_add, mem_accepts]
    change M.evalFrom M.start _ ∈ M.accept ↔ _
    rw [hacc, val_evalFrom_replicate hk M hd, hstart, zero_add,
      Nat.add_sub_one_sub_mod_eq_sub_one_iff i.isLt i'.isLt, Fin.ext_iff]
  have := le_stateComplexity_of_injective (L := M.accepts)
    (fun i : Fin k => List.replicate i.val d) fun i i' h => by
      have hi := (key i i).mpr rfl
      simp only [Function.comp_apply] at h
      rw [h] at hi
      exact ((key i i').mp hi).symm
  simpa using this

variable [DecidableEq α]

/-- The state `0` of the second automaton. -/
private def zeroB {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩

/-- Yu's first automaton [Yu1997, §5.1.1, Fig. 15]: `a` counts modulo `m`, `b` resets, and every
other letter is ignored; the last state accepts. -/
private def dfaA (a b : α) {m : ℕ} (hm : 2 ≤ m) : DFA α (Fin m) where
  step i x :=
    if x = a then cyc (Nat.zero_lt_of_lt hm) i else if x = b then ⟨0, Nat.zero_lt_of_lt hm⟩ else i
  start := ⟨0, Nat.zero_lt_of_lt hm⟩
  accept := {i | i.val = m - 1}

/-- Yu's second automaton [Yu1997, §5.1.1, Fig. 16]: `b` counts modulo `n`, `a` is ignored, and
every other letter moves to state `1`; the last state accepts. -/
private def dfaB (a b : α) {n : ℕ} (hn : 2 ≤ n) : DFA α (Fin n) where
  step p x := if x = b then cyc (Nat.zero_lt_of_lt hn) p else if x = a then p else ⟨1, hn⟩
  start := zeroB hn
  accept := {p | p.val = n - 1}

variable {a b c : α} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}

private theorem stepA_a (i : Fin m) : (dfaA a b hm).step i a = cyc (Nat.zero_lt_of_lt hm) i := by
  simp [dfaA]

private theorem stepA_b (hab : a ≠ b) (i : Fin m) :
    (dfaA a b hm).step i b = ⟨0, Nat.zero_lt_of_lt hm⟩ := by
  simp [dfaA, hab.symm]

private theorem stepA_c (hca : c ≠ a) (hcb : c ≠ b) (i : Fin m) : (dfaA a b hm).step i c = i := by
  simp [dfaA, hca, hcb]

private theorem stepB_b (p : Fin n) : (dfaB a b hn).step p b = cyc (Nat.zero_lt_of_lt hn) p := by
  simp [dfaB]

private theorem stepB_a (hab : a ≠ b) (p : Fin n) : (dfaB a b hn).step p a = p := by
  simp [dfaB, hab]

private theorem stepB_c (hca : c ≠ a) (hcb : c ≠ b) (p : Fin n) :
    (dfaB a b hn).step p c = ⟨1, hn⟩ := by
  simp [dfaB, hca, hcb]

private theorem mem_acceptA {i : Fin m} : i ∈ (dfaA a b hm).accept ↔ i.val = m - 1 := Iff.rfl

private theorem mem_acceptB {p : Fin n} : p ∈ (dfaB a b hn).accept ↔ p.val = n - 1 := Iff.rfl

private theorem eq_zeroB_iff {p : Fin n} : p = zeroB hn ↔ p.val = 0 := Fin.ext_iff

private theorem startB : (dfaB a b hn).start = zeroB hn := rfl

variable (a b hm hn) in
/-- After reading `x`, Yu's catenation automaton is in the pair `(j, S)`. -/
private def Realizes (x : List α) (j : ℕ) (S : Set (Fin n)) : Prop :=
  ((dfaA a b hm).eval x).val = j ∧ catStates (dfaA a b hm) (dfaB a b hn) x = S

private theorem Realizes.congr {x : List α} {j : ℕ} {S T : Set (Fin n)}
    (h : Realizes a b hm hn x j S) (hST : S = T) : Realizes a b hm hn x j T :=
  hST ▸ h

private theorem realizes_nil : Realizes a b hm hn [] 0 ∅ := by
  refine ⟨rfl, Set.eq_empty_of_forall_notMem fun p ⟨u, v, h, hu, _⟩ => ?_⟩
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h
  change (0 : ℕ) = m - 1 at hu
  omega

private theorem Realizes.append_a (hab : a ≠ b) {x : List α} {j : ℕ} {S : Set (Fin n)}
    (h : Realizes a b hm hn x j S) :
    Realizes a b hm hn (x ++ [a]) ((j + 1) % m) (S ∪ {p | p.val = 0 ∧ (j + 1) % m = m - 1}) := by
  obtain ⟨hj, hS⟩ := h
  have hj' : ((dfaA a b hm).eval (x ++ [a])).val = (j + 1) % m := by
    rw [eval_append_singleton, stepA_a, val_cyc, hj]
  refine ⟨hj', ?_⟩
  ext p
  rw [mem_catStates_append_singleton, mem_acceptA, hj', hS, startB, eq_zeroB_iff]
  simp [stepB_a hab]

private theorem Realizes.append_b (hab : a ≠ b) {x : List α} {j : ℕ} {S : Set (Fin n)}
    (h : Realizes a b hm hn x j S) :
    Realizes a b hm hn (x ++ [b]) 0 (cyc (Nat.zero_lt_of_lt hn) '' S) := by
  obtain ⟨-, hS⟩ := h
  have hj' : ((dfaA a b hm).eval (x ++ [b])).val = 0 := by
    rw [eval_append_singleton, stepA_b hab]
  refine ⟨hj', ?_⟩
  ext p
  rw [mem_catStates_append_singleton, mem_acceptA, hj', hS]
  have : (0 : ℕ) ≠ m - 1 := by omega
  simp [stepB_b, this]

private theorem Realizes.append_c (hca : c ≠ a) (hcb : c ≠ b) {x : List α} {j : ℕ}
    {S : Set (Fin n)} (h : Realizes a b hm hn x j S) :
    ∃ T, Realizes a b hm hn (x ++ [c]) j T ∧ (zeroB hn ∈ T ↔ j = m - 1) := by
  obtain ⟨hj, hS⟩ := h
  have hj' : ((dfaA a b hm).eval (x ++ [c])).val = j := by
    rw [eval_append_singleton, stepA_c hca hcb, hj]
  refine ⟨_, ⟨hj', rfl⟩, ?_⟩
  rw [mem_catStates_append_singleton, mem_acceptA, hj']
  simp [startB, stepB_c hca hcb, zeroB, Fin.ext_iff]

private theorem Realizes.append_replicate_b (hab : a ≠ b) {x : List α} {j : ℕ}
    {S : Set (Fin n)} (h : Realizes a b hm hn x j S) (t : ℕ) :
    Realizes a b hm hn (x ++ List.replicate (t + 1) b) 0
      (shift (Nat.zero_lt_of_lt hn) (t + 1) '' S) := by
  induction t with
  | zero =>
    refine (h.append_b hab).congr ?_
    rfl
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    refine (ih.append_b hab).congr ?_
    rw [Set.image_image]
    refine Set.image_congr fun p _ => Fin.ext ?_
    simp only [shift, val_cyc, Nat.mod_add_mod, Nat.add_assoc]

private theorem Realizes.append_replicate_a (hab : a ≠ b) {x : List α} {j : ℕ}
    {S : Set (Fin n)} (h : Realizes a b hm hn x j S) {s : ℕ} (hs : j + s ≤ m - 1) :
    Realizes a b hm hn (x ++ List.replicate s a) (j + s)
      (S ∪ {p | p.val = 0 ∧ 0 < s ∧ j + s = m - 1}) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have h' := (ih (by omega)).append_a hab
    rw [Nat.mod_eq_of_lt (by omega : j + s + 1 < m)] at h'
    refine h'.congr ?_
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
    omega

private theorem Realizes.append_replicate_a_of_mem (hab : a ≠ b) {x : List α} {j : ℕ}
    {S : Set (Fin n)} (h : Realizes a b hm hn x j S) (h0 : zeroB hn ∈ S) (s : ℕ) :
    Realizes a b hm hn (x ++ List.replicate s a) ((j + s) % m) S := by
  induction s with
  | zero =>
    have hj : j < m := h.1 ▸ ((dfaA a b hm).eval x).isLt
    simpa [Nat.mod_eq_of_lt hj] using h
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have h' := ih.append_a hab
    rw [Nat.mod_add_mod] at h'
    rw [← Nat.add_assoc]
    refine h'.congr (Set.union_eq_left.mpr fun p hp => ?_)
    rw [Set.mem_ofPred_eq, ← eq_zeroB_iff (hn := hn)] at hp
    exact hp.1 ▸ h0

private theorem Realizes.mem_iff {x : List α} {j : ℕ} {S : Set (Fin n)}
    (h : Realizes a b hm hn x j S) :
    x ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts ↔ ∃ p ∈ S, p.val = n - 1 := by
  rw [mem_mul_iff_catStates, h.2]
  rfl

/-- Reading `b^(n-1-k)` tests whether `k` belongs to the second component. -/
private theorem Realizes.mem_replicate_b_iff (hab : a ≠ b) {x : List α} {j : ℕ}
    {S : Set (Fin n)} (h : Realizes a b hm hn x j S) (k : Fin n) :
    x ++ List.replicate (n - 1 - k.val) b ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts ↔
      k ∈ S := by
  obtain ht | ⟨t, ht⟩ : n - 1 - k.val = 0 ∨ ∃ t, n - 1 - k.val = t + 1 := by
    rcases h' : n - 1 - k.val with _ | t
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl⟩
  · rw [ht, List.replicate_zero, List.append_nil, h.mem_iff]
    have hk : k.val = n - 1 := by have := k.isLt; omega
    exact ⟨fun ⟨p, hp, hpk⟩ => (Fin.ext (hpk.trans hk.symm) : p = k) ▸ hp,
      fun hk' => ⟨k, hk', hk⟩⟩
  · rw [ht, (h.append_replicate_b hab t).mem_iff, ← ht]
    exact exists_shift_eq_pred_iff _ S k

/-- Reading `c a^(m-1-i) b^(n-1)` from a state `j ≤ i` accepts exactly when `j = i`
[Yu1997, §5.1.1, proof of Theorem 5.1]. -/
private theorem Realizes.mem_test_iff (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) {x : List α}
    {j : ℕ} {S : Set (Fin n)} (h : Realizes a b hm hn x j S) {i : ℕ} (hji : j ≤ i)
    (hi : i < m) :
    x ++ ([c] ++ List.replicate (m - 1 - i) a ++ List.replicate (n - 1) b) ∈
        (dfaA a b hm).accepts * (dfaB a b hn).accepts ↔ j = i := by
  obtain ⟨T, hT, hT0⟩ := h.append_c hca hcb
  have h' := hT.append_replicate_a hab (s := m - 1 - i) (by omega)
  have h'' := h'.mem_replicate_b_iff hab (zeroB hn)
  rw [show n - 1 - (zeroB hn).val = n - 1 from Nat.sub_zero _] at h''
  simp only [List.append_assoc] at h'' ⊢
  rw [h'']
  rw [Set.mem_union, hT0, Set.mem_ofPred_eq]
  simp only [zeroB, true_and]
  omega

/-- Two states of Yu's catenation automaton with different left quotients. -/
private theorem Realizes.eq_of_leftQuotient_eq (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {x y : List α} {j j' : ℕ} {S S' : Set (Fin n)} (hx : Realizes a b hm hn x j S)
    (hy : Realizes a b hm hn y j' S')
    (h : ((dfaA a b hm).accepts * (dfaB a b hn).accepts).leftQuotient x =
      ((dfaA a b hm).accepts * (dfaB a b hn).accepts).leftQuotient y) : j = j' ∧ S = S' := by
  have hmem : ∀ w, x ++ w ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts ↔
      y ++ w ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts := fun w => by
    rw [← mem_leftQuotient, h, mem_leftQuotient]
  have hj : j < m := hx.1 ▸ ((dfaA a b hm).eval x).isLt
  have hj' : j' < m := hy.1 ▸ ((dfaA a b hm).eval y).isLt
  refine ⟨?_, Set.ext fun k => ?_⟩
  · have key : ∀ {x y : List α} {j j' : ℕ} {S S' : Set (Fin n)},
        Realizes a b hm hn x j S → Realizes a b hm hn y j' S' → j < j' → j' < m →
          (∀ w, x ++ w ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts ↔
            y ++ w ∈ (dfaA a b hm).accepts * (dfaB a b hn).accepts) → False := by
      intro x y j j' S S' hx hy hlt hj' hmem
      have h1 := hx.mem_test_iff hab hca hcb hlt.le hj'
      have h2 := hy.mem_test_iff hab hca hcb le_rfl hj'
      rw [hmem] at h1
      exact hlt.ne (h1.mp (h2.mpr rfl))
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact (key hx hy hlt hj' hmem).elim
    · exact heq
    · exact (key hy hx hgt hj fun w => (hmem w).symm).elim
  · rw [← hx.mem_replicate_b_iff hab, ← hy.mem_replicate_b_iff hab, hmem]

private theorem sdiff_zero_union {S : Set (Fin n)} {P : Prop} (hP : zeroB hn ∈ S ↔ P) :
    {p | p ∈ S ∧ p ≠ zeroB hn} ∪ {p : Fin n | p.val = 0 ∧ P} = S := by
  ext p
  change (p ∈ S ∧ p ≠ zeroB hn) ∨ (p.val = 0 ∧ P) ↔ p ∈ S
  rw [← eq_zeroB_iff (hn := hn)]
  by_cases hp : p = zeroB hn
  · subst hp
    simp [hP]
  · simp [hp]

/-- Every second component avoiding `0` is reached together with the first component `0`
[Yu1997, §5.1.1, proof of Theorem 5.1]. -/
private theorem exists_realizes_zero (hab : a ≠ b) (S : Set (Fin n)) (h0 : zeroB hn ∉ S) :
    ∃ x, Realizes a b hm hn x 0 S :=
  cyc_induction (Nat.zero_lt_of_lt hn) (P := fun S => ∃ x, Realizes a b hm hn x 0 S)
    ⟨[], realizes_nil⟩ (fun _ ⟨_, hy⟩ => ⟨_, hy.append_b hab⟩)
    (fun _ _ ⟨_, hy⟩ => ⟨_, ((hy.append_replicate_a hab (s := m - 1) (by omega)).congr (by
      have : 0 < m - 1 := by omega
      ext p
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, this, zero_add, and_true]
      exact or_comm.trans (or_congr_left (Fin.ext_iff (b := ⟨0, _⟩)).symm))).append_b hab⟩) S h0

/-- Every pair `(j, S)` with `0 ∈ S` whenever `j` is accepting is reached
[Yu1997, §5.1.1, proof of Theorem 5.1]. -/
private theorem exists_realizes (hab : a ≠ b) (j : Fin m) (S : Set (Fin n))
    (h : j.val = m - 1 → zeroB hn ∈ S) : ∃ x, Realizes a b hm hn x j.val S := by
  obtain ⟨y, hy⟩ := exists_realizes_zero (hm := hm) hab {p | p ∈ S ∧ p ≠ zeroB hn}
    (fun h => h.2 rfl)
  by_cases hz : zeroB hn ∈ S
  · have h1 := (hy.append_replicate_a hab (s := m - 1) (by omega)).congr
      (sdiff_zero_union (iff_of_true hz ⟨by omega, by omega⟩))
    have h2 := h1.append_replicate_a_of_mem hab hz (j.val + 1)
    rw [show 0 + (m - 1) + (j.val + 1) = j.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt] at h2
    exact ⟨_, h2⟩
  · have hj : j.val < m - 1 := by
      have := j.isLt
      by_contra hge
      exact hz (h (by omega))
    have h1 := (hy.append_replicate_a hab (s := j.val) (by omega)).congr
      (sdiff_zero_union (iff_of_false hz (by omega)))
    rw [zero_add] at h1
    exact ⟨_, h1⟩

private theorem insert_zeroB_inj {T T' : Set {p : Fin n // p ≠ zeroB hn}}
    (h : insert (zeroB hn) (Subtype.val '' T) = insert (zeroB hn) (Subtype.val '' T')) :
    T = T' := by
  have key : ∀ {T T' : Set {p : Fin n // p ≠ zeroB hn}},
      insert (zeroB hn) (Subtype.val '' T) = insert (zeroB hn) (Subtype.val '' T') → T ⊆ T' := by
    intro T T' h t ht
    have : t.val ∈ insert (zeroB hn) (Subtype.val '' T') := h ▸ Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩
    rcases this with h0 | ⟨t', ht', he⟩
    · exact (t.property h0).elim
    · exact Subtype.ext he ▸ ht'
  exact (key h).antisymm (key h.symm)

private theorem natCard_acceptA : Nat.card {q // q ∈ (dfaA a b hm).accept} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (Fin.ext (x.property.trans y.property.symm))⟩,
    ⟨⟨⟨m - 1, by omega⟩, rfl⟩⟩⟩

/-- Yu's witness attains the catenation bound [Yu1997, §5.1.1, Theorem 5.1]. -/
private theorem stateComplexity_mul_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((dfaA a b hm).accepts * (dfaB a b hn).accepts).stateComplexity =
      m * 2 ^ n - 2 ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · simpa using stateComplexity_accepts_mul_le (A := dfaA a b hm) (B := dfaB a b hn)
  let ι := {q // q ∉ (dfaA a b hm).accept} × Set (Fin n) ⊕
    {q // q ∈ (dfaA a b hm).accept} × Set {p // p ≠ (dfaB a b hn).start}
  let pair : ι → Fin m × Set (Fin n)
    | .inl (q, S) => (q.val, S)
    | .inr (q, T) => (q.val, insert (zeroB hn) (Subtype.val '' T))
  have hpair : ∀ i, ∃ x, Realizes a b hm hn x (pair i).1.val (pair i).2 := by
    rintro (⟨q, S⟩ | ⟨q, T⟩)
    · exact exists_realizes hab q.val S fun h => absurd (mem_acceptA.mpr h) q.property
    · exact exists_realizes hab q.val _ fun _ => Set.mem_insert _ _
  choose w hw using hpair
  have hinj : Function.Injective pair := by
    rintro (⟨q, S⟩ | ⟨q, T⟩) (⟨q', S'⟩ | ⟨q', T'⟩) h <;>
      simp only [pair, Prod.mk.injEq] at h
    · obtain ⟨h1, rfl⟩ := h
      rw [Subtype.ext h1]
    · exact (q.property (h.1 ▸ q'.property)).elim
    · exact (q'.property (h.1 ▸ q.property)).elim
    · rw [Subtype.ext h.1, insert_zeroB_inj h.2]
  have := le_stateComplexity_of_injective
    (L := (dfaA a b hm).accepts * (dfaB a b hn).accepts) w fun i i' h => by
      obtain ⟨h1, h2⟩ := (hw i).eq_of_leftQuotient_eq hab hca hcb (hw i') h
      exact hinj (Prod.ext (Fin.ext h1) h2)
  refine le_of_eq_of_le ?_ this
  rw [card_index, natCard_acceptA, one_mul]
  simp only [Fintype.card_fin]
  norm_cast

/-- The automaton of Yu's proof of Theorem 5.3 [Yu1997, §5.1.1]: `a` counts modulo `m`, every
other letter is ignored, and the last state accepts. -/
private def counter (a : α) {m : ℕ} (hm : 0 < m) : DFA α (Fin m) where
  step i x := if x = a then cyc hm i else i
  start := ⟨0, hm⟩
  accept := {i | i.val = m - 1}

/-- A one-state automaton accepting every word. -/
private def univDFA : DFA α Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

omit [DecidableEq α] in
private theorem accepts_univDFA : (univDFA : DFA α Unit).accepts = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => Set.mem_univ _⟩

private theorem replicate_mem_counter_mul_top_iff {hm : 0 < m} {t : ℕ} :
    List.replicate t a ∈ (counter a hm).accepts * ⊤ ↔ m - 1 ≤ t := by
  have hcount : ∀ s, List.replicate s a ∈ (counter a hm).accepts ↔ s % m = m - 1 := fun s => by
    rw [mem_accepts]
    change ((counter a hm).evalFrom ⟨0, hm⟩ _).val = m - 1 ↔ _
    rw [val_evalFrom_replicate hm _ (fun q => by simp [counter]), zero_add]
  rw [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, -, h⟩
    obtain ⟨hlen, hu', -⟩ := List.append_eq_replicate_iff.mp h
    rw [hu', hcount] at hu
    have := Nat.mod_le u.length m
    omega
  · intro ht
    refine ⟨List.replicate (m - 1) a, (hcount _).mpr (Nat.mod_eq_of_lt (by omega)),
      List.replicate (t - (m - 1)) a, trivial, ?_⟩
    rw [← List.replicate_add, Nat.add_sub_cancel' ht]

/-- Yu's witness for Theorem 5.3 [Yu1997, §5.1.1]. -/
private theorem stateComplexity_counter_mul_top {hm : 0 < m} :
    ((counter a hm).accepts * ⊤).stateComplexity = m := by
  refine le_antisymm ?_ ?_
  · rw [← accepts_univDFA]
    simpa using stateComplexity_accepts_mul_le_of_card_eq_one (A := counter a hm)
      (B := (univDFA : DFA α Unit)) rfl
  · have key : ∀ i i' : Fin m, i.val < i'.val →
        List.replicate (m - 1 - i'.val) a ∈ ((counter a hm).accepts * ⊤).leftQuotient
          (List.replicate i'.val a) ∧
        List.replicate (m - 1 - i'.val) a ∉ ((counter a hm).accepts * ⊤).leftQuotient
          (List.replicate i.val a) := by
      intro i i' hii'
      have := i'.isLt
      simp only [mem_leftQuotient, ← List.replicate_add, replicate_mem_counter_mul_top_iff]
      omega
    have := le_stateComplexity_of_injective (L := (counter a hm).accepts * ⊤)
      (fun i : Fin m => List.replicate i.val a) fun i i' h => by
        simp only [Function.comp_apply] at h
        rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
        · obtain ⟨h1, h2⟩ := key i i' hlt
          exact (h2 (h ▸ h1)).elim
        · exact Fin.ext heq
        · obtain ⟨h1, h2⟩ := key i' i hgt
          exact (h2 (h.symm ▸ h1)).elim
    simpa using this

/-! ### The case `m = 1` of Theorem 5.1 -/

private theorem pred_pos {k : ℕ} (hk : 2 ≤ k) : 0 < k - 1 := by omega

private theorem mod_pred_add_one_lt {k : ℕ} (hk : 2 ≤ k) (p : ℕ) : p % (k - 1) + 1 < k := by
  have := Nat.mod_lt p (pred_pos hk)
  omega

/-- Yu's automaton for `m = 1` [Yu1997, §5.1.1, Fig. 14]: on `a` the start state loops and the
states `1, …, n-1` form a cycle; on any other letter the start state moves to `1` and the other
states loop. The last state accepts. -/
private def dfaC (a : α) {n : ℕ} (hn : 2 ≤ n) : DFA α (Fin n) where
  step p x :=
    if p.val = 0 then (if x = a then p else ⟨1, hn⟩)
    else if x = a then ⟨p.val % (n - 1) + 1, mod_pred_add_one_lt hn p.val⟩
    else p
  start := ⟨0, Nat.zero_lt_of_lt hn⟩
  accept := {p | p.val = n - 1}

private theorem stepC_a_zero {p : Fin n} (hp : p.val = 0) : (dfaC a hn).step p a = p := by
  simp [dfaC, hp]

private theorem val_stepC_a {p : Fin n} (hp : p.val ≠ 0) :
    ((dfaC a hn).step p a).val = p.val % (n - 1) + 1 := by
  simp [dfaC, hp]

private theorem val_stepC_b (hba : b ≠ a) {p : Fin n} (hp : p.val = 0) :
    ((dfaC a hn).step p b).val = 1 := by
  simp [dfaC, hp, hba]

private theorem stepC_b (hba : b ≠ a) {p : Fin n} (hp : p.val ≠ 0) :
    (dfaC a hn).step p b = p := by
  simp [dfaC, hp, hba]

private theorem evalFrom_replicate_a_zero {p : Fin n} (hp : p.val = 0) (j : ℕ) :
    (dfaC a hn).evalFrom p (List.replicate j a) = p := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ', evalFrom_append_singleton, ih, stepC_a_zero hp]

private theorem val_evalFrom_replicate_a {p : Fin n} (hp : p.val ≠ 0) (j : ℕ) :
    ((dfaC a hn).evalFrom p (List.replicate j a)).val = (p.val - 1 + j) % (n - 1) + 1 := by
  induction j with
  | zero =>
    have := p.isLt
    simp only [List.replicate_zero, evalFrom_nil, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | succ j ih =>
    rw [List.replicate_succ', evalFrom_append_singleton, val_stepC_a (by omega), ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- Yu's automaton for `m = 1` has `n` distinguishable reachable states. -/
private theorem stateComplexity_dfaC (hba : b ≠ a) :
    (dfaC a hn).accepts.stateComplexity = n := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card (dfaC a hn)) ?_
  have hmem : ∀ p q : Fin n, p.val ≠ 0 →
      (List.replicate (n - 1 - p.val) a ∈ (dfaC a hn).acceptsFrom q ↔ q = p) := by
    intro p q hp
    rw [mem_acceptsFrom]
    change ((dfaC a hn).evalFrom q _).val = n - 1 ↔ _
    by_cases hq : q.val = 0
    · rw [evalFrom_replicate_a_zero hq, hq]
      constructor
      · omega
      · rintro rfl
        exact absurd hq hp
    · rw [val_evalFrom_replicate_a hq, Fin.ext_iff]
      have hp' := p.isLt
      have hq' := q.isLt
      have key := Nat.add_sub_one_sub_mod_eq_sub_one_iff (k := n - 1) (i := p.val - 1)
        (i' := q.val - 1) (by omega) (by omega)
      rw [show n - 1 - 1 - (p.val - 1) = n - 1 - p.val by omega] at key
      omega
  have hreach : ∀ p : Fin n, ∃ x, (dfaC a hn).eval x = p := by
    intro p
    by_cases hp : p.val = 0
    · exact ⟨[], Fin.ext hp.symm⟩
    · refine ⟨b :: List.replicate (p.val - 1) a, Fin.ext ?_⟩
      change ((dfaC a hn).evalFrom ((dfaC a hn).step ⟨0, _⟩ b) _).val = _
      have h1 : ((dfaC a hn).step ⟨0, Nat.zero_lt_of_lt hn⟩ b).val = 1 := val_stepC_b hba rfl
      rw [val_evalFrom_replicate_a (by omega), h1, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
      omega
  choose w hw using hreach
  have := le_stateComplexity_of_injective (L := (dfaC a hn).accepts) w fun p q h => by
    simp only [Function.comp_apply, leftQuotient_accepts_apply, hw] at h
    by_contra hpq
    by_cases hp : p.val = 0
    · have hq : q.val ≠ 0 := fun hq => hpq (Fin.ext (hp.trans hq.symm))
      exact hpq ((hmem q p hq).mp (h ▸ (hmem q q hq).mpr rfl))
    · exact hpq ((hmem p q hp).mp (h ▸ (hmem p p hp).mpr rfl)).symm
  simpa using this

variable (a hn) in
/-- The second components that occur in the catenation `⊤ · L(dfaC)`: the start state, and the
states `r + 1` for `r ∈ S`. -/
private def RealizesC (x : List α) (S : Set (Fin (n - 1))) : Prop :=
  ∀ p : Fin n, p ∈ catStates (univDFA : DFA α Unit) (dfaC a hn) x ↔
    p.val = 0 ∨ ∃ r ∈ S, p.val = r.val + 1

private theorem RealizesC.congr' {x : List α} {S T : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) (hST : S = T) : RealizesC a hn x T :=
  hST ▸ h

private theorem realizesC_nil : RealizesC a hn [] ∅ := by
  intro p
  constructor
  · rintro ⟨u, v, h, -, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact Or.inl rfl
  · rintro (h | ⟨r, hr, -⟩)
    · exact ⟨[], [], rfl, Set.mem_univ _, Fin.ext h.symm⟩
    · exact hr.elim

private theorem RealizesC.append_a {x : List α} {S : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) :
    RealizesC a hn (x ++ [a]) (cyc (pred_pos hn) '' S) := by
  intro p
  rw [mem_catStates_append_singleton]
  constructor
  · rintro (⟨p', hp', rfl⟩ | ⟨rfl, -⟩)
    · rcases (h p').mp hp' with h0 | ⟨r, hr, hpr⟩
      · left
        rw [stepC_a_zero (a := a) (hn := hn) h0]
        exact h0
      · refine Or.inr ⟨_, ⟨r, hr, rfl⟩, ?_⟩
        rw [val_stepC_a (by omega), hpr, val_cyc]
    · exact Or.inl rfl
  · rintro (h0 | ⟨_, ⟨r, hr, rfl⟩, hpr⟩)
    · exact Or.inr ⟨Fin.ext h0, Set.mem_univ _⟩
    · refine Or.inl ⟨⟨r.val + 1, by have := r.isLt; omega⟩, (h _).mpr (Or.inr ⟨r, hr, rfl⟩),
        Fin.ext ?_⟩
      rw [val_stepC_a (by simp), hpr, val_cyc]

private theorem RealizesC.append_b (hba : b ≠ a) {x : List α} {S : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) :
    RealizesC a hn (x ++ [b]) (insert ⟨0, pred_pos hn⟩ S) := by
  intro p
  rw [mem_catStates_append_singleton]
  constructor
  · rintro (⟨p', hp', rfl⟩ | ⟨rfl, -⟩)
    · rcases (h p').mp hp' with h0 | ⟨r, hr, hpr⟩
      · exact Or.inr ⟨_, Set.mem_insert _ _, by rw [val_stepC_b hba h0]⟩
      · rw [stepC_b hba (by omega)]
        exact Or.inr ⟨r, Set.mem_insert_of_mem _ hr, hpr⟩
    · exact Or.inl rfl
  · rintro (h0 | ⟨r, hr, hpr⟩)
    · exact Or.inr ⟨Fin.ext h0, Set.mem_univ _⟩
    · rcases hr with rfl | hr
      · exact Or.inl ⟨⟨0, Nat.zero_lt_of_lt hn⟩, (h _).mpr (Or.inl rfl),
          Fin.ext ((val_stepC_b hba rfl).trans hpr.symm)⟩
      · exact Or.inl ⟨p, (h p).mpr (Or.inr ⟨r, hr, hpr⟩), stepC_b hba (by omega)⟩

private theorem RealizesC.append_replicate_a {x : List α} {S : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) (j : ℕ) :
    RealizesC a hn (x ++ List.replicate j a) (shift (pred_pos hn) j '' S) := by
  induction j with
  | zero =>
    convert h using 1
    · simp
    · refine (Set.image_congr fun r _ => Fin.ext ?_).trans (Set.image_id S)
      exact Nat.mod_eq_of_lt (by simp)
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    convert ih.append_a using 1
    rw [Set.image_image]
    refine Set.image_congr fun r _ => Fin.ext ?_
    simp only [shift, val_cyc, Nat.mod_add_mod, Nat.add_assoc]

private theorem RealizesC.mem_iff {x : List α} {S : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) :
    x ∈ (univDFA : DFA α Unit).accepts * (dfaC a hn).accepts ↔ ∃ r ∈ S, r.val = n - 2 := by
  rw [mem_mul_iff_catStates]
  constructor
  · rintro ⟨p, hp, hpF⟩
    change p.val = n - 1 at hpF
    rcases (h p).mp hp with h0 | ⟨r, hr, hpr⟩
    · omega
    · exact ⟨r, hr, by omega⟩
  · rintro ⟨r, hr, hrn⟩
    exact ⟨⟨n - 1, by omega⟩, (h _).mpr (Or.inr ⟨r, hr, by simp; omega⟩), rfl⟩

/-- Reading `a^(n-2-i)` tests whether `i` belongs to `S` [Yu1997, §5.1.1, proof of
Theorem 5.1]. -/
private theorem RealizesC.mem_replicate_a_iff {x : List α} {S : Set (Fin (n - 1))}
    (h : RealizesC a hn x S) (i : Fin (n - 1)) :
    x ++ List.replicate (n - 2 - i.val) a ∈
        (univDFA : DFA α Unit).accepts * (dfaC a hn).accepts ↔ i ∈ S := by
  rw [show n - 2 - i.val = n - 1 - 1 - i.val by omega, (h.append_replicate_a _).mem_iff,
    show n - 2 = n - 1 - 1 by omega]
  exact exists_shift_eq_pred_iff _ S i

private theorem exists_realizesC (hba : b ≠ a) (S : Set (Fin (n - 1))) :
    ∃ x, RealizesC a hn x S := by
  obtain ⟨y, hy⟩ := cyc_induction (pred_pos hn) (P := fun S => ∃ x, RealizesC a hn x S)
    ⟨[], realizesC_nil⟩ (fun _ ⟨_, hy⟩ => ⟨_, hy.append_a⟩)
    (fun _ _ ⟨_, hy⟩ => ⟨_, (hy.append_b hba).append_a⟩) (S \ {⟨0, pred_pos hn⟩})
    (fun h => h.2 rfl)
  by_cases h0 : (⟨0, pred_pos hn⟩ : Fin (n - 1)) ∈ S
  · exact ⟨_, (hy.append_b hba).congr' (by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0])⟩
  · exact ⟨_, hy.congr' (Set.sdiff_singleton_eq_self h0)⟩

/-- Yu's witness for `m = 1` attains `2^(n-1) = 1·2^n − 2^(n-1)` [Yu1997, §5.1.1, proof of
Theorem 5.1]. -/
private theorem stateComplexity_top_mul_dfaC (hba : b ≠ a) :
    ((univDFA : DFA α Unit).accepts * (dfaC a hn).accepts).stateComplexity = 2 ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · have := stateComplexity_accepts_mul_le (A := (univDFA : DFA α Unit)) (B := dfaC a hn)
    simp only [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, one_mul] at this
    refine this.trans (le_of_eq ?_)
    exact_mod_cast two_pow_sub_two_pow_pred (by omega)
  · have hw : ∀ S : Set (Fin (n - 1)), ∃ x, RealizesC a hn x S := fun S =>
      exists_realizesC hba S
    choose w hw using hw
    have := le_stateComplexity_of_injective
      (L := (univDFA : DFA α Unit).accepts * (dfaC a hn).accepts) w fun S S' h => by
        ext i
        simp only [Function.comp_apply] at h
        rw [← (hw S).mem_replicate_a_iff, ← (hw S').mem_replicate_a_iff, ← mem_leftQuotient, h,
          mem_leftQuotient]
    simpa using this

end DFA.CatWitness

namespace Cslib.ForMathlib.Language

open DFA.CatWitness in
/-- **Tightness of the catenation bound** [Yu1997, §5.1.1, Theorem 5.1]: over an alphabet with
three distinct letters, for all `m ≥ 1` and `n ≥ 2` there are languages of state complexity `m`
and `n` whose catenation has state complexity `m·2^n − 2^(n-1)`. For `m = 1` only `a` and `b`
are used. -/
theorem exists_stateComplexity_mul_eq {α : Type u} {a b c : α} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ L M : Language α, L.stateComplexity = m ∧ M.stateComplexity = n ∧
      (L * M).stateComplexity = m * 2 ^ n - 2 ^ (n - 1) := by
  classical
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    refine ⟨(univDFA : DFA α Unit).accepts, (dfaC a hn).accepts, ?_,
      stateComplexity_dfaC hab.symm, ?_⟩
    · rw [accepts_univDFA, _root_.Language.stateComplexity_top, Nat.cast_one]
    · rw [stateComplexity_top_mul_dfaC hab.symm]
      exact_mod_cast (show (1 * 2 ^ n - 2 ^ (n - 1) : ℕ) = 2 ^ (n - 1) by
        rw [one_mul, two_pow_sub_two_pow_pred (by omega)]).symm
  refine ⟨(dfaA a b hm2).accepts, (dfaB a b hn).accepts, ?_, ?_,
    stateComplexity_mul_dfa hab hca hcb⟩
  · exact stateComplexity_counter (Nat.zero_lt_of_lt hm2) _ stepA_a rfl fun _ => mem_acceptA
  · exact stateComplexity_counter (Nat.zero_lt_of_lt hn) _ stepB_b rfl fun _ => mem_acceptB

open DFA.CatWitness in
/-- **Tightness of the catenation bound with a one-state language** [Yu1997, §5.1.1,
Theorem 5.3]: for every `m ≥ 1` there is a language of state complexity `m` whose catenation with
the one-state language `⊤` still has state complexity `m`. -/
theorem exists_stateComplexity_mul_top_eq {α : Type u} (a : α) {m : ℕ} (hm : 0 < m) :
    ∃ L : Language α, L.stateComplexity = m ∧ (L * ⊤).stateComplexity = m := by
  classical
  refine ⟨(counter a hm).accepts, ?_, stateComplexity_counter_mul_top⟩
  exact stateComplexity_counter hm _ (d := a) (fun q => by simp [counter]) rfl fun _ => Iff.rfl

end Cslib.ForMathlib.Language
