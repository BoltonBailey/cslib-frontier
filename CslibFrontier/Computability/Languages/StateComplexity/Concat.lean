/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import Mathlib.Data.Fintype.Card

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
  simp [mem_catStates, _root_.DFA.mem_accepts, _root_.DFA.eval, eq_comm]

theorem start_mem_catStates {x : List α} (hx : A.eval x ∈ A.accept) :
    B.start ∈ catStates A B x :=
  ⟨x, [], List.append_nil x, hx, rfl⟩

/-- The left quotient of a catenation at `x` is determined by `A.eval x` and the catenation
states of `x`. -/
theorem leftQuotient_mul_eq (x : List α) :
    (A.accepts * B.accepts).leftQuotient x =
      A.acceptsFrom (A.eval x) * B.accepts ⊔ ⨆ p ∈ catStates A B x, B.acceptsFrom p := by
  ext y
  change x ++ y ∈ A.accepts * B.accepts ↔
    y ∈ A.acceptsFrom (A.eval x) * B.accepts ∨ y ∈ ⨆ p ∈ catStates A B x, B.acceptsFrom p
  simp only [mem_mul, mem_iSup, exists_prop, _root_.DFA.mem_accepts, mem_acceptsFrom,
    _root_.DFA.eval, mem_catStates]
  constructor
  · rintro ⟨u, hu, w, hw, h⟩
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · exact Or.inr ⟨_, ⟨u, c, rfl, hu, rfl⟩, evalFrom_of_append .. ▸ hw⟩
    · exact Or.inl ⟨c, evalFrom_of_append .. ▸ hu, w, hw, rfl⟩
  · rintro (⟨c, hc, w, hw, rfl⟩ | ⟨_, ⟨u, v, rfl, hu, rfl⟩, hy⟩)
    · exact ⟨x ++ c, (evalFrom_of_append ..).symm ▸ hc, w, hw, List.append_assoc ..⟩
    · exact ⟨u, hu, v ++ y, (evalFrom_of_append ..).symm ▸ hy, (List.append_assoc ..).symm⟩

/-- One step of Yu's catenation automaton [Yu1997, §5.1.1, proof of Theorem 5.2]: move every
state of `B`, and add the start state of `B` when `A` reaches an accepting state. -/
theorem mem_catStates_append_singleton {x : List α} {c : α} {p : τ} :
    p ∈ catStates A B (x ++ [c]) ↔
      (∃ p' ∈ catStates A B x, B.step p' c = p) ∨
        (p = B.start ∧ A.eval (x ++ [c]) ∈ A.accept) := by
  constructor
  · rintro ⟨u, v, h, hu, rfl⟩
    rcases List.eq_nil_or_concat' v with rfl | ⟨v', c', rfl⟩
    · exact Or.inr ⟨rfl, (List.append_nil u ▸ h) ▸ hu⟩
    · rw [← List.append_assoc] at h
      obtain ⟨rfl, hc⟩ := List.append_inj' h rfl
      exact Or.inl ⟨_, ⟨u, v', rfl, hu, rfl⟩,
        (List.cons.inj hc).1 ▸ (eval_append_singleton ..).symm⟩
  · rintro (⟨_, ⟨u, v, rfl, hu, rfl⟩, rfl⟩ | ⟨rfl, hx⟩)
    · exact ⟨u, v ++ [c], (List.append_assoc ..).symm, hu, eval_append_singleton ..⟩
    · exact start_mem_catStates hx

/-- A word lies in a catenation exactly when some catenation state is accepting. -/
theorem mem_mul_iff_catStates {x : List α} :
    x ∈ A.accepts * B.accepts ↔ ∃ p ∈ catStates A B x, p ∈ B.accept :=
  ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨_, ⟨u, v, h, hu, rfl⟩, hv⟩,
   fun ⟨_, ⟨u, v, h, hu, rfl⟩, hv⟩ => ⟨u, hu, v, hv, h⟩⟩

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.DFA

open _root_.Language
open _root_.DFA (mem_acceptsFrom)

variable {α : Type u} {σ : Type v} {τ : Type w} {A : DFA α σ} {B : DFA α τ}

private theorem card_validPairs [Fintype σ] [Fintype τ] (F : Set σ) (s : τ) :
    ENat.card {p : σ × Set τ // p.1 ∈ F → s ∈ p.2} =
      (Fintype.card σ * 2 ^ Fintype.card τ - Nat.card {q // q ∈ F} * 2 ^ (Fintype.card τ - 1) :
        ℕ) := by
  classical
  let e : {p : σ × Set τ // ¬ (p.1 ∈ F → s ∈ p.2)} ≃ {q // q ∈ F} × Set {t : τ // t ≠ s} :=
    { toFun p := (⟨p.val.1, (not_imp.mp p.property).1⟩, Subtype.val ⁻¹' p.val.2)
      invFun q :=
        ⟨(q.1.val, Subtype.val '' q.2), not_imp.mpr ⟨q.1.property, fun ⟨t, _, ht⟩ => t.property ht⟩⟩
      left_inv p := Subtype.ext (Prod.ext rfl (Set.ext fun t => by
        by_cases ht : t = s <;> simp [ht, (not_imp.mp p.property).2]))
      right_inv q := Prod.ext rfl (Set.ext fun t => by simp) }
  rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card,
    ← Nat.sub_sub_self (Fintype.card_subtype_le (fun p : σ × Set τ => p.1 ∈ F → s ∈ p.2)),
    ← Fintype.card_subtype_compl, Fintype.card_congr e]
  simp [Fintype.card_subtype_compl]

/-- **State complexity of catenation** [Yu1997, §5.1.1, Theorem 5.2]: if `L₁` and `L₂` are
accepted by complete DFAs with `m` and `n` states, and the first has `k` accepting states, then
`L₁ L₂` has state complexity at most `m·2^n − k·2^(n-1)`. -/
theorem stateComplexity_accepts_mul_le_sub [Fintype σ] [Fintype τ] :
    (A.accepts * B.accepts).stateComplexity ≤
      Fintype.card σ * 2 ^ Fintype.card τ -
        Nat.card {q // q ∈ A.accept} * 2 ^ (Fintype.card τ - 1) := by
  classical
  refine (stateComplexity_le_of_forall_exists
    (fun p : {p : σ × Set τ // p.1 ∈ A.accept → B.start ∈ p.2} =>
      A.acceptsFrom p.val.1 * B.accepts ⊔ ⨆ q ∈ p.val.2, B.acceptsFrom q)
    fun x => ⟨⟨(A.eval x, catStates A B x), start_mem_catStates⟩,
      leftQuotient_mul_eq x⟩).trans (by
    rw [card_validPairs]
    norm_cast)

/-- The bound of `stateComplexity_accepts_mul_le_sub` in the worst case of one accepting state:
the catenation of languages accepted by complete DFAs with `m` and `n` states has state
complexity at most `m·2^n − 2^(n-1)` [Yu1997, §5.1.1, Theorem 5.2]. -/
theorem stateComplexity_accepts_mul_le [Fintype σ] [Fintype τ] :
    (A.accepts * B.accepts).stateComplexity ≤
      Fintype.card σ * 2 ^ Fintype.card τ - 2 ^ (Fintype.card τ - 1) := by
  classical
  by_cases hf : ∃ f, f ∈ A.accept
  · obtain ⟨f, hf⟩ := hf
    have hk : 1 ≤ Nat.card {q // q ∈ A.accept} := Nat.card_pos_iff.mpr ⟨⟨⟨f, hf⟩⟩, inferInstance⟩
    exact stateComplexity_accepts_mul_le_sub.trans
      (by exact_mod_cast Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hk) _)
  · rw [show A.accepts = 0 from Set.ext fun _ => ⟨fun hx => hf ⟨_, hx⟩, False.elim⟩,
      zero_mul, stateComplexity_zero]
    have hm := Nat.le_mul_of_pos_left (2 ^ Fintype.card τ) (Fintype.card_pos_iff.mpr ⟨A.start⟩)
    have hpow : 2 ^ Fintype.card τ = 2 * 2 ^ (Fintype.card τ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨B.start⟩)]
    have : 1 ≤ 2 ^ (Fintype.card τ - 1) := Nat.one_le_two_pow
    exact_mod_cast Nat.le_sub_of_add_le (by omega : 1 + 2 ^ (Fintype.card τ - 1) ≤ _)

/-- **Catenation with a one-state language** [Yu1997, §5.1.1, Theorem 5.3]: if the second DFA
has a single state, then `L₁ L₂` has state complexity at most `m`. -/
theorem stateComplexity_accepts_mul_le_of_card_eq_one [Fintype σ] [Fintype τ]
    (hB : Fintype.card τ = 1) : (A.accepts * B.accepts).stateComplexity ≤ Fintype.card σ := by
  classical
  have hτ : ∀ p : τ, p = B.start := fun p => Fintype.card_le_one_iff.mp hB.le p B.start
  by_cases hacc : B.start ∈ B.accept
  · simpa using stateComplexity_le_of_forall_exists (L := A.accepts * B.accepts)
      (fun q => if q ∈ A.accept then ⊤ else A.acceptsFrom q * B.accepts) fun x => by
        rw [leftQuotient_mul_eq]
        by_cases hC : (catStates A B x).Nonempty
        · obtain ⟨_, u, v, rfl, hu, rfl⟩ := hC
          refine ⟨A.eval u, ?_⟩
          simp only [show A.eval u ∈ A.accept from hu, ↓reduceIte]
          exact eq_top_iff.mpr fun y _ => Or.inr (mem_iSup.mpr ⟨B.eval v,
            mem_iSup.mpr ⟨⟨u, v, rfl, hu, rfl⟩, by simpa [mem_acceptsFrom, hτ _] using hacc⟩⟩)
        · exact ⟨A.eval x, by
            simp [show A.eval x ∉ A.accept from fun hx => hC ⟨_, start_mem_catStates hx⟩,
              Set.not_nonempty_iff_eq_empty.mp hC]⟩
  · rw [show B.accepts = 0 from Set.ext fun _ => ⟨fun hx => hacc (hτ _ ▸ hx), False.elim⟩,
      mul_zero, stateComplexity_zero]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A.start⟩

end Cslib.ForMathlib.DFA

namespace DFA.CatWitness

open Language Fin.NatCast
open Cslib.ForMathlib.DFA (catStates mem_catStates_nil mem_catStates_append_singleton
  mem_mul_iff_catStates card_validPairs stateComplexity_accepts_mul_le)

variable {α : Type u}

private theorem evalFrom_replicate {k : ℕ} (M : DFA α (Fin (k + 1))) {d : α}
    (hd : ∀ q, M.step q d = q + 1) (q : Fin (k + 1)) (s : ℕ) :
    M.evalFrom q (List.replicate s d) = q + (s : Fin (k + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ', evalFrom_append_singleton, hd, ih, Nat.cast_succ, add_assoc]

/-- Every set avoiding `0` arises from `∅` by shifts `· + 1`, each optionally preceded by inserting
`0`. Both reachability proofs of [Yu1997, §5.1.1, proof of Theorem 5.1] follow this induction. -/
private theorem cyc_induction {k : ℕ} {P : Set (Fin (k + 1)) → Prop} (hnil : P ∅)
    (hcyc : ∀ S, P S → P ((· + 1) '' S))
    (hins : ∀ S, (0 : Fin (k + 1)) ∉ S → P S → P ((· + 1) '' insert 0 S))
    (S : Set (Fin (k + 1))) (hS : 0 ∉ S) : P S := by
  suffices ∀ t, ∀ S : Set (Fin (k + 1)), (∀ p ∈ S, p.val < t) → 0 ∉ S → P S from
    this (k + 1) S (fun p _ => p.isLt) hS
  intro t
  induction t with
  | zero =>
    exact fun S hS _ =>
      (Set.eq_empty_of_forall_notMem fun p hp => Nat.not_lt_zero _ (hS p hp)).symm ▸ hnil
  | succ t ih =>
    intro S ht hS
    set S' := (· - 1) '' S
    have hS't : ∀ p ∈ S', p.val < t := by
      rintro _ ⟨q, hq, rfl⟩
      have hq0 : q ≠ 0 := fun h => hS (h ▸ hq)
      rw [Fin.val_sub_one_of_ne_zero hq0]
      exact Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hq0))
        (Nat.lt_succ_iff.mp (ht q hq))
    have hSS : (· + 1) '' S' = S := by simp [S', Set.image_image]
    by_cases h0 : (0 : Fin (k + 1)) ∈ S'
    · have := hins (S' \ {0}) (fun h => h.2 rfl)
        (ih _ (fun p hp => hS't p hp.1) (fun h => h.2 rfl))
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0, hSS] at this
    · exact hSS ▸ hcyc S' (ih S' hS't h0)

/-- A cyclic counter on `d` accepting in its last state has state complexity `k + 1`. -/
private theorem stateComplexity_counter {k : ℕ} (M : DFA α (Fin (k + 1))) {d : α}
    (hd : ∀ q, M.step q d = q + 1) (hstart : M.start = 0) (hacc : M.accept = {Fin.last k}) :
    M.accepts.stateComplexity = (k + 1 : ℕ) := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card M) ?_
  simpa using le_stateComplexity_of_injective (L := M.accepts)
    (fun i : Fin (k + 1) => List.replicate i.val d) fun i i' h => by
      have hmem := iff_of_eq (congrArg (List.replicate (Fin.last k - i).val d ∈ ·) h)
      simp only [Function.comp_apply, mem_leftQuotient, ← List.replicate_add, mem_accepts,
        DFA.eval, hstart, hacc, evalFrom_replicate M hd, Set.mem_singleton_iff, Nat.cast_add,
        Fin.cast_val_eq_self, zero_add, add_sub_cancel, true_iff] at hmem
      exact (by simpa [← eq_sub_iff_add_eq] using hmem : i' = i).symm

variable [DecidableEq α]

/-- Yu's first automaton [Yu1997, §5.1.1, Fig. 15]: `a` counts modulo `m' + 2`, `b` resets, and
every other letter is ignored; the last state accepts. -/
private def dfaA (a b : α) (m' : ℕ) : DFA α (Fin (m' + 2)) where
  step i x := if x = a then i + 1 else if x = b then 0 else i
  start := 0
  accept := {Fin.last (m' + 1)}

/-- Yu's second automaton [Yu1997, §5.1.1, Fig. 16]: `b` counts modulo `n' + 2`, `a` is ignored,
and every other letter moves to state `1`; the last state accepts. -/
private def dfaB (a b : α) (n' : ℕ) : DFA α (Fin (n' + 2)) where
  step p x := if x = b then p + 1 else if x = a then p else 1
  start := 0
  accept := {Fin.last (n' + 1)}

section AB

variable {a b c : α} {m' n' : ℕ}

variable (a b m' n') in
/-- After reading `x`, Yu's catenation automaton is in the pair `(j, S)`. -/
private def Realizes (x : List α) (j : Fin (m' + 2)) (S : Set (Fin (n' + 2))) : Prop :=
  (dfaA a b m').eval x = j ∧ catStates (dfaA a b m') (dfaB a b n') x = S

private theorem realizes_nil : Realizes a b m' n' [] 0 ∅ :=
  ⟨rfl, Set.eq_empty_of_forall_notMem fun _ hp => by
    simp [mem_catStates_nil, dfaA, Fin.ext_iff] at hp⟩

private theorem Realizes.append_a (hab : a ≠ b) {x : List α} {j : Fin (m' + 2)}
    {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S) :
    Realizes a b m' n' (x ++ [a]) (j + 1)
      (if j + 1 = Fin.last (m' + 1) then insert 0 S else S) := by
  have hj : (dfaA a b m').eval (x ++ [a]) = j + 1 :=
    (eval_append_singleton ..).trans (h.1 ▸ by simp [dfaA])
  refine ⟨hj, Set.ext fun p => ?_⟩
  rw [mem_catStates_append_singleton, h.2, hj]
  split_ifs with h' <;> simp [dfaA, dfaB, hab, h', or_comm]

private theorem Realizes.append_b (hab : a ≠ b) {x : List α} {j : Fin (m' + 2)}
    {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S) :
    Realizes a b m' n' (x ++ [b]) 0 ((· + 1) '' S) := by
  have hj : (dfaA a b m').eval (x ++ [b]) = 0 :=
    (eval_append_singleton ..).trans (by simp [dfaA, hab.symm])
  refine ⟨hj, Set.ext fun p => ?_⟩
  rw [mem_catStates_append_singleton, h.2, hj]
  simp [dfaA, dfaB, Fin.ne_of_val_ne (by simp : (0 : Fin (m' + 2)).val ≠ (Fin.last (m' + 1)).val)]

private theorem Realizes.append_c (hca : c ≠ a) (hcb : c ≠ b) {x : List α} {j : Fin (m' + 2)}
    {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S) :
    ∃ T, Realizes a b m' n' (x ++ [c]) j T ∧ (0 ∈ T ↔ j = Fin.last (m' + 1)) := by
  have hj : (dfaA a b m').eval (x ++ [c]) = j :=
    (eval_append_singleton ..).trans (h.1 ▸ by simp [dfaA, hca, hcb])
  refine ⟨_, ⟨hj, rfl⟩, ?_⟩
  rw [mem_catStates_append_singleton, hj]
  simp [dfaA, dfaB, hca, hcb,
    Fin.ne_of_val_ne (by simp : (1 : Fin (n' + 2)).val ≠ (0 : Fin (n' + 2)).val)]

private theorem Realizes.append_replicate_a (hab : a ≠ b) {x : List α} {j : Fin (m' + 2)}
    {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S) (hj : j ≠ Fin.last (m' + 1))
    (s : ℕ) :
    Realizes a b m' n' (x ++ List.replicate s a) (j + (s : Fin (m' + 2)))
      (if m' + 1 ≤ j.val + s then insert 0 S else S) := by
  induction s with
  | zero =>
    simpa [Nat.not_le.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hj))] using h
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have h' := ih.append_a hab
    rw [add_assoc, ← Nat.cast_succ] at h'
    refine ⟨h'.1, h'.2.trans ?_⟩
    by_cases hle : m' + 1 ≤ j.val + s
    · simp only [hle, show m' + 1 ≤ j.val + (s + 1) by omega, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hle, ↓reduceIte, Fin.ext_iff, Fin.val_add, Fin.val_natCast, Fin.val_last,
        Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : j.val + (s + 1) < m' + 2),
        show j.val + (s + 1) = m' + 1 ↔ m' + 1 ≤ j.val + (s + 1) by omega]

/-- Reading `b^(n-1-k)` tests whether `k` belongs to the second component. -/
private theorem Realizes.mem_replicate_b_iff (hab : a ≠ b) {x : List α} {j : Fin (m' + 2)}
    {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S) (k : Fin (n' + 2)) :
    x ++ List.replicate (Fin.last (n' + 1) - k).val b ∈
        (dfaA a b m').accepts * (dfaB a b n').accepts ↔ k ∈ S := by
  have hcat : ∀ t, catStates (dfaA a b m') (dfaB a b n') (x ++ List.replicate t b) =
      (· + (t : Fin (n' + 2))) '' S := fun t => by
    induction t with
    | zero => simpa using h.2
    | succ t ih =>
      rw [List.replicate_succ', ← List.append_assoc,
        (Realizes.append_b hab (⟨rfl, ih⟩ : Realizes a b m' n' _ _ _)).2, Set.image_image]
      simp [Nat.cast_succ, add_assoc]
  rw [mem_mul_iff_catStates, hcat]
  simp [dfaB, ← eq_sub_iff_add_eq]

/-- Reading `c a^(m-1-i) b^(n-1)` from a state `j ≤ i` accepts exactly when `j = i`
[Yu1997, §5.1.1, proof of Theorem 5.1]. -/
private theorem Realizes.mem_test_iff (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) {x : List α}
    {j : Fin (m' + 2)} {S : Set (Fin (n' + 2))} (h : Realizes a b m' n' x j S)
    {i : Fin (m' + 2)} (hji : j ≤ i) :
    x ++ ([c] ++ List.replicate (m' + 1 - i.val) a ++
        List.replicate (Fin.last (n' + 1) - 0).val b) ∈
        (dfaA a b m').accepts * (dfaB a b n').accepts ↔ j = i := by
  obtain ⟨T, hT, hT0⟩ := h.append_c hca hcb
  simp only [← List.append_assoc]
  by_cases hjm : j = Fin.last (m' + 1)
  · have hi : i = Fin.last (m' + 1) := le_antisymm (Fin.le_last i) (hjm ▸ hji)
    rw [hi, Fin.val_last, Nat.sub_self, List.replicate_zero, List.append_nil,
      hT.mem_replicate_b_iff hab, hT0]
  · rw [(hT.append_replicate_a hab hjm (m' + 1 - i.val)).mem_replicate_b_iff hab]
    split_ifs with hle
    · simp only [Set.mem_insert_iff, true_or, true_iff]
      have := i.isLt
      exact Fin.ext (by omega)
    · rw [hT0]
      exact iff_of_false hjm fun heq =>
        hle (heq ▸ (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).ge)

/-- Two states of Yu's catenation automaton with different left quotients. -/
private theorem Realizes.eq_of_leftQuotient_eq (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {x y : List α} {j j' : Fin (m' + 2)} {S S' : Set (Fin (n' + 2))}
    (hx : Realizes a b m' n' x j S) (hy : Realizes a b m' n' y j' S')
    (h : ((dfaA a b m').accepts * (dfaB a b n').accepts).leftQuotient x =
      ((dfaA a b m').accepts * (dfaB a b n').accepts).leftQuotient y) : j = j' ∧ S = S' := by
  have hmem : ∀ w, x ++ w ∈ (dfaA a b m').accepts * (dfaB a b n').accepts ↔
      y ++ w ∈ (dfaA a b m').accepts * (dfaB a b n').accepts :=
    fun w => iff_of_eq (congrArg (w ∈ ·) h)
  refine ⟨?_, Set.ext fun k => by
    rw [← hx.mem_replicate_b_iff hab, ← hy.mem_replicate_b_iff hab, hmem]⟩
  by_contra hne
  wlog hlt : j < j' generalizing x y j j' S S'
  · exact this hy hx h.symm (fun w => (hmem w).symm) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact hlt.ne ((hx.mem_test_iff hab hca hcb hlt.le).mp
    ((hmem _).mpr ((hy.mem_test_iff hab hca hcb le_rfl).mpr rfl)))

/-- Every pair `(j, S)` with `0 ∈ S` whenever `j` is accepting is reached
[Yu1997, §5.1.1, proof of Theorem 5.1]. -/
private theorem exists_realizes (hab : a ≠ b) (j : Fin (m' + 2)) (S : Set (Fin (n' + 2)))
    (h : j = Fin.last (m' + 1) → 0 ∈ S) : ∃ x, Realizes a b m' n' x j S := by
  have h0ne : (0 : Fin (m' + 2)) ≠ Fin.last (m' + 1) := Fin.ne_of_val_ne (by simp)
  obtain ⟨y, hy⟩ := cyc_induction (P := fun S => ∃ x, Realizes a b m' n' x 0 S)
    ⟨[], realizes_nil⟩ (fun _ ⟨_, hy⟩ => ⟨_, hy.append_b hab⟩)
    (fun _ _ ⟨_, hy⟩ => ⟨_, by simpa using (hy.append_replicate_a hab h0ne (m' + 1)).append_b hab⟩)
    (S \ {0}) (fun h => h.2 rfl)
  by_cases hz : (0 : Fin (n' + 2)) ∈ S
  · exact ⟨_, by simpa [show m' + 1 ≤ m' + 2 + j.val by omega, Set.insert_eq_of_mem hz]
      using hy.append_replicate_a hab h0ne (m' + 2 + j.val)⟩
  · have hj : j.val < m' + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
      (Fin.val_ne_of_ne fun heq => hz (h heq))
    exact ⟨_, by simpa [Nat.not_le.mpr hj, Set.sdiff_singleton_eq_self hz]
      using hy.append_replicate_a hab h0ne j.val⟩

/-- Yu's witness attains the catenation bound [Yu1997, §5.1.1, Theorem 5.1]. -/
private theorem stateComplexity_mul_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((dfaA a b m').accepts * (dfaB a b n').accepts).stateComplexity =
      ((m' + 2) * 2 ^ (n' + 2) - 2 ^ (n' + 1) : ℕ) := by
  refine le_antisymm
    (by simpa using stateComplexity_accepts_mul_le (A := dfaA a b m') (B := dfaB a b n')) ?_
  choose w hw using fun p : {p : Fin (m' + 2) × Set (Fin (n' + 2)) //
      p.1 ∈ (dfaA a b m').accept → (dfaB a b n').start ∈ p.2} =>
    exists_realizes (a := a) (b := b) (m' := m') (n' := n') hab p.val.1 p.val.2 p.property
  have hle := le_stateComplexity_of_injective
    (L := (dfaA a b m').accepts * (dfaB a b n').accepts) w fun p q h =>
      let ⟨h1, h2⟩ := (hw p).eq_of_leftQuotient_eq hab hca hcb (hw q) h
      Subtype.ext (Prod.ext h1 h2)
  rw [card_validPairs, show Nat.card {q // q ∈ (dfaA a b m').accept} = 1 by
    simp [dfaA, Nat.card_eq_fintype_card], one_mul, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

end AB

/-- A one-state automaton accepting every word. -/
private def univDFA : DFA α Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

omit [DecidableEq α] in
private theorem accepts_univDFA : (univDFA : DFA α Unit).accepts = ⊤ :=
  Set.ext fun _ => ⟨fun _ => trivial, fun _ => Set.mem_univ _⟩

/-! ### The case `m = 1` of Theorem 5.1 -/

/-- Yu's automaton for `m = 1` [Yu1997, §5.1.1, Fig. 14]: `none` is the start state, looping on
`a` and moving to `some 0` on any other letter; `some r` cycles modulo `n' + 1` on `a` and loops on
any other letter; `some (Fin.last n')` accepts. -/
private def dfaC (a : α) (n' : ℕ) : DFA α (Option (Fin (n' + 1))) where
  step
    | none, x => if x = a then none else some 0
    | some r, x => if x = a then some (r + 1) else some r
  start := none
  accept := {some (Fin.last n')}

section C

variable {a b : α} {n' : ℕ}

private theorem evalFrom_dfaC_replicate_a (q : Option (Fin (n' + 1))) (j : ℕ) :
    (dfaC a n').evalFrom q (List.replicate j a) = q.map (· + (j : Fin (n' + 1))) := by
  induction j with
  | zero => cases q <;> simp
  | succ j ih =>
    rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih]
    cases q <;> simp [dfaC, Nat.cast_succ, add_assoc]

/-- Yu's automaton for `m = 1` has `n' + 2` distinguishable reachable states. -/
private theorem stateComplexity_dfaC (hba : b ≠ a) :
    (dfaC a n').accepts.stateComplexity = (n' + 2 : ℕ) := by
  refine le_antisymm (by simpa [add_assoc] using stateComplexity_accepts_le_card (dfaC a n')) ?_
  have hmem : ∀ (r : Fin (n' + 1)) (q : Option (Fin (n' + 1))),
      List.replicate (Fin.last n' - r).val a ∈ (dfaC a n').acceptsFrom q ↔
        q = some r := fun r q => by
    rw [mem_acceptsFrom, evalFrom_dfaC_replicate_a]
    cases q <;> simp [dfaC, ← eq_sub_iff_add_eq]
  have hw : ∀ q : Option (Fin (n' + 1)),
      (dfaC a n').eval (q.elim [] fun r => b :: List.replicate r.val a) = q := fun
    | none => rfl
    | some r => by
      change (dfaC a n').evalFrom ((dfaC a n').step none b) (List.replicate r.val a) = some r
      rw [show (dfaC a n').step none b = some 0 by simp [dfaC, hba], evalFrom_dfaC_replicate_a]
      simp
  simpa [add_assoc] using le_stateComplexity_of_injective (L := (dfaC a n').accepts)
    (fun q : Option (Fin (n' + 1)) => q.elim [] fun r => b :: List.replicate r.val a)
    fun p q h => by
      simp only [Function.comp_apply, leftQuotient_accepts_apply, hw] at h
      rcases p with _ | r
      · rcases q with _ | r'
        · rfl
        · exact (hmem r' none).mp (h.symm ▸ (hmem r' (some r')).mpr rfl)
      · exact ((hmem r q).mp (h ▸ (hmem r (some r)).mpr rfl)).symm

private theorem catStates_dfaC_append_a {x : List α} {T : Set (Fin (n' + 1))}
    (h : catStates (univDFA : DFA α Unit) (dfaC a n') x = insert none (some '' T)) :
    catStates (univDFA : DFA α Unit) (dfaC a n') (x ++ [a]) =
      insert none (some '' ((· + 1) '' T)) := by
  ext q
  rw [mem_catStates_append_singleton, h]
  simp [univDFA, dfaC, or_comm, eq_comm]

private theorem exists_catStates_dfaC (hba : b ≠ a) (S : Set (Fin (n' + 1))) :
    ∃ x, catStates (univDFA : DFA α Unit) (dfaC a n') x = insert none (some '' S) := by
  have hb : ∀ {x T}, catStates (univDFA : DFA α Unit) (dfaC a n') x = insert none (some '' T) →
      catStates (univDFA : DFA α Unit) (dfaC a n') (x ++ [b]) =
        insert none (some '' insert 0 T) := fun h => by
    ext q
    rw [mem_catStates_append_singleton, h]
    simp [univDFA, dfaC, hba.symm, or_comm, eq_comm]
  obtain ⟨y, hy⟩ := cyc_induction
    (P := fun T => ∃ x, catStates (univDFA : DFA α Unit) (dfaC a n') x = insert none (some '' T))
    ⟨[], Set.ext fun _ => by simp [mem_catStates_nil, univDFA, dfaC]⟩
    (fun _ ⟨_, hx⟩ => ⟨_, catStates_dfaC_append_a hx⟩)
    (fun _ _ ⟨_, hx⟩ => ⟨_, catStates_dfaC_append_a (hb hx)⟩)
    (S \ {0}) (fun h => h.2 rfl)
  by_cases h0 : (0 : Fin (n' + 1)) ∈ S
  · exact ⟨_, by simpa [Set.insert_eq_of_mem h0] using hb hy⟩
  · exact ⟨_, by simpa [Set.sdiff_singleton_eq_self h0] using hy⟩

/-- Yu's witness for `m = 1` attains `2^(n' + 1) = 1·2^(n' + 2) − 2^(n' + 1)` [Yu1997, §5.1.1,
proof of Theorem 5.1]. -/
private theorem stateComplexity_top_mul_dfaC (hba : b ≠ a) :
    ((univDFA : DFA α Unit).accepts * (dfaC a n').accepts).stateComplexity = 2 ^ (n' + 1) := by
  refine le_antisymm ?_ ?_
  · have hle := stateComplexity_accepts_mul_le (A := (univDFA : DFA α Unit)) (B := dfaC a n')
    simp only [Fintype.card_unit, Fintype.card_option, Fintype.card_fin, Nat.cast_one, one_mul,
      Nat.add_sub_cancel] at hle
    exact hle.trans (le_of_eq (by
      exact_mod_cast (by rw [pow_succ', two_mul, Nat.add_sub_cancel] :
        2 ^ (n' + 1 + 1) - 2 ^ (n' + 1) = 2 ^ (n' + 1))))
  · have hcat : ∀ x T j, catStates (univDFA : DFA α Unit) (dfaC a n') x = insert none (some '' T) →
        catStates (univDFA : DFA α Unit) (dfaC a n') (x ++ List.replicate j a) =
          insert none (some '' ((· + (j : Fin (n' + 1))) '' T)) := fun x T j h => by
      induction j with
      | zero => simpa using h
      | succ j ih =>
        rw [List.replicate_succ', ← List.append_assoc, catStates_dfaC_append_a ih,
          Set.image_image (g := (· + 1))]
        simp [Nat.cast_succ, add_assoc]
    choose w hw using exists_catStates_dfaC (a := a) (n' := n') hba
    simpa [ENat.card_eq_coe_fintype_card, Fintype.card_set] using le_stateComplexity_of_injective
      (L := (univDFA : DFA α Unit).accepts * (dfaC a n').accepts) w fun S S' h =>
        Set.ext fun i => by
          have hmem := iff_of_eq (congrArg (List.replicate (Fin.last n' - i).val a ∈ ·) h)
          rw [Function.comp_apply, Function.comp_apply, mem_leftQuotient, mem_leftQuotient,
            mem_mul_iff_catStates, mem_mul_iff_catStates, hcat _ _ _ (hw S),
            hcat _ _ _ (hw S')] at hmem
          simpa [dfaC, ← eq_sub_iff_add_eq] using hmem

end C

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
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain rfl | hm2 := eq_or_lt_of_le hm
  · refine ⟨(univDFA : DFA α Unit).accepts, (dfaC a n').accepts,
      by simp [accepts_univDFA], stateComplexity_dfaC hab.symm, ?_⟩
    rw [stateComplexity_top_mul_dfaC hab.symm]
    exact_mod_cast (by
      rw [one_mul, show n' + 2 - 1 = n' + 1 from rfl, pow_succ' 2 (n' + 1), two_mul,
        Nat.add_sub_cancel] : 2 ^ (n' + 1) = 1 * 2 ^ (n' + 2) - 2 ^ (n' + 2 - 1))
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  exact ⟨(dfaA a b m').accepts, (dfaB a b n').accepts,
    stateComplexity_counter _ (d := a) (by simp [dfaA]) rfl rfl,
    stateComplexity_counter _ (d := b) (by simp [dfaB]) rfl rfl,
    by simpa using stateComplexity_mul_dfa (m' := m') (n' := n') hab hca hcb⟩

/-- **Tightness of the catenation bound with a one-state language** [Yu1997, §5.1.1,
Theorem 5.3]: for every `m ≥ 1` there is a language of state complexity `m` whose catenation with
the one-state language `⊤` still has state complexity `m`. -/
theorem exists_stateComplexity_mul_top_eq {α : Type u} (a : α) {m : ℕ} (hm : 0 < m) :
    ∃ L : Language α, L.stateComplexity = m ∧ (L * ⊤).stateComplexity = m := by
  let L : Language α := {w | m - 1 ≤ w.length}
  have hmul : L * ⊤ = L := Set.ext fun w =>
    ⟨fun ⟨u, hu, v, _, h⟩ => h ▸ show m - 1 ≤ (u ++ v).length from
      List.length_append.symm ▸ le_trans hu (Nat.le_add_right u.length v.length),
     fun hw => ⟨w, hw, [], trivial, List.append_nil w⟩⟩
  have hsc : L.stateComplexity = m := by
    refine le_antisymm ?_ ?_
    · simpa using _root_.Language.stateComplexity_le_of_forall_exists (L := L)
        (fun i : Fin m => ({y : List α | m - 1 ≤ i.val + y.length} : Language α)) fun x =>
          ⟨⟨min x.length (m - 1), by omega⟩, Set.ext fun y => by
            change m - 1 ≤ (x ++ y).length ↔ m - 1 ≤ min x.length (m - 1) + y.length
            rw [List.length_append]
            omega⟩
    · simpa using _root_.Language.le_stateComplexity_of_injective (L := L)
        (fun i : Fin m => List.replicate i.val a) fun i j h => by
          by_contra hne
          wlog hlt : i < j generalizing i j
          · exact this j i h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
          have hmem := iff_of_eq (congrArg (List.replicate (m - 1 - j.val) a ∈ ·) h)
          change m - 1 ≤ (List.replicate i.val a ++ List.replicate (m - 1 - j.val) a).length ↔
            m - 1 ≤ (List.replicate j.val a ++ List.replicate (m - 1 - j.val) a).length at hmem
          simp only [List.length_append, List.length_replicate] at hmem
          have := j.isLt
          omega
  exact ⟨L, hsc, hmul.symm ▸ hsc⟩

end Cslib.ForMathlib.Language
