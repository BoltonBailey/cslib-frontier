/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import CslibFrontier.Computability.Languages.QuotientBy
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-!
# State Complexity of Reversal and Quotients

Yu [Yu1997, §5.1.2, p. 102] notes that the reversal of a language accepted by an `n`-state
complete DFA is accepted by a DFA with `2^n` states, and that this bound is reached for all `n`
(Leiss). The left quotient of `L(M)ᴿ` at `x` is determined by the set
`Cslib.ForMathlib.DFA.revStates M x` of states from which `M` accepts the reversal of `x`
(`Cslib.ForMathlib.DFA.leftQuotient_reverse_accepts`). Counting these sets gives the bound.

For tightness we use a three-letter witness of our own on the states `0, …, n-1`: `a` rotates the
states, `b` swaps `0` and `1`, and `c` sends `n - 1` to `0`; the state `n - 1` accepts. Since
`a` and `b` generate the full symmetric group, every set of states arises as some `revStates`, and
because every state is reachable, different sets give different left quotients.

Yu's list of tight bounds [Yu1997, §5.1, p. 97] also gives `2^n - 1` for the left quotient
`L \ M` and `n` for the right quotient `M / L` of an `n`-state language `M` by an arbitrary
language `L`. The left quotient of `L \ L(M)` at `z` is determined by the nonempty (when
`L ≠ ∅`) set `Cslib.ForMathlib.DFA.quotStates M L z` of states reached on `x ++ z`, `x ∈ L`. The
same witness attains `2^n - 1` with `L = ⊤`, now using images of sets under the letters instead of
preimages.

## Main definitions

* `Cslib.ForMathlib.DFA.revStates`: the states from which `M` accepts the reversal of `x`.
* `Cslib.ForMathlib.Language.leftQuotientBy`, `Cslib.ForMathlib.Language.rightQuotientBy`:
  quotients by a language.
* `Cslib.ForMathlib.DFA.quotStates`: the states reached on `x ++ z` for `x ∈ L`.

## Main results

* `Cslib.ForMathlib.DFA.toNFA_reverse_toDFA_accepts`,
  `Cslib.ForMathlib.DFA.stateComplexity_reverse_eq_encard_range`: Brzozowski's observation
  [Yu1997, §4.3, Theorem 4.9]. Determinizing the reversal of a DFA all of whose states are
  reachable (`M.toNFA.reverse.toDFA` in Mathlib) gives a DFA for `L(M)ᴿ` whose reachable part has
  exactly `stateComplexity L(M)ᴿ` states, i.e. is minimal.
* `Cslib.ForMathlib.DFA.stateComplexity_accepts_reverse_le`,
  `Cslib.ForMathlib.Language.stateComplexity_reverse_le`: the reversal of a language accepted by a
  complete DFA with `n` states, or of state complexity at most `n`, has state complexity at most
  `2^n` [Yu1997, §5.1.2, p. 102].
* `Cslib.ForMathlib.Language.exists_stateComplexity_reverse_eq`: over three distinct letters, for
  every `n ≥ 2` some language of state complexity `n` has a reversal of state complexity `2^n`.
* `Cslib.ForMathlib.NFA.stateComplexity_accepts_le`,
  `Cslib.ForMathlib.Language.exists_nfa_stateComplexity_eq`: the subset construction bound `2^n`
  for `n`-state NFA, attained by the reversal of the reversal witness [Yu1997, §5.1.2, p. 102].
* `Cslib.ForMathlib.DFA.stateComplexity_leftQuotientBy_accepts_le`,
  `Cslib.ForMathlib.Language.stateComplexity_leftQuotientBy_le`,
  `Cslib.ForMathlib.Language.exists_stateComplexity_leftQuotientBy_eq`: the tight bound `2^n - 1`
  for left quotients by arbitrary languages [Yu1997, §5.1, p. 97].
* `Cslib.ForMathlib.Language.stateComplexity_rightQuotientBy_le`: the bound `n` for right
  quotients by arbitrary languages, attained by `M / {ε} = M`
  (`Cslib.ForMathlib.Language.rightQuotientBy_one`) [Yu1997, §5.1, p. 97].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §5.1][Yu1997]
-/

public section

universe u v

namespace Cslib.ForMathlib.DFA

open _root_.Language
open _root_.DFA (evalFrom_of_append eval_append_singleton toNFA_step evalFrom_cons toNFA_correct)

variable {α : Type u} {σ : Type v} (M : DFA α σ)

/-- The states from which `M` accepts the reversal of `x`. -/
def revStates (x : List α) : Set σ :=
  {q | M.evalFrom q x.reverse ∈ M.accept}

@[simp]
theorem mem_revStates {x : List α} {q : σ} :
    q ∈ revStates M x ↔ M.evalFrom q x.reverse ∈ M.accept :=
  Iff.rfl

/-- The left quotient of the reversal of `L(M)` at `x` is determined by `revStates M x`. -/
theorem leftQuotient_reverse_accepts (x : List α) :
    M.accepts.reverse.leftQuotient x = {y | M.eval y.reverse ∈ revStates M x} := by
  ext y
  change M.evalFrom M.start (x ++ y).reverse ∈ M.accept ↔
    M.evalFrom (M.evalFrom M.start y.reverse) x.reverse ∈ M.accept
  rw [List.reverse_append, evalFrom_of_append]

/-- If every state of `M` is reachable, equal left quotients of the reversal have equal
`revStates`. -/
theorem revStates_eq_of_leftQuotient_eq (hM : ∀ q, ∃ u, M.eval u = q) {x x' : List α}
    (h : M.accepts.reverse.leftQuotient x = M.accepts.reverse.leftQuotient x') :
    revStates M x = revStates M x' := Set.ext fun q => by
  obtain ⟨u, rfl⟩ := hM q
  have h1 := iff_of_eq (congrArg (u.reverse ∈ ·) h)
  rw [leftQuotient_reverse_accepts, leftQuotient_reverse_accepts] at h1
  change M.eval u.reverse.reverse ∈ revStates M x ↔ M.eval u.reverse.reverse ∈ revStates M x' at h1
  rwa [List.reverse_reverse] at h1

/-- The subset automaton of the reversed automaton, Yu's `τ(γ(M))`, is in the state
`revStates M x` after reading `x`. -/
theorem eval_toNFA_reverse_toDFA (x : List α) :
    M.toNFA.reverse.toDFA.eval x = revStates M x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    rw [eval_append_singleton, ih]
    ext q
    simp [NFA.toDFA, NFA.mem_stepSet, NFA.reverse_step, toNFA_step, evalFrom_cons]

/-- Yu's `τ(γ(M))` accepts the reversal of `L(M)`. -/
theorem toNFA_reverse_toDFA_accepts : M.toNFA.reverse.toDFA.accepts = M.accepts.reverse := by
  ext x
  simp [NFA.toDFA_correct, NFA.mem_accepts_reverse, toNFA_correct]

/-- **Brzozowski's minimization** [Yu1997, §4.3, Theorem 4.9]: if every state of `M` is
reachable, the reachable part of the subset automaton of the reversed automaton, which accepts
`L(M)ᴿ`, has exactly as many states as a minimal complete DFA for `L(M)ᴿ`. -/
theorem stateComplexity_reverse_eq_encard_range (hM : ∀ q, ∃ u, M.eval u = q) :
    M.accepts.reverse.stateComplexity = (Set.range M.toNFA.reverse.toDFA.eval).encard := by
  have hrange : Set.range M.accepts.reverse.leftQuotient =
      (fun S : Set σ => ({y | M.eval y.reverse ∈ S} : Language α)) '' Set.range (revStates M) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (leftQuotient_reverse_accepts M))
  rw [funext (eval_toNFA_reverse_toDFA M), stateComplexity_eq_encard, hrange]
  exact Set.InjOn.encard_image fun _ ⟨x, hx⟩ _ ⟨x', hx'⟩ h =>
    hx ▸ hx' ▸ revStates_eq_of_leftQuotient_eq M hM
      (by simpa [leftQuotient_reverse_accepts, hx, hx'] using h)

/-- **State complexity of reversal** [Yu1997, §5.1.2, p. 102]: the reversal of a language
accepted by a complete DFA with `n` states has state complexity at most `2^n`. -/
theorem stateComplexity_accepts_reverse_le [Fintype σ] :
    M.accepts.reverse.stateComplexity ≤ 2 ^ Fintype.card σ := by
  classical
  simpa [ENat.card_eq_coe_fintype_card, Fintype.card_set] using
    stateComplexity_le_of_forall_exists (L := M.accepts.reverse)
      (fun S : Set σ => ({y | M.eval y.reverse ∈ S} : Language α))
      fun x => ⟨_, leftQuotient_reverse_accepts M x⟩

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.Language

open _root_.Language (stateComplexity_eq_encard)

variable {α : Type u} {L : Language α}

/-- A language of state complexity at most `n` is accepted by `L.toDFA`, which has at most `n`
states. -/
private theorem exists_fintype_card_range_leftQuotient_le {n : ℕ} (hL : L.stateComplexity ≤ n) :
    ∃ _ : Fintype (Set.range L.leftQuotient), Fintype.card (Set.range L.leftQuotient) ≤ n := by
  rw [stateComplexity_eq_encard] at hL
  let := (Set.finite_of_encard_le_coe hL).fintype
  refine ⟨this, ?_⟩
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hL
  exact_mod_cast hL

/-- **State complexity of reversal** [Yu1997, §5.1.2, p. 102]: a language of state complexity
at most `n` has a reversal of state complexity at most `2^n`. -/
theorem stateComplexity_reverse_le {n : ℕ} (hL : L.stateComplexity ≤ n) :
    L.reverse.stateComplexity ≤ 2 ^ n := by
  obtain ⟨_, hc⟩ := exists_fintype_card_range_leftQuotient_le hL
  exact (L.accepts_toDFA ▸ Cslib.ForMathlib.DFA.stateComplexity_accepts_reverse_le L.toDFA).trans
    (by exact_mod_cast Nat.pow_le_pow_right two_pos hc)

end Cslib.ForMathlib.Language

/-! ### Quotients by a language -/

namespace Cslib.ForMathlib.Language

open _root_.Language (stateComplexity_le_of_forall_exists stateComplexity_eq_encard)

variable {α : Type u}

variable {L M : Language α}

theorem leftQuotient_rightQuotientBy (z : List α) :
    (rightQuotientBy M L).leftQuotient z = rightQuotientBy (M.leftQuotient z) L := by
  ext y
  simp [List.append_assoc]

/-- **State complexity of the right quotient** [Yu1997, §5.1, p. 97]: the right quotient of a
language by an arbitrary language has at most the state complexity of the former. Since
`M / {ε} = M`, the bound is attained. -/
theorem stateComplexity_rightQuotientBy_le :
    (rightQuotientBy M L).stateComplexity ≤ M.stateComplexity := by
  have := stateComplexity_le_of_forall_exists (L := rightQuotientBy M L)
    (fun N : Set.range M.leftQuotient => rightQuotientBy N.val L)
    fun z => ⟨⟨_, z, rfl⟩, leftQuotient_rightQuotientBy z⟩
  rwa [ENat.card_coe_set_eq, ← stateComplexity_eq_encard] at this

end Cslib.ForMathlib.Language

namespace Cslib.ForMathlib.DFA

open _root_.Language
open _root_.DFA (evalFrom_of_append)
open Cslib.ForMathlib.Language (leftQuotientBy mem_leftQuotientBy)

variable {α : Type u} {σ : Type v} (M : DFA α σ)

/-- The states that `M` reaches on `x ++ z` for some `x ∈ L`. -/
def quotStates (L : Language α) (z : List α) : Set σ :=
  {q | ∃ x ∈ L, M.eval (x ++ z) = q}

@[simp]
theorem mem_quotStates {L : Language α} {z : List α} {q : σ} :
    q ∈ quotStates M L z ↔ ∃ x ∈ L, M.eval (x ++ z) = q :=
  Iff.rfl

/-- The left quotient of `L \ L(M)` at `z` is determined by `quotStates M L z`. -/
theorem leftQuotient_leftQuotientBy_accepts (L : Language α) (z : List α) :
    (leftQuotientBy M.accepts L).leftQuotient z = ⨆ q ∈ quotStates M L z, M.acceptsFrom q := by
  ext y
  simp only [mem_leftQuotient, mem_leftQuotientBy, _root_.Language.mem_iSup, exists_prop,
    mem_quotStates, _root_.DFA.mem_accepts, _root_.DFA.mem_acceptsFrom, _root_.DFA.eval,
    ← List.append_assoc, evalFrom_of_append]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩

/-- **State complexity of the left quotient** [Yu1997, §5.1, p. 97]: the left quotient of a
language accepted by a complete DFA with `n` states by an arbitrary language has state complexity
at most `2^n - 1`. -/
theorem stateComplexity_leftQuotientBy_accepts_le [Fintype σ] (L : Language α) :
    (leftQuotientBy M.accepts L).stateComplexity ≤ 2 ^ Fintype.card σ - 1 := by
  classical
  rcases Set.eq_empty_or_nonempty (L : Set (List α)) with hL | ⟨x₀, hx₀⟩
  · rw [show leftQuotientBy M.accepts L = 0 from
        Set.ext fun _ => ⟨fun ⟨w, hx, _⟩ => show w ∈ (∅ : Set (List α)) from hL ▸ hx, False.elim⟩,
      stateComplexity_zero]
    have := Nat.pow_le_pow_right two_pos (Fintype.card_pos_iff.mpr ⟨M.start⟩)
    exact_mod_cast (show 1 ≤ 2 ^ Fintype.card σ - 1 by omega)
  · have := stateComplexity_le_of_forall_exists (L := leftQuotientBy M.accepts L)
      (fun S : {S : Set σ // S ≠ ∅} => ⨆ q ∈ S.val, M.acceptsFrom q)
      fun z => ⟨⟨quotStates M L z, Set.ne_empty_iff_nonempty.mpr ⟨_, x₀, hx₀, rfl⟩⟩,
        leftQuotient_leftQuotientBy_accepts M L z⟩
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype_compl, Fintype.card_set,
      Fintype.card_subtype_eq] at this
    exact_mod_cast this

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.Language

variable {α : Type u} {L M : Language α}

/-- **State complexity of the left quotient** [Yu1997, §5.1, p. 97]: the left quotient of a
language of state complexity at most `n` by an arbitrary language has state complexity at most
`2^n - 1`. -/
theorem stateComplexity_leftQuotientBy_le {n : ℕ} (hM : M.stateComplexity ≤ n) :
    (leftQuotientBy M L).stateComplexity ≤ 2 ^ n - 1 := by
  obtain ⟨_, hc⟩ := exists_fintype_card_range_leftQuotient_le hM
  exact (M.accepts_toDFA ▸ Cslib.ForMathlib.DFA.stateComplexity_leftQuotientBy_accepts_le
    M.toDFA L).trans (by exact_mod_cast Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hc) 1)

end Cslib.ForMathlib.Language

namespace DFA.RevWitness

open Language Equiv Fin.NatCast
open Cslib.ForMathlib.DFA (revStates revStates_eq_of_leftQuotient_eq
  stateComplexity_accepts_reverse_le quotStates leftQuotient_leftQuotientBy_accepts
  stateComplexity_leftQuotientBy_accepts_le)
open Cslib.ForMathlib.Language (leftQuotientBy)

variable {α : Type u} [DecidableEq α]

/-- The witness: `a` rotates the states, `b` swaps `0` and `1`, every other letter sends `n' + 1`
to `0`, and `n' + 1` is the only accepting state. -/
private def dfa (a b : α) (n' : ℕ) : DFA α (Fin (n' + 2)) where
  step q x :=
    if x = a then q + 1
    else if x = b then swap 0 1 q
    else if q = Fin.last (n' + 1) then 0 else q
  start := 0
  accept := {Fin.last (n' + 1)}

variable {a b c : α} {n' : ℕ}

private theorem step_c (hca : c ≠ a) (hcb : c ≠ b) (q : Fin (n' + 2)) :
    (dfa a b n').step q c = if q = Fin.last (n' + 1) then 0 else q := by
  simp [dfa, hca, hcb]

private theorem evalFrom_replicate_a (q : Fin (n' + 2)) (j : ℕ) :
    (dfa a b n').evalFrom q (List.replicate j a) = q + (j : Fin (n' + 2)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', evalFrom_append_singleton, ih,
      show ∀ p, (dfa a b n').step p a = p + 1 from fun _ => by simp only [dfa, ↓reduceIte],
      Nat.cast_succ, add_assoc]

/-- The word `a^(n-1-p)` is accepted exactly from the state `p`. -/
private theorem replicate_mem_acceptsFrom_iff (p q : Fin (n' + 2)) :
    List.replicate (Fin.last (n' + 1) - p).val a ∈ (dfa a b n').acceptsFrom q ↔ q = p := by
  rw [mem_acceptsFrom, evalFrom_replicate_a]
  simp [dfa, ← eq_sub_iff_add_eq]

private theorem eval_replicate_a (q : Fin (n' + 2)) :
    (dfa a b n').eval (List.replicate q.val a) = q := by
  rw [DFA.eval, show (dfa a b n').start = 0 from rfl, evalFrom_replicate_a]
  simp

/-- The witness has `n' + 2` reachable, pairwise distinguishable states. -/
private theorem stateComplexity_dfa : (dfa a b n').accepts.stateComplexity = (n' + 2 : ℕ) := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card (dfa a b n')) ?_
  simpa using le_stateComplexity_of_injective (L := (dfa a b n').accepts)
    (fun p : Fin (n' + 2) => List.replicate p.val a) fun p q h => by
      simpa [leftQuotient_accepts_apply, eval_replicate_a, replicate_mem_acceptsFrom_iff] using
        iff_of_eq (congrArg (List.replicate (Fin.last (n' + 1) - q).val a ∈ ·) h)

/-- Two distinct states can be moved to `n' + 1` and `0` by a permutation. -/
private theorem exists_perm_pair {s₁ s₂ : Fin (n' + 2)} (hne : s₁ ≠ s₂) :
    ∃ ρ : Perm (Fin (n' + 2)), ρ s₁ = Fin.last (n' + 1) ∧ ρ s₂ = 0 := by
  set y := swap s₁ (Fin.last (n' + 1)) s₂
  have hyl : y ≠ Fin.last (n' + 1) := by simp [y, swap_apply_eq_iff, hne.symm]
  exact ⟨swap y 0 * swap s₁ (Fin.last (n' + 1)),
    by simp [swap_apply_of_ne_of_ne hyl.symm (by simp [Fin.ext_iff] : Fin.last (n' + 1) ≠ 0)],
    by simp [y]⟩

/-- Every permutation of the states is realized by a word over `{a, b}`. -/
private theorem exists_evalFrom_eq_perm (hab : a ≠ b) (π : Perm (Fin (n' + 2))) :
    ∃ w : List α, ∀ q, (dfa a b n').evalFrom q w = π q := by
  have hπ : π ∈ Submonoid.closure ({finRotate (n' + 2), swap 0 (finRotate (n' + 2) 0)} :
      Set (Perm (Fin (n' + 2)))) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate_of_le (by omega)) (supportFinset_finRotate_of_le (by omega))]
    trivial
  exact Submonoid.closure_induction
    (fun _ hρ => hρ.elim (fun h => ⟨[a], fun q => by simp [h, dfa]⟩)
      fun h => ⟨[b], fun q => by simp [Set.mem_singleton_iff.mp h, dfa, hab.symm]⟩)
    ⟨[], fun _ => rfl⟩
    (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨w₂ ++ w₁, fun q => by simp [evalFrom_of_append, hw₁, hw₂]⟩)
    hπ

/-- Every set of states is the set of states from which the witness accepts some fixed word. -/
private theorem realized (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (S : Set (Fin (n' + 2))) :
    ∃ w, {q | (dfa a b n').evalFrom q w ∈ (dfa a b n').accept} = S := by
  induction h : S.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · obtain rfl : S = ∅ := (Set.ncard_eq_zero (s := S)).mp h
      refine ⟨[c], Set.ext fun q => ?_⟩
      change (dfa a b n').step q c = Fin.last (n' + 1) ↔ False
      rw [step_c hca hcb, iff_false]
      split_ifs with hq <;> first | exact hq | simp [Fin.ext_iff]
    · obtain ⟨s, rfl⟩ := Set.ncard_eq_one.mp h
      obtain ⟨w, hw⟩ := exists_evalFrom_eq_perm (n' := n') hab (swap s (Fin.last (n' + 1)))
      exact ⟨w, Set.ext fun q => (by rw [hw, swap_apply_eq_iff, swap_apply_right] :
        (dfa a b n').evalFrom q w = Fin.last (n' + 1) ↔ q = s)⟩
    · obtain ⟨s₁, s₂, hs₁, hs₂, hne⟩ := (Set.one_lt_ncard_iff (s := S)).mp (by omega)
      obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_perm_pair (n' := n') hne
      obtain ⟨w₀, hw₀⟩ := ih _ ((by rw [Set.ncard_image_of_injective S ρ.injective, h] :
        (ρ '' S).ncard = k) ▸ Set.ncard_sdiff_singleton_lt_of_mem ⟨s₁, hs₁, hρ₁⟩)
        (ρ '' S \ {Fin.last (n' + 1)}) rfl
      obtain ⟨wρ, hwρ⟩ := exists_evalFrom_eq_perm (n' := n') hab ρ
      refine ⟨wρ ++ c :: w₀, Set.ext fun q => ?_⟩
      have h0 : (dfa a b n').evalFrom ((dfa a b n').step (ρ q) c) w₀ ∈ (dfa a b n').accept ↔
          (dfa a b n').step (ρ q) c ∈ ρ '' S \ {Fin.last (n' + 1)} :=
        iff_of_eq (congrArg ((dfa a b n').step (ρ q) c ∈ ·) hw₀)
      change (dfa a b n').evalFrom q (wρ ++ c :: w₀) ∈ (dfa a b n').accept ↔ q ∈ S
      rw [evalFrom_of_append, hwρ, evalFrom_cons, h0, step_c hca hcb]
      split_ifs with hq
      · exact iff_of_true ⟨⟨s₂, hs₂, hρ₂⟩, by simp [Fin.ext_iff]⟩
          (ρ.injective.mem_set_image.mp (hq ▸ ⟨s₁, hs₁, hρ₁⟩))
      · simp [hq]

/-- The reversal of the witness language has state complexity `2^(n' + 2)`. -/
private theorem stateComplexity_reverse_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (dfa a b n').accepts.reverse.stateComplexity = 2 ^ (n' + 2) := by
  refine le_antisymm (by simpa using stateComplexity_accepts_reverse_le (dfa a b n')) ?_
  choose w hw using (fun S : Set (Fin (n' + 2)) =>
    let ⟨w, hw⟩ := realized (n' := n') hab hca hcb S
    ⟨w.reverse, by rw [← hw, revStates, List.reverse_reverse]⟩ :
    ∀ S : Set (Fin (n' + 2)), ∃ w, revStates (dfa a b n') w = S)
  simpa [ENat.card_eq_coe_fintype_card, Fintype.card_set] using
    le_stateComplexity_of_injective (L := (dfa a b n').accepts.reverse) w fun S S' h =>
      hw S ▸ hw S' ▸ revStates_eq_of_leftQuotient_eq _ (fun q => ⟨_, eval_replicate_a q⟩) h

/-- Every nonempty set of states is reached on `x ++ z` (`x` arbitrary) for some fixed `z`. -/
private theorem imgRealized (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (S : Set (Fin (n' + 2)))
    (hS : S.Nonempty) : ∃ z, quotStates (dfa a b n') ⊤ z = S := by
  have hrange : ∀ z, quotStates (dfa a b n') ⊤ z =
      Set.range fun q => (dfa a b n').evalFrom q z := fun z => Set.ext fun _ => by
    simp only [Cslib.ForMathlib.DFA.mem_quotStates, Set.mem_range, DFA.eval, evalFrom_of_append]
    exact ⟨fun ⟨_, _, hx⟩ => ⟨_, hx⟩, fun ⟨q, hq⟩ =>
      ⟨List.replicate q.val a, trivial, by rw [← DFA.eval, eval_replicate_a, hq]⟩⟩
  simp only [hrange]
  induction h : Sᶜ.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hU : S = Set.univ
    · exact ⟨[], by simp [hU]⟩
    obtain ⟨t, ht⟩ : ∃ t, t ∉ S := Set.nonempty_compl.mpr hU
    obtain ⟨s, hs⟩ := hS
    obtain ⟨ρ, hρt, hρs⟩ := exists_perm_pair (n' := n') (fun h => ht (h ▸ hs) : t ≠ s)
    have hlt : (insert t S)ᶜ.ncard < k := by
      rw [show (insert t S)ᶜ = Sᶜ \ {t} from Set.ext fun _ => by simp [not_or, and_comm], ← h]
      exact Set.ncard_sdiff_singleton_lt_of_mem ht
    obtain ⟨z₀, hz₀⟩ := ih _ hlt (insert t S) ⟨s, Set.mem_insert_of_mem _ hs⟩ rfl
    obtain ⟨wρ, hwρ⟩ := exists_evalFrom_eq_perm (n' := n') hab ρ
    obtain ⟨wρ', hwρ'⟩ := exists_evalFrom_eq_perm (n' := n') hab ρ.symm
    refine ⟨z₀ ++ wρ ++ [c] ++ wρ', Set.ext fun q => ?_⟩
    simp only [Set.mem_range, evalFrom_of_append, hwρ, evalFrom_singleton, hwρ',
      Equiv.symm_apply_eq]
    rw [show (∃ p, (dfa a b n').step (ρ ((dfa a b n').evalFrom p z₀)) c = ρ q) ↔
        ∃ r ∈ insert t S, (dfa a b n').step (ρ r) c = ρ q by rw [← hz₀, Set.exists_range_iff]]
    simp only [Set.mem_insert_iff, step_c hca hcb]
    have hne : ∀ r ∈ S, ρ r ≠ Fin.last (n' + 1) :=
      fun r hr => hρt ▸ ρ.injective.ne (mt (· ▸ hr) ht)
    refine ⟨?_, fun hq => ⟨q, Or.inr hq, by simp [hne q hq]⟩⟩
    rintro ⟨r, rfl | hr, heq⟩
    · exact (by simpa [hρt, ← hρs] using heq : s = q) ▸ hs
    · exact (by simpa [hne r hr] using heq : r = q) ▸ hr

/-- The left quotient of the witness language by `⊤` has state complexity `2^(n' + 2) - 1`. -/
private theorem stateComplexity_leftQuotientBy_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (leftQuotientBy (dfa a b n').accepts ⊤).stateComplexity = 2 ^ (n' + 2) - 1 := by
  classical
  refine le_antisymm (by simpa using stateComplexity_leftQuotientBy_accepts_le (dfa a b n') ⊤) ?_
  choose w hw using fun S : {S : Set (Fin (n' + 2)) // S ≠ ∅} =>
    imgRealized (a := a) (b := b) (c := c) (n' := n') hab hca hcb S.val
      (Set.ne_empty_iff_nonempty.mp S.property)
  have := le_stateComplexity_of_injective
    (L := leftQuotientBy (dfa a b n').accepts ⊤) w fun S S' h => Subtype.ext <| Set.ext fun q => by
      simpa [leftQuotient_leftQuotientBy_accepts, Language.mem_iSup,
        replicate_mem_acceptsFrom_iff, hw] using
        iff_of_eq (congrArg (List.replicate (Fin.last (n' + 1) - q).val a ∈ ·) h)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype_compl, Fintype.card_set,
    Fintype.card_subtype_eq, Fintype.card_fin] at this
  exact_mod_cast this

end DFA.RevWitness

namespace Cslib.ForMathlib.Language

open _root_.Language (stateComplexity_top)

open DFA.RevWitness in
/-- **Tightness of the reversal bound**: over an alphabet with three distinct letters, for every
`n ≥ 2` some language of state complexity `n` has a reversal of state complexity `2^n`. The
bound `2^n` is [Yu1997, §5.1.2, p. 102]; the witness is ours. -/
theorem exists_stateComplexity_reverse_eq {α : Type u} {a b c : α} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : Language α, L.stateComplexity = n ∧ L.reverse.stateComplexity = 2 ^ n := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  exact ⟨(dfa a b n').accepts, stateComplexity_dfa, stateComplexity_reverse_dfa hab hca hcb⟩

open DFA.RevWitness in
/-- **Tightness of the left quotient bound**: over an alphabet with three distinct letters, for
every `n ≥ 1` there are languages `L` and `M`, with `M` of state complexity `n`, such that the
left quotient `L \ M` has state complexity `2^n - 1`; the proof takes `L = ⊤`. The bound is
[Yu1997, §5.1, p. 97]; the witness for `n ≥ 2` is ours, and for `n = 1` it is `M = ⊤`. -/
theorem exists_stateComplexity_leftQuotientBy_eq {α : Type u} {a b c : α} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ L M : Language α, M.stateComplexity = n ∧
      (leftQuotientBy M L).stateComplexity = 2 ^ n - 1 := by
  classical
  obtain rfl | h2 := eq_or_lt_of_le hn
  · refine ⟨⊤, ⊤, by simp, ?_⟩
    rw [show leftQuotientBy (⊤ : Language α) ⊤ = ⊤ from
      Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨[], trivial, trivial⟩⟩, stateComplexity_top]
    rfl
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  exact ⟨⊤, (dfa a b n').accepts, stateComplexity_dfa,
    stateComplexity_leftQuotientBy_dfa hab hca hcb⟩

end Cslib.ForMathlib.Language

/-! ### Determinizing NFA -/

namespace Cslib.ForMathlib.NFA

variable {α : Type u} {σ : Type v}

/-- **Subset construction bound** [Yu1997, §2.2, Lemma 2.2; §5.1.2, p. 102]: the language of an
NFA with `n` states has state complexity at most `2^n`. -/
theorem stateComplexity_accepts_le [Fintype σ] (N : NFA α σ) :
    N.accepts.stateComplexity ≤ 2 ^ Fintype.card σ := by
  classical
  have := Language.stateComplexity_accepts_le_card N.toDFA
  rwa [_root_.NFA.toDFA_correct, ENat.card_eq_coe_fintype_card, Fintype.card_set] at this

end Cslib.ForMathlib.NFA

namespace Cslib.ForMathlib.Language

open Cslib.ForMathlib.NFA (stateComplexity_accepts_le)

open DFA.RevWitness in
/-- **Tightness of the subset construction** [Yu1997, §5.1.2, p. 102]: over an alphabet with
three distinct letters, for every `n ≥ 1` some NFA with `n` states and a single start state, as in
the chapter's definition, accepts a language of state complexity `2^n`. For `n ≥ 2` it is, as Yu
remarks, the reversal of the reversal witness; for `n = 1` it accepts only the empty word. -/
theorem exists_nfa_stateComplexity_eq {α : Type u} {a b c : α} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : NFA α (Fin n), (∃ q₀, N.start = {q₀}) ∧ N.accepts.stateComplexity = 2 ^ n := by
  classical
  obtain rfl | h2 := eq_or_lt_of_le hn
  · let N : NFA α (Fin 1) := { step := fun _ _ => ∅, start := {0}, accept := {0} }
    have hmem : ∀ x, x ∈ N.accepts ↔ x = [] := fun
      | [] => by simp [N, NFA.mem_accepts]
      | _ :: _ => by
        have hempty : ∀ u, N.evalFrom ∅ u = ∅ :=
          List.rec rfl fun _ _ ih => by rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]
        simp [N, NFA.mem_accepts, NFA.evalFrom_cons, NFA.stepSet, hempty]
    refine ⟨N, ⟨0, rfl⟩, le_antisymm (by simpa using stateComplexity_accepts_le N) ?_⟩
    simpa using _root_.Language.le_stateComplexity_of_injective (L := N.accepts)
      (fun t : Bool => if t then [] else [a]) fun t t' h => by
        have hmem' := iff_of_eq (congrArg ([] ∈ ·) h)
        cases t <;> cases t' <;> simp [_root_.Language.mem_leftQuotient, hmem] at hmem' ⊢
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    refine ⟨(dfa a b n').toNFA.reverse, ⟨Fin.last (n' + 1), rfl⟩, ?_⟩
    rw [← NFA.toDFA_correct, Cslib.ForMathlib.DFA.toNFA_reverse_toDFA_accepts,
      stateComplexity_reverse_dfa hab hca hcb]

end Cslib.ForMathlib.Language
