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
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.Data.Nat.Div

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
    revStates M x = revStates M x' := by
  ext q
  obtain ⟨u, rfl⟩ := hM q
  have h1 : u.reverse ∈ M.accepts.reverse.leftQuotient x ↔
      u.reverse ∈ M.accepts.reverse.leftQuotient x' := by rw [h]
  rw [leftQuotient_reverse_accepts, leftQuotient_reverse_accepts] at h1
  change M.eval u.reverse.reverse ∈ revStates M x ↔ M.eval u.reverse.reverse ∈ revStates M x' at h1
  rwa [List.reverse_reverse] at h1

/-- The subset automaton of the reversed automaton, Yu's `τ(γ(M))`, is in the state
`revStates M x` after reading `x`. -/
theorem eval_toNFA_reverse_toDFA (x : List α) :
    M.toNFA.reverse.toDFA.eval x = revStates M x := by
  induction x using List.reverseRecOn with
  | nil =>
    ext q
    exact Iff.rfl
  | append_singleton x a ih =>
    rw [eval_append_singleton, ih]
    ext q
    change q ∈ M.toNFA.reverse.stepSet _ a ↔ _
    simp only [NFA.mem_stepSet, NFA.reverse_step, toNFA_step, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    change (∃ t, M.evalFrom t x.reverse ∈ M.accept ∧ t = M.step q a) ↔
      M.evalFrom q (x ++ [a]).reverse ∈ M.accept
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, evalFrom_cons]
    exact ⟨fun ⟨t, ht, hq⟩ => hq ▸ ht, fun h => ⟨_, h, rfl⟩⟩

/-- Yu's `τ(γ(M))` accepts the reversal of `L(M)`. -/
theorem toNFA_reverse_toDFA_accepts : M.toNFA.reverse.toDFA.accepts = M.accepts.reverse := by
  ext x
  rw [NFA.toDFA_correct, NFA.mem_accepts_reverse, toNFA_correct]
  exact Iff.rfl

/-- **Brzozowski's minimization** [Yu1997, §4.3, Theorem 4.9]: if every state of `M` is
reachable, the reachable part of the subset automaton of the reversed automaton, which accepts
`L(M)ᴿ`, has exactly as many states as a minimal complete DFA for `L(M)ᴿ`. -/
theorem stateComplexity_reverse_eq_encard_range (hM : ∀ q, ∃ u, M.eval u = q) :
    M.accepts.reverse.stateComplexity = (Set.range M.toNFA.reverse.toDFA.eval).encard := by
  have hev : M.toNFA.reverse.toDFA.eval = revStates M := funext (eval_toNFA_reverse_toDFA M)
  have hrange : Set.range M.accepts.reverse.leftQuotient =
      (fun S : Set σ => ({y | M.eval y.reverse ∈ S} : Language α)) '' Set.range (revStates M) := by
    rw [← Set.range_comp]
    congr 1
    funext x
    exact leftQuotient_reverse_accepts M x
  rw [hev, stateComplexity_eq_encard, hrange]
  refine Set.InjOn.encard_image ?_
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
  refine revStates_eq_of_leftQuotient_eq M hM ?_
  rw [leftQuotient_reverse_accepts, leftQuotient_reverse_accepts]
  exact h

/-- **State complexity of reversal** [Yu1997, §5.1.2, p. 102]: the reversal of a language
accepted by a complete DFA with `n` states has state complexity at most `2^n`. -/
theorem stateComplexity_accepts_reverse_le [Fintype σ] :
    M.accepts.reverse.stateComplexity ≤ 2 ^ Fintype.card σ := by
  classical
  have := stateComplexity_le_of_forall_exists (L := M.accepts.reverse)
    (fun S : Set σ => ({y | M.eval y.reverse ∈ S} : Language α))
    fun x => ⟨_, leftQuotient_reverse_accepts M x⟩
  simpa [ENat.card_eq_coe_fintype_card, Fintype.card_set] using this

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
  have := Cslib.ForMathlib.DFA.stateComplexity_accepts_reverse_le L.toDFA
  rw [L.accepts_toDFA] at this
  exact this.trans (by exact_mod_cast Nat.pow_le_pow_right two_pos hc)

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
  simp only [mem_leftQuotient, mem_leftQuotientBy, _root_.Language.mem_iSup, exists_prop]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    change M.evalFrom (M.evalFrom M.start (x ++ z)) y ∈ M.accept
    rw [← evalFrom_of_append, List.append_assoc]
    exact h
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    refine ⟨x, hx, ?_⟩
    change M.evalFrom M.start (x ++ (z ++ y)) ∈ M.accept
    rw [← List.append_assoc, evalFrom_of_append]
    exact h

/-- **State complexity of the left quotient** [Yu1997, §5.1, p. 97]: the left quotient of a
language accepted by a complete DFA with `n` states by an arbitrary language has state complexity
at most `2^n - 1`. -/
theorem stateComplexity_leftQuotientBy_accepts_le [Fintype σ] (L : Language α) :
    (leftQuotientBy M.accepts L).stateComplexity ≤ 2 ^ Fintype.card σ - 1 := by
  classical
  have hcard : Fintype.card {S : Set σ // S ≠ ∅} = 2 ^ Fintype.card σ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_set, Fintype.card_subtype_eq]
  by_cases hL : ∃ x, x ∈ L
  · obtain ⟨x₀, hx₀⟩ := hL
    have := stateComplexity_le_of_forall_exists (L := leftQuotientBy M.accepts L)
      (fun S : {S : Set σ // S ≠ ∅} => ⨆ q ∈ S.val, M.acceptsFrom q)
      fun z => ⟨⟨quotStates M L z, Set.ne_empty_iff_nonempty.mpr ⟨_, x₀, hx₀, rfl⟩⟩,
        leftQuotient_leftQuotientBy_accepts M L z⟩
    rw [ENat.card_eq_coe_fintype_card, hcard] at this
    refine this.trans (le_of_eq ?_)
    norm_cast
  · push Not at hL
    have h0 : leftQuotientBy M.accepts L = 0 := by
      ext y
      exact ⟨fun ⟨x, hx, _⟩ => (hL x hx).elim, fun h => h.elim⟩
    have := stateComplexity_le_of_forall_exists (L := leftQuotientBy M.accepts L)
      (fun _ : Unit => (0 : Language α)) fun z => ⟨(), by rw [h0]; ext y; exact Iff.rfl⟩
    refine this.trans ?_
    have hc : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
    have h2 : 2 ≤ 2 ^ Fintype.card σ :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ Fintype.card σ := Nat.pow_le_pow_right (by norm_num) hc
    have h1 : 1 ≤ 2 ^ Fintype.card σ - 1 := by omega
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_unit]
    exact_mod_cast h1

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.Language

variable {α : Type u} {L M : Language α}

/-- **State complexity of the left quotient** [Yu1997, §5.1, p. 97]: the left quotient of a
language of state complexity at most `n` by an arbitrary language has state complexity at most
`2^n - 1`. -/
theorem stateComplexity_leftQuotientBy_le {n : ℕ} (hM : M.stateComplexity ≤ n) :
    (leftQuotientBy M L).stateComplexity ≤ 2 ^ n - 1 := by
  obtain ⟨_, hc⟩ := exists_fintype_card_range_leftQuotient_le hM
  have := Cslib.ForMathlib.DFA.stateComplexity_leftQuotientBy_accepts_le M.toDFA L
  rw [M.accepts_toDFA] at this
  refine this.trans ?_
  have := Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hc) 1
  exact_mod_cast this

end Cslib.ForMathlib.Language

namespace DFA.RevWitness

open Language Equiv
open Cslib.ForMathlib.DFA (revStates revStates_eq_of_leftQuotient_eq
  stateComplexity_accepts_reverse_le quotStates leftQuotient_leftQuotientBy_accepts
  stateComplexity_leftQuotientBy_accepts_le)
open Cslib.ForMathlib.Language (leftQuotientBy)

variable {α : Type u}

private theorem pred_lt_of_two_le {n : ℕ} (hn : 2 ≤ n) : n - 1 < n := by omega

/-- The state `0`. -/
private def zero {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩

/-- The state `n - 1`. -/
private def last {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 1, pred_lt_of_two_le hn⟩

private theorem zero_ne_last {n : ℕ} (hn : 2 ≤ n) : zero hn ≠ last hn := by
  simp only [zero, last, ne_eq, Fin.mk.injEq]
  omega

variable [DecidableEq α]

/-- The witness: `a` rotates the states, `b` swaps `0` and `1`, every other letter sends `n - 1`
to `0`, and `n - 1` is the only accepting state. -/
private def dfa (a b : α) {n : ℕ} (hn : 2 ≤ n) : DFA α (Fin n) where
  step q x :=
    if x = a then finRotate n q
    else if x = b then swap (zero hn) (finRotate n (zero hn)) q
    else if q = last hn then zero hn else q
  start := zero hn
  accept := {last hn}

variable {a b c : α} {n : ℕ} {hn : 2 ≤ n}

private theorem step_a (q : Fin n) : (dfa a b hn).step q a = finRotate n q := by
  simp [dfa]

private theorem step_b (hab : a ≠ b) (q : Fin n) :
    (dfa a b hn).step q b = swap (zero hn) (finRotate n (zero hn)) q := by
  simp [dfa, hab.symm]

private theorem step_c (hca : c ≠ a) (hcb : c ≠ b) (q : Fin n) :
    (dfa a b hn).step q c = if q = last hn then zero hn else q := by
  simp [dfa, hca, hcb]

private theorem val_evalFrom_replicate_a (q : Fin n) (j : ℕ) :
    ((dfa a b hn).evalFrom q (List.replicate j a)).val = (q.val + j) % n := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ j ih =>
    rw [List.replicate_succ', evalFrom_append_singleton, step_a, val_finRotate_eq_mod, ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- The word `a^(n-1-p)` is accepted exactly from the state `p`. -/
private theorem replicate_mem_acceptsFrom_iff (p q : Fin n) :
    List.replicate (n - 1 - p.val) a ∈ (dfa a b hn).acceptsFrom q ↔ q = p := by
  rw [mem_acceptsFrom]
  change _ = last hn ↔ _
  rw [Fin.ext_iff, val_evalFrom_replicate_a, Fin.ext_iff]
  exact Nat.add_sub_one_sub_mod_eq_sub_one_iff p.isLt q.isLt

private theorem eval_replicate_a (q : Fin n) :
    (dfa a b hn).eval (List.replicate q.val a) = q := Fin.ext <| by
  change ((dfa a b hn).evalFrom (zero hn) _).val = _
  rw [val_evalFrom_replicate_a, show (zero hn).val = 0 from rfl, zero_add]
  exact Nat.mod_eq_of_lt q.isLt

private theorem reachable (q : Fin n) : ∃ u, (dfa a b hn).eval u = q :=
  ⟨_, eval_replicate_a q⟩

/-- The witness has `n` reachable, pairwise distinguishable states. -/
private theorem stateComplexity_dfa : (dfa a b hn).accepts.stateComplexity = n := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card (dfa a b hn)) ?_
  have := le_stateComplexity_of_injective (L := (dfa a b hn).accepts)
    (fun p : Fin n => List.replicate p.val a) fun p q h => by
      simp only [Function.comp_apply, leftQuotient_accepts_apply, eval_replicate_a] at h
      have hq := (replicate_mem_acceptsFrom_iff (a := a) (b := b) (hn := hn) q q).mpr rfl
      rw [← h] at hq
      exact (replicate_mem_acceptsFrom_iff q p).mp hq
  simpa using this

/-- The rotation and the swap of `0` and `1` generate every permutation. -/
private theorem mem_closure_generators (π : Perm (Fin n)) :
    π ∈ Submonoid.closure ({finRotate n, swap (zero hn) (finRotate n (zero hn))} :
      Set (Perm (Fin n))) := by
  rw [← Subgroup.closure_toSubmonoid_of_finite, Perm.closure_cycle_adjacent_swap
    (isCycle_finRotate_of_le hn) (supportFinset_finRotate_of_le hn)]
  trivial

/-- Two distinct states can be moved to `n - 1` and `0` by a permutation. -/
private theorem exists_perm_pair {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂) :
    ∃ ρ : Perm (Fin n), ρ s₁ = last hn ∧ ρ s₂ = zero hn := by
  set y := swap s₁ (last hn) s₂ with hy
  have hyl : y ≠ last hn := by
    rw [hy, Ne, swap_apply_eq_iff, swap_apply_right]
    exact fun h => hne h.symm
  refine ⟨swap y (zero hn) * swap s₁ (last hn), ?_, ?_⟩
  · rw [Perm.coe_mul, Function.comp_apply, swap_apply_left,
      swap_apply_of_ne_of_ne hyl.symm (zero_ne_last hn).symm]
  · rw [Perm.coe_mul, Function.comp_apply, ← hy, swap_apply_left]

variable (a b hn) in
/-- The sets of states from which the witness accepts some fixed word. -/
private def Realized (T : Set (Fin n)) : Prop :=
  ∃ w, {q | (dfa a b hn).evalFrom q w ∈ (dfa a b hn).accept} = T

private theorem Realized.preimage_step {T : Set (Fin n)} (h : Realized a b hn T) (d : α) :
    Realized a b hn {q | (dfa a b hn).step q d ∈ T} := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨d :: w, by simp [evalFrom_cons]⟩

/-- The permutations that preserve the realized sets under preimages. -/
private def preserving : Submonoid (Perm (Fin n)) where
  carrier := {π | ∀ T, Realized a b hn T → Realized a b hn (π ⁻¹' T)}
  one_mem' T hT := by simpa using hT
  mul_mem' {π ρ} hπ hρ T hT := by
    rw [Perm.coe_mul, Set.preimage_comp]
    exact hρ _ (hπ _ hT)

/-- Every permutation preserves the realized sets, since `a` and `b` generate the symmetric
group. -/
private theorem Realized.preimage_perm (hab : a ≠ b) {T : Set (Fin n)} (h : Realized a b hn T)
    (π : Perm (Fin n)) : Realized a b hn (π ⁻¹' T) := by
  have hgen : Submonoid.closure ({finRotate n, swap (zero hn) (finRotate n (zero hn))} :
      Set (Perm (Fin n))) ≤ preserving (a := a) (b := b) (hn := hn) := by
    rw [Submonoid.closure_le]
    rintro π (rfl | rfl) T hT
    · have := hT.preimage_step a
      simp only [step_a] at this
      exact this
    · have := hT.preimage_step b
      simp only [step_b hab] at this
      exact this
  exact hgen (mem_closure_generators π) T h

private theorem realized_last : Realized a b hn {last hn} :=
  ⟨[], rfl⟩

/-- Every set of states is realized. -/
private theorem realized (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (S : Set (Fin n)) :
    Realized a b hn S := by
  induction h : S.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl | ⟨s, rfl⟩ : S = ∅ ∨ ∃ s, S = {s} := by
        rcases Nat.lt_or_ge k 1 with hk1 | hk1
        · exact Or.inl ((Set.ncard_eq_zero (s := S)).mp (by omega))
        · exact Or.inr (Set.ncard_eq_one.mp (by omega))
      · have := (realized_last (a := a) (b := b) (hn := hn)).preimage_step c
        convert this using 1
        ext q
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, step_c hca hcb,
          Set.mem_singleton_iff, false_iff]
        split_ifs with hq
        · exact zero_ne_last hn
        · exact hq
      · convert (realized_last (a := a) (b := b) (hn := hn)).preimage_perm hab
          (swap s (last hn)) using 1
        ext q
        simp [swap_apply_eq_iff]
    · obtain ⟨s₁, s₂, hs₁, hs₂, hne⟩ := (Set.one_lt_ncard_iff (s := S)).mp (by omega)
      obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_perm_pair (hn := hn) hne
      set U := ρ '' S with hU
      have hlU : last hn ∈ U := ⟨s₁, hs₁, hρ₁⟩
      have hzU : zero hn ∈ U := ⟨s₂, hs₂, hρ₂⟩
      have hUcard : U.ncard = k := by
        rw [hU, Set.ncard_image_of_injective _ ρ.injective, h]
      have hT := ih _ (hUcard ▸ Set.ncard_sdiff_singleton_lt_of_mem hlU) (U \ {last hn}) rfl
      have hUreal : Realized a b hn U := by
        convert hT.preimage_step c using 1
        ext q
        simp only [Set.mem_ofPred_eq, step_c hca hcb, Set.mem_sdiff, Set.mem_singleton_iff]
        split_ifs with hq
        · subst hq
          exact iff_of_true hlU ⟨hzU, zero_ne_last hn⟩
        · exact ⟨fun h => ⟨h, hq⟩, fun h => h.1⟩
      convert hUreal.preimage_perm hab ρ using 1
      rw [hU, Set.preimage_image_eq _ ρ.injective]

/-- The reversal of the witness language has state complexity `2^n`. -/
private theorem stateComplexity_reverse_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (dfa a b hn).accepts.reverse.stateComplexity = 2 ^ n := by
  refine le_antisymm (by simpa using stateComplexity_accepts_reverse_le (dfa a b hn)) ?_
  have hw : ∀ S : Set (Fin n), ∃ w, revStates (dfa a b hn) w = S := fun S => by
    obtain ⟨w, hw⟩ := realized (hn := hn) hab hca hcb S
    exact ⟨w.reverse, by rw [← hw, revStates, List.reverse_reverse]⟩
  choose w hw using hw
  have := le_stateComplexity_of_injective (L := (dfa a b hn).accepts.reverse) w fun S S' h => by
    rw [← hw S, ← hw S']
    exact revStates_eq_of_leftQuotient_eq _ reachable h
  simpa [ENat.card_eq_coe_fintype_card, Fintype.card_set] using this

variable (a b hn) in
/-- The sets of states that the witness reaches on `x ++ z`, `x` arbitrary, for a fixed `z`. -/
private def ImgRealized (T : Set (Fin n)) : Prop :=
  ∃ z, quotStates (dfa a b hn) ⊤ z = T

private theorem imgRealized_univ : ImgRealized a b hn Set.univ :=
  ⟨[], Set.eq_univ_of_forall fun q =>
    ⟨List.replicate q.val a, trivial, by rw [List.append_nil]; exact eval_replicate_a q⟩⟩

private theorem ImgRealized.image_step {T : Set (Fin n)} (h : ImgRealized a b hn T) (d : α) :
    ImgRealized a b hn ((fun q => (dfa a b hn).step q d) '' T) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z ++ [d], Set.ext fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← List.append_assoc, eval_append_singleton]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [← List.append_assoc, eval_append_singleton]⟩

/-- The permutations that preserve the image-realized sets. -/
private def imgPreserving : Submonoid (Perm (Fin n)) where
  carrier := {π | ∀ T, ImgRealized a b hn T → ImgRealized a b hn (π '' T)}
  one_mem' T hT := by simpa using hT
  mul_mem' {π ρ} hπ hρ T hT := by
    rw [Perm.coe_mul, Set.image_comp]
    exact hπ _ (hρ _ hT)

private theorem ImgRealized.image_perm (hab : a ≠ b) {T : Set (Fin n)}
    (h : ImgRealized a b hn T) (π : Perm (Fin n)) : ImgRealized a b hn (π '' T) := by
  have hgen : Submonoid.closure ({finRotate n, swap (zero hn) (finRotate n (zero hn))} :
      Set (Perm (Fin n))) ≤ imgPreserving (a := a) (b := b) (hn := hn) := by
    rw [Submonoid.closure_le]
    rintro π (rfl | rfl) T hT
    · have := ImgRealized.image_step (hn := hn) hT a
      simp only [step_a] at this
      exact this
    · have := ImgRealized.image_step (hn := hn) hT b
      simp only [step_b hab] at this
      exact this
  exact hgen (mem_closure_generators π) T h

/-- Every nonempty set of states is image-realized. -/
private theorem imgRealized (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (S : Set (Fin n))
    (hS : S.Nonempty) : ImgRealized a b hn S := by
  induction h : n - S.ncard using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hU : S = Set.univ
    · exact hU ▸ imgRealized_univ
    obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
      by_contra hc
      push Not at hc
      exact hU (Set.eq_univ_of_forall hc)
    obtain ⟨s, hs⟩ := hS
    obtain ⟨ρ, hρt, hρs⟩ := exists_perm_pair (hn := hn) (fun h => ht (h ▸ hs) : t ≠ s)
    have hcard : (insert t S).ncard ≤ n := by
      simpa using Set.ncard_le_card (insert t S)
    have hlt : n - (insert t S).ncard < k := by
      rw [Set.ncard_insert_of_notMem ht] at hcard ⊢
      omega
    have hI := (ih _ hlt (insert t S) ⟨s, Set.mem_insert_of_mem _ hs⟩ rfl).image_perm hab ρ
    have key : (fun q => (dfa a b hn).step q c) '' (ρ '' insert t S) = ρ '' S := by
      ext q
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        simp only [step_c hca hcb]
        split_ifs with hrl
        · exact ⟨s, hs, hρs⟩
        · rcases hr with rfl | hr
          · exact (hrl hρt).elim
          · exact ⟨r, hr, rfl⟩
      · intro hq
        refine ⟨q, Set.image_mono (Set.subset_insert _ _) hq, ?_⟩
        simp only [step_c hca hcb, ite_eq_right_iff]
        rintro rfl
        obtain ⟨r, hr, hrq⟩ := hq
        exact (ht (ρ.injective (hrq.trans hρt.symm) ▸ hr)).elim
    have := (key ▸ hI.image_step c).image_perm hab ρ.symm
    rwa [Equiv.symm_image_image] at this

/-- The left quotient of the witness language by `⊤` has state complexity `2^n - 1`. -/
private theorem stateComplexity_leftQuotientBy_dfa (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (leftQuotientBy (dfa a b hn).accepts ⊤).stateComplexity = 2 ^ n - 1 := by
  refine le_antisymm (by simpa using stateComplexity_leftQuotientBy_accepts_le (dfa a b hn) ⊤) ?_
  have hw : ∀ S : {S : Set (Fin n) // S ≠ ∅}, ∃ z, quotStates (dfa a b hn) ⊤ z = S.val :=
    fun S => imgRealized hab hca hcb S.val (Set.ne_empty_iff_nonempty.mp S.property)
  choose w hw using hw
  have key : ∀ (z : List α) (q : Fin n), List.replicate (n - 1 - q.val) a ∈
      (leftQuotientBy (dfa a b hn).accepts ⊤).leftQuotient z ↔
        q ∈ quotStates (dfa a b hn) ⊤ z := by
    intro z q
    rw [leftQuotient_leftQuotientBy_accepts]
    simp only [Language.mem_iSup, exists_prop, replicate_mem_acceptsFrom_iff]
    exact ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ hp, fun hq => ⟨q, hq, rfl⟩⟩
  have := le_stateComplexity_of_injective
    (L := leftQuotientBy (dfa a b hn).accepts ⊤) w fun S S' h => by
      simp only [Function.comp_apply] at h
      refine Subtype.ext ?_
      rw [← hw S, ← hw S']
      ext q
      rw [← key, ← key, h]
  classical
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype_compl, Fintype.card_set,
    Fintype.card_subtype_eq, Fintype.card_fin] at this
  refine le_of_eq_of_le ?_ this
  norm_cast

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
  exact ⟨(dfa a b hn).accepts, stateComplexity_dfa, stateComplexity_reverse_dfa hab hca hcb⟩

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
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have hq : leftQuotientBy (⊤ : Language α) ⊤ = ⊤ := by
      ext y
      exact ⟨fun _ => trivial, fun _ => ⟨[], trivial, trivial⟩⟩
    exact ⟨⊤, ⊤, by rw [stateComplexity_top]; rfl, by rw [hq, stateComplexity_top]; rfl⟩
  exact ⟨⊤, (dfa a b h2).accepts, stateComplexity_dfa,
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
    have hmem : ∀ x, x ∈ N.accepts ↔ x = [] := by
      have hempty : ∀ x, N.evalFrom ∅ x = ∅ := fun x => by
        induction x with
        | nil => rfl
        | cons c x ih => rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]
      rintro (_ | ⟨c, x⟩)
      · simp [N, NFA.mem_accepts]
      · rw [NFA.mem_accepts, NFA.evalFrom_cons,
          show N.stepSet N.start c = ∅ by simp [N, NFA.stepSet], hempty]
        simp
    refine ⟨N, ⟨0, rfl⟩, le_antisymm (by simpa using stateComplexity_accepts_le N) ?_⟩
    have := _root_.Language.le_stateComplexity_of_injective (L := N.accepts)
      (fun t : Bool => if t then [] else [a]) fun t t' h => by
        have key : ∀ t : Bool, [] ∈ N.accepts.leftQuotient (if t then [] else [a]) ↔ t = true := by
          intro t
          cases t <;> simp [_root_.Language.mem_leftQuotient, hmem]
        have ht := key t
        rw [Function.comp_apply, Function.comp_apply] at h
        rw [h] at ht
        exact Bool.eq_iff_iff.mpr (ht.symm.trans (key t'))
    simpa using this
  · refine ⟨(dfa a b h2).toNFA.reverse, ⟨last h2, rfl⟩, ?_⟩
    rw [← NFA.toDFA_correct, Cslib.ForMathlib.DFA.toNFA_reverse_toDFA_accepts,
      stateComplexity_reverse_dfa hab hca hcb]

end Cslib.ForMathlib.Language
