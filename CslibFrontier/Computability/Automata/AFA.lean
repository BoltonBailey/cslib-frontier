/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import Mathlib.Computability.NFA
public import Mathlib.Data.Nat.Log

/-!
# Alternating Finite Automata and Reversal

An alternating finite automaton (AFA) [Yu1997, §2.3.1] generalizes an NFA. When it reads a
letter `a` in state `q`, every state works on the rest of the input in parallel, and `q`
combines their results with an arbitrary Boolean function `g q a`. A word is accepted if the
start state computes `true`, where the empty word yields the characteristic vector of the
accepting states. Here a vector of Boolean results is a set `u : Set σ` of states, and `g q a`
is a predicate on such sets.

An AFA computes from the end of the word towards its start. Reading the word backwards is
therefore deterministic, which gives Yu's link between AFA and reversal:

* an AFA with `n` states accepts a language whose reversal is accepted by a DFA with at most
  `2^n` states [Yu1997, §2.3.4, Theorem 2.13]: the DFA's states are the vectors. Reversing that
  DFA gives an equivalent NFA with several start states on `2^n` states (Theorem 2.12);
* conversely, if a language is accepted by a complete DFA with at most `2^k` states, its
  reversal is accepted by an s-AFA with `k + 1` states [Yu1997, §2.3.5, Theorem 2.14,
  "only if" part]. An *s-AFA* is an AFA whose functions `g q a` ignore the start state. The DFA
  states are encoded by `k` Boolean state bits, and an extra start state reports acceptance.
  Hence an `n`-state DFA has a reversal accepted by an s-AFA with `⌈log₂ n⌉ + 1` states
  [Yu1997, §2.3.5, Corollary 2.1].

## Main definitions

* `Cslib.Automata.AFA`: alternating finite automata, with `Cslib.Automata.AFA.evalVec` and
  `Cslib.Automata.AFA.accepts`.
* `Cslib.Automata.AFA.IsSAFA`: the start state does not occur in any transition function.
* `Cslib.Automata.AFA.reverseDFA`: the DFA on vectors that reads words backwards.
* `Cslib.ForMathlib.DFA.reverseAFA`: the `(k + 1)`-state s-AFA for the reversal of a DFA language,
  given an injective encoding of the DFA states by `k` bits.

## Main results

* `Cslib.Automata.AFA.accepts_reverseDFA`,
  `Cslib.Automata.AFA.stateComplexity_reverse_accepts_le`,
  `Cslib.Automata.AFA.isRegular_accepts` [Yu1997, Theorem 2.13].
* `Cslib.Automata.AFA.accepts_reverse_toNFA_reverseDFA`: an equivalent NNFA on `2^n` states
  [Yu1997, Theorem 2.12].
* `Cslib.ForMathlib.DFA.exists_isSAFA_accepts_eq_reverse` [Yu1997, Theorem 2.14, "only if" part].
* `Cslib.ForMathlib.DFA.exists_isSAFA_clog` [Yu1997, Corollary 2.1].
* `Cslib.Automata.AFA.accepts_normalize`, `Cslib.Automata.AFA.normalize_accept_subset`: at most
  one final state [Yu1997, Theorem 2.9].
* `Cslib.Automata.AFA.two_le_stateComplexity_reverse_startsWith`: the "if" part of
  [Yu1997, Theorem 2.14] fails as stated for `k = 0`, and so does the lower bound of
  [Yu1997, Theorem 4.10].
* `Cslib.ForMathlib.Language.exists_isSAFA_clog_of_stateComplexity_reverse_le`: a language whose
  reversal has state complexity at most `k` is accepted by an s-AFA with `⌈log₂ k⌉ + 1` states
  [Yu1997, Theorem 4.10, upper bound].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.3, §4.3][Yu1997]
-/

public section

universe u v w

namespace Cslib.Automata

/-- An alternating finite automaton [Yu1997, §2.3.1]. In state `q`, after the remaining input has
produced the vector `u` of results of all states, reading `a` gives the result `g q a u`. -/
structure AFA (α : Type u) (σ : Type v) where
  /-- The start state. -/
  start : σ
  /-- The accepting states, i.e. the vector of results on the empty word. -/
  accept : Set σ
  /-- The Boolean function that state `q` applies on reading `a`. -/
  g : σ → α → Set σ → Prop

namespace AFA

variable {α : Type u} {σ : Type v} (A : AFA α σ)

/-- The vector of results of all states on `w`, starting from the vector `u` at the end of `w`
(Yu's `g(w, u)`). -/
@[expose] def evalVec : List α → Set σ → Set σ
  | [], u => u
  | a :: w, u => {q | A.g q a (evalVec w u)}

@[simp]
theorem evalVec_nil (u : Set σ) : A.evalVec [] u = u :=
  rfl

@[simp]
theorem mem_evalVec_cons {a : α} {w : List α} {u : Set σ} {q : σ} :
    q ∈ A.evalVec (a :: w) u ↔ A.g q a (A.evalVec w u) :=
  Iff.rfl

/-- The language of an AFA: the words on which the start state computes `true`. -/
@[expose] def accepts : Language α :=
  {w | A.start ∈ A.evalVec w A.accept}

theorem mem_accepts {w : List α} : w ∈ A.accepts ↔ A.start ∈ A.evalVec w A.accept :=
  Iff.rfl

/-- An s-AFA [Yu1997, §2.3.3]: no transition function depends on the start state. -/
@[expose] def IsSAFA : Prop :=
  ∀ q a (u u' : Set σ), (∀ p, p ≠ A.start → (p ∈ u ↔ p ∈ u')) → (A.g q a u ↔ A.g q a u')

/-- The DFA on vectors that reads a word backwards and computes the AFA's vector. -/
@[expose] def reverseDFA : DFA α (Set σ) where
  step u a := {q | A.g q a u}
  start := A.accept
  accept := {u | A.start ∈ u}

theorem eval_reverseDFA (w : List α) : A.reverseDFA.eval w = A.evalVec w.reverse A.accept := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih, List.reverse_append]
    rfl

/-- The reversal of the language of an AFA is accepted by the DFA on its vectors
[Yu1997, §2.3.4, Theorem 2.13]. -/
theorem accepts_reverseDFA : A.reverseDFA.accepts = A.accepts.reverse := by
  ext w
  rw [DFA.mem_accepts, eval_reverseDFA, Language.mem_reverse]
  rfl

/-- **AFA and reversal** [Yu1997, §2.3.4, Theorem 2.13]: if `L` is accepted by an AFA with `n`
states, then its reversal has state complexity at most `2^n`. -/
theorem stateComplexity_reverse_accepts_le [Fintype σ] :
    A.accepts.reverse.stateComplexity ≤ 2 ^ Fintype.card σ := by
  classical
  have := Language.stateComplexity_accepts_le_card A.reverseDFA
  rwa [accepts_reverseDFA, ENat.card_eq_coe_fintype_card, Fintype.card_set] at this

/-- **AFA to NNFA** [Yu1997, §2.3.4, Theorem 2.12]: an AFA with `n` states is equivalent to an
NFA with a set of start states (Mathlib's `NFA`) on `2^n` states, namely the reversal of
`A.reverseDFA`. -/
theorem accepts_reverse_toNFA_reverseDFA : A.reverseDFA.toNFA.reverse.accepts = A.accepts := by
  ext w
  rw [NFA.mem_accepts_reverse, DFA.toNFA_correct, accepts_reverseDFA, Language.mem_reverse,
    List.reverse_reverse]

/-- AFA accept only regular languages. -/
theorem isRegular_accepts [Finite σ] : A.accepts.IsRegular := by
  have := Fintype.ofFinite σ
  rw [← Language.isRegular_reverse_iff, ← accepts_reverseDFA, Language.isRegular_iff]
  exact ⟨Set σ, inferInstance, A.reverseDFA, rfl⟩

/-- The AFA with the same states as `A`, start state as its only possible final state, and
transition functions twisted by `c = A.accept ∆ accept'`: Yu's normal form of Theorem 2.9. -/
@[expose] def normalize : AFA α σ where
  start := A.start
  accept := {q | q = A.start ∧ A.start ∈ A.accept}
  g q a u := A.g q a (symmDiff u (symmDiff A.accept {q | q = A.start ∧ A.start ∈ A.accept})) ↔
    q ∉ symmDiff A.accept {q | q = A.start ∧ A.start ∈ A.accept}

theorem evalVec_normalize (w : List α) :
    A.normalize.evalVec w A.normalize.accept = symmDiff (A.evalVec w A.accept)
      (symmDiff A.accept {q | q = A.start ∧ A.start ∈ A.accept}) := by
  induction w with
  | nil => exact (symmDiff_symmDiff_cancel_left _ _).symm
  | cons a w ih =>
    ext q
    change (A.g q a (symmDiff (A.normalize.evalVec w A.normalize.accept) _) ↔ _) ↔ _
    rw [ih, symmDiff_symmDiff_cancel_right]
    simp only [Set.mem_symmDiff, mem_evalVec_cons]
    tauto

/-- **Normal form with at most one final state** [Yu1997, §2.3.3, Theorem 2.9]: every AFA has an
equivalent AFA on the same states whose only possible final state is its start state, which is
final exactly when the empty word is accepted. -/
theorem accepts_normalize : A.normalize.accepts = A.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, evalVec_normalize, Set.mem_symmDiff]
  change (_ ∧ ¬(A.start ∈ symmDiff A.accept _)) ∨ _ ↔ _
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, true_and]
  tauto

theorem normalize_accept_subset : A.normalize.accept ⊆ {A.normalize.start} :=
  fun _ hq => hq.1

/-- The one-state s-AFA accepting the words that start with `a`. -/
@[expose] def startsWith (a : α) : AFA α Unit where
  start := ()
  accept := ∅
  g _ c _ := c = a

theorem startsWith_isSAFA (a : α) : (startsWith a).IsSAFA :=
  fun _ _ _ _ _ => Iff.rfl

/-- **The "if" part of [Yu1997, Theorem 2.14] fails for `k = 0`**: the chapter claims that if
the reversal of `L` is accepted by a `(k + 1)`-state s-AFA, then `L` is accepted by a complete
DFA with `2^k` states. The one-state s-AFA `startsWith a` accepts `a Σ*`, but its reversal
`Σ* a` needs two states, not `2^0 = 1`. -/
theorem two_le_stateComplexity_reverse_startsWith (a : α) :
    2 ≤ (startsWith a).accepts.reverse.stateComplexity := by
  have hmem : ∀ w : List α, w ∈ (startsWith a).accepts.reverse ↔ w.getLast? = some a := by
    intro w
    rw [Language.mem_reverse, mem_accepts]
    induction w using List.reverseRecOn with
    | nil => simp [startsWith]
    | append_singleton w c _ =>
      simp [startsWith, eq_comm]
  have := Language.le_stateComplexity_of_injective (L := (startsWith a).accepts.reverse)
    (fun b : Bool => if b then [a] else []) fun b b' h => by
      have key : ∀ b : Bool, [] ∈ (startsWith a).accepts.reverse.leftQuotient
          (if b then [a] else []) ↔ b = true := by
        intro b
        cases b <;> simp [Language.mem_leftQuotient, hmem]
      have hb := key b
      change (startsWith a).accepts.reverse.leftQuotient (if b then [a] else []) =
        (startsWith a).accepts.reverse.leftQuotient (if b' then [a] else []) at h
      rw [h] at hb
      exact Bool.eq_iff_iff.mpr (hb.symm.trans (key b'))
  simpa using this

end AFA

end Cslib.Automata

section

open Cslib.Automata (AFA)

namespace Cslib.ForMathlib.DFA

variable {α : Type u} {σ : Type v} {ι : Type w} (M : DFA α σ) (enc : σ → ι → Prop)

/-- The s-AFA for the reversal of `L(M)` [Yu1997, §2.3.5, proof of Theorem 2.14]. Its states
are the bits `ι` of an encoding `enc` of the states of `M`, together with the start state
`none`. On reading `a`, the bits compute the encoding of the `a`-successor of the decoded state,
and `none` reports whether that successor is accepting. -/
@[expose] noncomputable def reverseAFA : AFA α (Option ι) where
  start := none
  accept := {o | o.elim (M.start ∈ M.accept) (enc M.start)}
  g o a u :=
    letI : Nonempty σ := ⟨M.start⟩
    o.elim (M.step (Function.invFun enc (some · ∈ u)) a ∈ M.accept)
      (enc (M.step (Function.invFun enc (some · ∈ u)) a))

variable {M enc}

theorem reverseAFA_isSAFA : (reverseAFA M enc).IsSAFA := by
  intro q a u u' h
  have : (some · ∈ u) = (some · ∈ u') :=
    funext fun i => propext (h (some i) (Option.some_ne_none i))
  simp only [reverseAFA, this]

/-- The vectors of `reverseAFA M enc` encode the run of `M` on the reversed word. -/
private theorem evalVec_reverseAFA (henc : Function.Injective enc) (w : List α) :
    (some · ∈ (reverseAFA M enc).evalVec w (reverseAFA M enc).accept) =
        enc (M.eval w.reverse) ∧
      (none ∈ (reverseAFA M enc).evalVec w (reverseAFA M enc).accept ↔
        M.eval w.reverse ∈ M.accept) := by
  have : Nonempty σ := ⟨M.start⟩
  have hinv := Function.leftInverse_invFun (f := enc) henc
  induction w with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | cons a w ih =>
    rw [List.reverse_cons, DFA.eval_append_singleton]
    refine ⟨funext fun i => ?_, ?_⟩
    · change enc (M.step (Function.invFun enc (some · ∈ _)) a) i = _
      rw [ih.1, hinv]
    · change M.step (Function.invFun enc (some · ∈ _)) a ∈ M.accept ↔ _
      rw [ih.1, hinv]

theorem accepts_reverseAFA (henc : Function.Injective enc) :
    (reverseAFA M enc).accepts = M.accepts.reverse := by
  ext w
  rw [AFA.mem_accepts, Language.mem_reverse, DFA.mem_accepts]
  exact (evalVec_reverseAFA henc w).2

variable (M)

/-- **DFA to s-AFA for the reversal** [Yu1997, §2.3.5, Theorem 2.14, "only if" part]: if `L` is
accepted by a complete DFA with at most `2^k` states, then the reversal of `L` is accepted by an
s-AFA with `k + 1` states. -/
theorem exists_isSAFA_accepts_eq_reverse [Fintype σ] {k : ℕ} (hk : Fintype.card σ ≤ 2 ^ k) :
    ∃ A : AFA α (Option (Fin k)), A.IsSAFA ∧ A.accepts = M.accepts.reverse := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := σ) (β := Fin k → Bool)
    (by simpa using hk)
  refine ⟨reverseAFA M fun q i => e q i = true, reverseAFA_isSAFA, accepts_reverseAFA ?_⟩
  intro q q' h
  exact e.injective (funext fun i => Bool.eq_iff_iff.mpr (iff_of_eq (congrFun h i)))

/-- **Logarithmic s-AFA for the reversal** [Yu1997, §2.3.5, Corollary 2.1]: the reversal of the
language of an `n`-state DFA is accepted by an s-AFA with `⌈log₂ n⌉ + 1` states. -/
theorem exists_isSAFA_clog [Fintype σ] :
    ∃ A : AFA α (Option (Fin (Nat.clog 2 (Fintype.card σ)))), A.IsSAFA ∧
      A.accepts = M.accepts.reverse :=
  exists_isSAFA_accepts_eq_reverse M (Nat.le_pow_clog one_lt_two _)

end Cslib.ForMathlib.DFA

namespace Cslib.ForMathlib.Language

variable {α : Type u}

/-- **Minimal s-AFA, upper bound** [Yu1997, §4.3, Theorem 4.10]: if the reversal of `L` has state
complexity at most `k`, then `L` is accepted by an s-AFA with `⌈log₂ k⌉ + 1` states. The chapter
also claims the matching lower bound for `k > 1`, but it fails: the one-state s-AFA
`Cslib.Automata.AFA.startsWith a` accepts a language whose reversal has state complexity at least
`2` (`Cslib.Automata.AFA.two_le_stateComplexity_reverse_startsWith`), while `⌈log₂ 2⌉ + 1 = 2`.
What remains true is the lower bound `⌈log₂ k⌉` from Theorem 2.13
(`Cslib.Automata.AFA.stateComplexity_reverse_accepts_le`). -/
theorem exists_isSAFA_clog_of_stateComplexity_reverse_le {L : Language α} {k : ℕ}
    (h : L.reverse.stateComplexity ≤ k) :
    ∃ A : AFA α (Option (Fin (Nat.clog 2 k))), A.IsSAFA ∧ A.accepts = L := by
  classical
  have hle : ENat.card (Set.range L.reverse.leftQuotient) ≤ k :=
    (Language.le_stateComplexity_of_injective (Set.rangeSplitting _) fun q q' hq =>
      Subtype.ext (by simpa only [Function.comp_apply, Set.apply_rangeSplitting] using hq)).trans h
  have : Finite (Set.range L.reverse.leftQuotient) :=
    ENat.card_lt_top.mp (hle.trans_lt (ENat.natCast_lt_top k))
  have := Fintype.ofFinite (Set.range L.reverse.leftQuotient)
  have hcard : Fintype.card (Set.range L.reverse.leftQuotient) ≤ k := by
    rw [ENat.card_eq_coe_fintype_card] at hle
    exact_mod_cast hle
  obtain ⟨A, hA, hAL⟩ := Cslib.ForMathlib.DFA.exists_isSAFA_accepts_eq_reverse L.reverse.toDFA
    (hcard.trans (Nat.le_pow_clog one_lt_two k))
  exact ⟨A, hA, by rw [hAL, Language.accepts_toDFA, Language.reverse_reverse]⟩

end Cslib.ForMathlib.Language

end
