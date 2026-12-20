/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice

/-!
# State Complexity of Regular Languages

Yu [Yu1997, §5.1] defines the *state complexity* of a regular language as the minimal number of
states of a complete DFA accepting it. This module defines it as the number of distinct left
quotients (`Language.stateComplexity`), valued in `ℕ∞` so that nonregular languages have state
complexity `⊤` and the operation bounds need no regularity hypotheses. The two definitions agree:
every DFA accepting `L` has at least `L.stateComplexity` states, and Mathlib's Myhill–Nerode
automaton `L.toDFA` has exactly that many (`stateComplexity_eq_iInf`).

Working with left quotients, the bounds for an operation come from left-quotient identities, with
no product or subset automata to build. For intersection and union, the left quotient of the
result at `x` is the intersection (union) of the operands' left quotients at `x`, which gives the
bound `mn`. An explicit witness family shows that it is tight for all `m, n ≥ 1` over any alphabet
with two distinct letters.

## Main definitions

* `Language.stateComplexity`: the number of distinct left quotients of a language, in `ℕ∞`.

## Main results

* `Language.stateComplexity_eq_iInf`: the state complexity is the least number of states of a
  (complete) DFA accepting the language [Yu1997, §5.1].
* `Language.stateComplexity_lt_top_iff`: a language has finite state complexity if and only if
  it is regular.
* `Language.stateComplexity_compl`: complementation preserves state complexity.
* `Language.stateComplexity_inf_le`, `Language.stateComplexity_sup_le`: intersection and union of
  languages with state complexities `m` and `n` have state complexity at most `mn`.
* `Language.exists_stateComplexity_inf_eq_mul`, `Language.exists_stateComplexity_sup_eq_mul`:
  the bound `mn` is attained for every `m, n ≥ 1` [Yu1997, §5.1, p. 97].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §5.1][Yu1997]
-/

public section

universe u

namespace Language

variable {α : Type u} {L M : Language α}

/-- The *state complexity* of a language: the number of its distinct left quotients, or `⊤` if
there are infinitely many. By `stateComplexity_eq_iInf` this is the least number of states of a
complete DFA accepting the language [Yu1997, §5.1]. -/
noncomputable def stateComplexity (L : Language α) : ℕ∞ :=
  (Set.range L.leftQuotient).encard

theorem stateComplexity_eq_encard (L : Language α) :
    L.stateComplexity = (Set.range L.leftQuotient).encard := by
  rfl

theorem stateComplexity_lt_top_iff : L.stateComplexity < ⊤ ↔ L.IsRegular := by
  rw [stateComplexity, Set.encard_lt_top_iff, isRegular_iff_finite_range_leftQuotient]

theorem one_le_stateComplexity (L : Language α) : 1 ≤ L.stateComplexity :=
  Set.one_le_encard_iff_nonempty.mpr (Set.range_nonempty _)

/-- A DFA accepting `L` has at least `L.stateComplexity` reachable states. -/
theorem stateComplexity_accepts_le_encard_range_eval {σ : Type*} (D : DFA α σ) :
    D.accepts.stateComplexity ≤ (Set.range D.eval).encard := by
  rw [stateComplexity, leftQuotient_accepts, Set.range_comp]
  exact Set.encard_image_le _ _

/-- A DFA accepting `L` has at least `L.stateComplexity` states. -/
theorem stateComplexity_accepts_le_card {σ : Type*} (D : DFA α σ) :
    D.accepts.stateComplexity ≤ ENat.card σ :=
  (stateComplexity_accepts_le_encard_range_eval D).trans Set.encard_le_card

/-- The state complexity of `L` is the least number of states of a complete DFA accepting `L`,
the definition in [Yu1997, §5.1]. The minimum is attained by Mathlib's Myhill–Nerode automaton
`L.toDFA`. -/
theorem stateComplexity_eq_iInf (L : Language α) :
    L.stateComplexity = ⨅ (σ : Type u) (D : DFA α σ) (_ : D.accepts = L), ENat.card σ :=
  le_antisymm (le_iInf₂ fun _ D => le_iInf fun h => h ▸ stateComplexity_accepts_le_card D)
    (iInf₂_le_of_le _ L.toDFA (iInf_le_of_le L.accepts_toDFA le_rfl))

/-- A lower-bound criterion: words with pairwise distinct left quotients witness that many
states. -/
theorem le_stateComplexity_of_injective {ι : Type*} (f : ι → List α)
    (hf : Function.Injective (L.leftQuotient ∘ f)) : ENat.card ι ≤ L.stateComplexity := by
  rw [stateComplexity, ← hf.encard_range, Set.range_comp]
  exact Set.encard_le_encard (Set.image_subset_range _ _)

/-- An upper-bound criterion: if every left quotient of `L` is one of the languages `g i`, then
`L` has at most as many states as there are indices. -/
theorem stateComplexity_le_of_forall_exists {ι : Type*} (g : ι → Language α)
    (hg : ∀ x, ∃ i, L.leftQuotient x = g i) : L.stateComplexity ≤ ENat.card ι := by
  calc L.stateComplexity ≤ (Set.range g).encard :=
        Set.encard_le_encard fun _ ⟨x, hx⟩ => hx ▸ (hg x).imp fun _ h => h.symm
    _ ≤ ENat.card ι := by
        simpa [Set.image_univ] using (Set.encard_image_le g Set.univ).trans (Set.encard_univ ι).le

/-- The empty language has state complexity `1`. -/
@[simp]
theorem stateComplexity_zero : (0 : Language α).stateComplexity = 1 :=
  le_antisymm (by
    simpa using stateComplexity_le_of_forall_exists (L := 0) (fun _ : Unit => (0 : Language α))
      fun _ => ⟨(), rfl⟩)
    (one_le_stateComplexity _)

/-- The language of all words has state complexity `1`. -/
@[simp]
theorem stateComplexity_top : (⊤ : Language α).stateComplexity = 1 :=
  le_antisymm (by
    simpa using stateComplexity_le_of_forall_exists (L := ⊤) (fun _ : Unit => (⊤ : Language α))
      fun _ => ⟨(), rfl⟩)
    (one_le_stateComplexity _)

@[simp] theorem leftQuotient_compl (x : List α) : Lᶜ.leftQuotient x = (L.leftQuotient x)ᶜ :=
  rfl

@[simp] theorem leftQuotient_inf (x : List α) :
    (L ⊓ M).leftQuotient x = L.leftQuotient x ⊓ M.leftQuotient x :=
  rfl

@[simp] theorem leftQuotient_sup (x : List α) :
    (L ⊔ M).leftQuotient x = L.leftQuotient x ⊔ M.leftQuotient x :=
  rfl

@[simp] theorem stateComplexity_compl (L : Language α) :
    Lᶜ.stateComplexity = L.stateComplexity := by
  rw [stateComplexity, stateComplexity,
    show Set.range Lᶜ.leftQuotient = compl '' Set.range L.leftQuotient from
      Set.range_comp compl L.leftQuotient,
    compl_injective.injOn.encard_image]

/-- If the left quotients of `N` are pointwise combinations of those of `L` and `M`, then `N` has
at most `L.stateComplexity * M.stateComplexity` left quotients. -/
theorem stateComplexity_le_mul_of_leftQuotient_eq {N : Language α}
    (f : Language α → Language α → Language α)
    (h : ∀ x, N.leftQuotient x = f (L.leftQuotient x) (M.leftQuotient x)) :
    N.stateComplexity ≤ L.stateComplexity * M.stateComplexity := by
  have hN : Set.range N.leftQuotient =
      (fun p => f p.1 p.2) '' Set.range fun x => (L.leftQuotient x, M.leftQuotient x) :=
    (congrArg Set.range (funext h)).trans
      (Set.range_comp (fun p : Language α × Language α => f p.1 p.2)
        fun x => (L.leftQuotient x, M.leftQuotient x))
  rw [stateComplexity, stateComplexity, stateComplexity, hN, ← Set.encard_prod]
  exact (Set.encard_image_le _ _).trans
    (Set.encard_le_encard fun _ ⟨x, hx⟩ => hx ▸ ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩)

/-- The intersection of languages with state complexities `m` and `n` has state complexity at most
`mn` [Yu1997, §5.1, p. 97]. -/
theorem stateComplexity_inf_le (L M : Language α) :
    (L ⊓ M).stateComplexity ≤ L.stateComplexity * M.stateComplexity :=
  stateComplexity_le_mul_of_leftQuotient_eq (· ⊓ ·) leftQuotient_inf

/-- The union of languages with state complexities `m` and `n` has state complexity at most `mn`
[Yu1997, §5.1, p. 97]. Mathlib also writes the union of languages as `L + M`. -/
theorem stateComplexity_sup_le (L M : Language α) :
    (L ⊔ M).stateComplexity ≤ L.stateComplexity * M.stateComplexity :=
  stateComplexity_le_mul_of_leftQuotient_eq (· ⊔ ·) leftQuotient_sup

/-! ### Tightness of the intersection and union bounds -/

section Witness

variable [DecidableEq α]

/-- The words in which the number of occurrences of `a` is divisible by `m`. -/
private def countDvd (a : α) (m : ℕ) : Language α :=
  {w | w.count a % m = 0}

private theorem mem_leftQuotient_countDvd {a : α} {m : ℕ} {x y : List α} :
    y ∈ (countDvd a m).leftQuotient x ↔ (x.count a + y.count a) % m = 0 := by
  change (x ++ y).count a % m = 0 ↔ _
  rw [List.count_append]

private theorem leftQuotient_countDvd_eq {a : α} {m : ℕ} {x x' : List α}
    (h : x.count a % m = x'.count a % m) :
    (countDvd a m).leftQuotient x = (countDvd a m).leftQuotient x' := by
  ext y
  simp only [mem_leftQuotient_countDvd, Nat.add_mod (x.count a), Nat.add_mod (x'.count a), h]

/-- The witness `countDvd a m` has at most `m` left quotients. -/
private theorem stateComplexity_countDvd_le (a : α) {m : ℕ} (hm : 0 < m) :
    (countDvd a m).stateComplexity ≤ m := by
  simpa using stateComplexity_le_of_forall_exists (L := countDvd a m)
    (fun i : Fin m => (countDvd a m).leftQuotient (List.replicate i a)) fun x =>
      ⟨⟨x.count a % m, Nat.mod_lt _ hm⟩, leftQuotient_countDvd_eq (by simp)⟩

/-- Appending `a^(m - i)` to `a^i'` with `i, i' < m` reaches a multiple of `m` only if `i' = i`. -/
private theorem eq_of_add_sub_mod_eq_zero {m i i' : ℕ} (hi : i < m) (hi' : i' < m)
    (h : (i' + (m - i)) % m = 0) : i' = i := by
  have hmod : i' % m = i % m := by
    have : (i' + (m - i)) % m = (i + (m - i)) % m := by
      simp [h, Nat.add_sub_of_le hi.le]
    exact Nat.ModEq.add_right_cancel' (m - i) this
  rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hi] at hmod

/-- Words `aⁱbʲ` with `i < m` and `j < n` have pairwise distinct left quotients with respect to
`countDvd a m ⊓ countDvd b n`. -/
private theorem le_stateComplexity_countDvd_inf {a b : α} (hab : a ≠ b) (m n : ℕ) :
    (m * n : ℕ∞) ≤ (countDvd a m ⊓ countDvd b n).stateComplexity := by
  have key : Function.Injective ((countDvd a m ⊓ countDvd b n).leftQuotient ∘
      fun p : Fin m × Fin n => List.replicate p.1 a ++ List.replicate p.2 b) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h := iff_of_eq (congrArg (List.replicate (m - i) a ++ List.replicate (n - j) b ∈ ·) h)
    simp only [Function.comp_apply, leftQuotient_inf, mem_inf, mem_leftQuotient_countDvd,
      List.count_append, List.count_replicate, hab, hab.symm, beq_self_eq_true, beq_iff_eq,
      ↓reduceIte, add_zero, zero_add] at h
    obtain ⟨h₁, h₂⟩ := h.mp ⟨by simp [Nat.add_sub_of_le i.isLt.le],
      by simp [Nat.add_sub_of_le j.isLt.le]⟩
    exact Prod.ext (Fin.ext (eq_of_add_sub_mod_eq_zero i.isLt i'.isLt h₁).symm)
      (Fin.ext (eq_of_add_sub_mod_eq_zero j.isLt j'.isLt h₂).symm)
  simpa using le_stateComplexity_of_injective _ key

/-- Lower bound for a single witness, from the pair bound with a trivial second component. -/
private theorem le_stateComplexity_countDvd {a b : α} (hab : a ≠ b) (m : ℕ) :
    (m : ℕ∞) ≤ (countDvd a m).stateComplexity := by
  have h := (le_stateComplexity_countDvd_inf hab m 1).trans (stateComplexity_inf_le _ _)
  simpa using h.trans (mul_le_mul' le_rfl (stateComplexity_countDvd_le b one_pos))

end Witness

/-- The intersection bound `mn` is tight [Yu1997, §5.1, p. 97]: over any alphabet with two
distinct letters, for all `m, n ≥ 1` there are languages of state complexities `m` and `n` whose
intersection has state complexity `mn`. -/
theorem exists_stateComplexity_inf_eq_mul {a b : α} (hab : a ≠ b) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ∃ L M : Language α, L.stateComplexity = m ∧ M.stateComplexity = n ∧
      (L ⊓ M).stateComplexity = m * n := by
  classical
  exact ⟨countDvd a m, countDvd b n,
    (stateComplexity_countDvd_le a hm).antisymm (le_stateComplexity_countDvd hab m),
    (stateComplexity_countDvd_le b hn).antisymm (le_stateComplexity_countDvd hab.symm n),
    le_antisymm ((stateComplexity_inf_le _ _).trans
        (mul_le_mul' (stateComplexity_countDvd_le a hm) (stateComplexity_countDvd_le b hn)))
      (le_stateComplexity_countDvd_inf hab m n)⟩

/-- The union bound `mn` is tight [Yu1997, §5.1, p. 97]: over any alphabet with two distinct
letters, for all `m, n ≥ 1` there are languages of state complexities `m` and `n` whose union has
state complexity `mn`. -/
theorem exists_stateComplexity_sup_eq_mul {a b : α} (hab : a ≠ b) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ∃ L M : Language α, L.stateComplexity = m ∧ M.stateComplexity = n ∧
      (L ⊔ M).stateComplexity = m * n := by
  obtain ⟨L, M, hL, hM, hLM⟩ := exists_stateComplexity_inf_eq_mul hab hm hn
  exact ⟨Lᶜ, Mᶜ, by simpa, by simpa, by rw [← compl_inf, stateComplexity_compl, hLM]⟩


end Language
