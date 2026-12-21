/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LineProof
public import CslibFrontier.Logics.Propositional.Resolution
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Resolution proofs

Derivability by resolution (`Cslib.Logic.PL.CNF.Derives`) records only that a clause can be
derived. Proof complexity measures derivations, so this file gives them their usual line-based
form: a *resolution proof* from a formula `φ` is a sequence of clauses, each of which is a clause of
`φ` or the resolvent (`Cslib.Logic.PL.Clause.resolvent`) of two earlier clauses on a variable
occurring positively in the first and negatively in the second (`Cslib.Logic.PL.CNF.IsProof`).
Proofs are listed from their last line to their first, so that a proof grows by adding a line in
front. A clause is derivable exactly when it is a line of some proof
(`Cslib.Logic.PL.CNF.derives_iff_exists_isProof`).

A *refutation* is a proof with the empty clause among its lines. Its *size* is its number of lines,
and its *width* the largest width of a line, where the width of a clause
(`Cslib.Logic.PL.Clause.width`) is its number of distinct literals [Ben-Sasson and Wigderson]
[BenSassonWigderson2001]. Clauses are lists, so a line may repeat a literal; repetitions do not
count towards its width.

Fixing a variable transforms proofs in both directions:

* a proof from `φ` becomes a proof from the restricted formula `φ.restrict v b`
  (`Cslib.Logic.PL.CNF.IsProof.restrict`). It has at most as many lines; every line of the original
  proof that `v = b` does not satisfy is replaced by a line with a subset of its literals, and a
  line of the new proof is wider than any given bound only if the line it replaces is;
* a proof from `φ.restrict v b` lifts to a proof from `φ` (`Cslib.Logic.PL.CNF.IsProof.lift`) whose
  lines contain the lines they lift and, besides their literals, at most the literal of `v` that
  `b` falsifies. This is `Cslib.Logic.PL.CNF.Derives.exists_of_restrict` for proofs, keeping
  track of the lines.

Proofs also compose: a proof from `ψ` replays on top of a proof from `φ` among whose lines are the
clauses of `ψ` (`Cslib.Logic.PL.CNF.IsProof.comp`).

## Main definitions

* `Cslib.Logic.PL.Clause.width`: the number of distinct literals of a clause.
* `Cslib.Logic.PL.CNF.IsProof`, `Cslib.Logic.PL.CNF.resolutionRules`: resolution proofs and
  inference rules.
* `Cslib.Logic.PL.CNF.RefutableInSize`, `Cslib.Logic.PL.CNF.RefutableInWidth`: refutability by a
  refutation with a bounded number of lines, or with lines of bounded width.
* `Cslib.Logic.PL.CNF.restrictBy`: restricting a formula by a partial assignment.
* `Cslib.Logic.PL.CNF.resolveOn`: the resolvent of two clauses oriented by a literal of the first.

## Main results

* `Cslib.Logic.PL.CNF.isProof_iff_lineProof`: resolution proofs as `Cslib.Logic.PL.LineProof`
  derivations.
* `Cslib.Logic.PL.CNF.derives_iff_exists_isProof`: derivable clauses are the lines of proofs.
* `Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable`: resolution refutes exactly the
  unsatisfiable formulas.
* `Cslib.Logic.PL.CNF.IsProof.restrict`, `Cslib.Logic.PL.CNF.IsProof.lift`,
  `Cslib.Logic.PL.CNF.IsProof.restrictBy`: restricting and lifting proofs along a fixed variable or
  a partial assignment.
* `Cslib.Logic.PL.CNF.IsProof.comp`: composing proofs.
* `Cslib.Logic.PL.CNF.IsProof.exists_chain`: unfolding a start/step/stop extension-variable chain
  in at most `2 * n + 3` lines and width `max 3 n`.
* `Cslib.Logic.PL.CNF.RefutableInSize.relabel`, `Cslib.Logic.PL.CNF.RefutableInWidth.relabel`:
  forward size and width refutation bounds along arbitrary variable maps.
* `Cslib.Logic.PL.Clause.width_relabel`, `Cslib.Logic.PL.CNF.IsProof.relabel`,
  `Cslib.Logic.PL.CNF.RefutableInSize.of_relabel`: exact width, exact proof transport, and reverse
  size transport along injective variable maps.
* `Cslib.Logic.PL.CNF.not_refutableInWidth_of_eval`: an assignment satisfying every clause of width
  at most `w` rules out width-`w` refutations.
* `Cslib.Logic.PL.CNF.IsProof.width_le`: the lines of a proof from `φ` have width at most twice
  the number of variables of `φ`.
* `Cslib.Logic.PL.CNF.IsProof.exists_subproof_width_le_add_length`: backwards reachability pruning
  of a resolution derivation to a subproof whose clause widths are bounded by target width plus
  subproof length minus one.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][Robinson1965]
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Width -/

/-- The **width** of a clause: its number of distinct literals. -/
def Clause.width (c : Clause V) : ℕ := c.toFinset.card

/-- The empty clause has width `0`. -/
@[simp] theorem Clause.width_nil : Clause.width ([] : Clause V) = 0 := rfl

/-- A clause whose literals occur in another clause is at most as wide. -/
theorem Clause.width_le_width {c d : Clause V} (h : ∀ l ∈ c, l ∈ d) : c.width ≤ d.width :=
  Finset.card_le_card fun l hl => List.mem_toFinset.2 (h l (List.mem_toFinset.1 hl))

/-- A clause whose literals occur in another clause, apart from the literal `x`, is at most one
wider. -/
theorem Clause.width_le_width_add_one {c d : Clause V} {x : Literal V}
    (h : ∀ l ∈ c, l ∈ d ∨ l = x) : c.width ≤ d.width + 1 :=
  (Finset.card_le_card (t := insert x d.toFinset) fun l hl =>
    (h l (List.mem_toFinset.1 hl)).elim (Finset.mem_insert_of_mem ∘ List.mem_toFinset.2)
      (· ▸ Finset.mem_insert_self _ _)).trans (Finset.card_insert_le _ _)

/-- A clause of width zero is empty. -/
theorem Clause.eq_nil_of_width_eq_zero {c : Clause V} (h : c.width = 0) : c = [] := by
  rwa [Clause.width, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at h

/-- Relabelling a clause along an injective map preserves its width. -/
theorem Clause.width_relabel {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (c : Clause V) : (c.relabel f).width = c.width := by
  simp only [Clause.width, Clause.relabel, List.toFinset_map,
    Finset.card_image_of_injective _ (hf.prodMap Function.injective_id)]

/-! ### Proofs -/

/-- A **resolution proof** from `φ`, listed from its last line to its first: every line is a
clause of `φ`, or the resolvent of two lines below it on a variable occurring positively in the
first and negatively in the second. -/
inductive CNF.IsProof (φ : CNF V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : CNF.IsProof φ []
  /-- A clause of `φ` is a new line. -/
  | mem {ls : List (Clause V)} {c : Clause V} (h : CNF.IsProof φ ls) (hc : c ∈ φ) :
      CNF.IsProof φ (c :: ls)
  /-- The resolvent of two lines, on a variable occurring positively in the first and negatively in
  the second, is a new line. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V) (h : CNF.IsProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      CNF.IsProof φ (c₁.resolvent c₂ v :: ls)

/-- `φ` has a resolution refutation with at most `s` lines. -/
def CNF.RefutableInSize (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-- `φ` has a resolution refutation all of whose lines have width at most `w`. -/
def CNF.RefutableInWidth (φ : CNF V) (w : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ∀ c ∈ ls, c.width ≤ w

namespace CNF

variable {φ ψ : CNF V} {ls ls' : List (Clause V)} {c : Clause V}

/-- The inference rules of propositional resolution: from `c₁` containing `(v, true)` and `c₂`
containing `(v, false)`, infer `c₁.resolvent c₂ v`. -/
def resolutionRules (V : Type*) [DecidableEq V] : Set (LineRule (Clause V)) :=
  {r | ∃ c₁ c₂ v, (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧ r = ⟨[c₁, c₂], c₁.resolvent c₂ v⟩}

/-- Every resolution rule has two premises. -/
theorem resolutionRules_premises_length_le {r : LineRule (Clause V)}
    (hr : r ∈ resolutionRules V) : r.premises.length ≤ 2 := by
  obtain ⟨_, _, _, -, -, rfl⟩ := hr
  simp

/-- Every resolution rule preserves clause satisfaction. -/
theorem resolutionRules_sound {r : LineRule (Clause V)} (hr : r ∈ resolutionRules V)
    {σ : V → Bool} (hp : ∀ c ∈ r.premises, c.eval σ = true) : r.concl.eval σ = true := by
  obtain ⟨c₁, c₂, v, -, -, rfl⟩ := hr
  exact Clause.eval_resolvent v (hp c₁ (by simp)) (hp c₂ (by simp))

/-- Every resolution rule preserves any variable-support predicate. -/
theorem resolutionRules_fst_mem {r : LineRule (Clause V)} (hr : r ∈ resolutionRules V)
    {P : V → Prop} (hp : ∀ c ∈ r.premises, ∀ l ∈ c, P l.1) {l : Literal V}
    (hl : l ∈ r.concl) : P l.1 :=
  let ⟨_, _, _, _, _, h⟩ := hr
  (Clause.mem_resolvent.1 (h ▸ hl)).elim (fun h₁ => hp _ (h ▸ .head _) _ h₁.1)
    fun h₂ => hp _ (h ▸ .tail _ (.head _)) _ h₂.1

/-- A binary resolution inference step in any `LineProof` system extending `resolutionRules V`. -/
theorem lineProof_resolvent {R : Set (LineRule (Clause V))} {H : Set (Clause V)}
    (hsub : resolutionRules V ⊆ R) (h : LineProof R H ls) (v : V) {c₁ c₂ : Clause V}
    (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    LineProof R H (c₁.resolvent c₂ v :: ls) :=
  h.step (hsub ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩) fun
    | _, .head _ => h₁
    | _, .tail _ (.head _) => h₂

/-- **Resolution proofs as `LineProof` derivations.** -/
theorem isProof_iff_lineProof : φ.IsProof ls ↔ LineProof (resolutionRules V) {c | c ∈ φ} ls :=
  ⟨fun h => by
    induction h with
    | nil => exact .nil
    | mem _ hc ih => exact ih.hyp hc
    | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact lineProof_resolvent Set.Subset.rfl ih v h₁ h₂ hv₁ hv₂,
   fun h => by
    induction h with
    | nil => exact .nil
    | hyp _ hc ih => exact ih.mem hc
    | step _ hr hp ih =>
      obtain ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ := hr
      exact ih.resolvent v (hp c₁ (.head _)) (hp c₂ (.tail _ (.head _))) hv₁ hv₂⟩

namespace IsProof

/-- Every line of a proof is derivable. -/
theorem derives (h : φ.IsProof ls) (hc : c ∈ ls) : φ.Derives c := by
  induction h generalizing c with
  | nil => cases hc
  | mem _ hc' ih => exact (List.mem_cons.1 hc).elim (· ▸ .mem hc') ih
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    exact (List.mem_cons.1 hc).elim (· ▸ .resolvent v (ih h₁) (ih h₂) hv₁ hv₂) ih

/-- A proof placed above another proof from the same formula gives a proof. -/
theorem append (h : φ.IsProof ls) (h' : φ.IsProof ls') : φ.IsProof (ls ++ ls') :=
  isProof_iff_lineProof.2 ((isProof_iff_lineProof.1 h).append (isProof_iff_lineProof.1 h'))

/-- Proofs survive adding clauses to the formula. -/
theorem mono (h : φ.IsProof ls) (hφψ : φ ⊆ ψ) : ψ.IsProof ls :=
  isProof_iff_lineProof.2 ((isProof_iff_lineProof.1 h).mono_hyp fun _ hc => hφψ hc)

/-- Clauses of a formula, listed in any order, form a proof from it. -/
theorem of_forall_mem {es : List (Clause V)} (hes : ∀ e ∈ es, e ∈ φ) : φ.IsProof es := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact (ih fun _ hx => hes _ (.tail _ hx)).mem (hes e (.head _))

/-- Truncate any resolution proof containing `c` so that `c` is its last (head) line, without
increasing length. -/
theorem exists_cons_of_mem (h : φ.IsProof ls) (hc : c ∈ ls) :
    ∃ ls', φ.IsProof (c :: ls') ∧ ls'.length + 1 ≤ ls.length := by
  induction ls with
  | nil => cases hc
  | cons a ls₀ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨ls₀, h, le_rfl⟩
    · obtain ⟨ls', hp, hl⟩ := ih (by cases h <;> assumption) hc
      exact ⟨ls', hp, Nat.le_succ_of_le hl⟩

/-- Every line `k` of the forward reversal `ls.reverse` of a resolution proof `φ.IsProof ls` is
either an input clause of `φ` or the resolvent of two strictly earlier lines `a, b < k`. -/
theorem forward_step (h : φ.IsProof ls) :
    ∀ k (hk : k < ls.reverse.length),
      ls.reverse[k] ∈ φ ∨
      ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : V),
        (v, true) ∈ ls.reverse[a]'(ha.trans hk) ∧
        (v, false) ∈ ls.reverse[b]'(hb.trans hk) ∧
        ls.reverse[k] = (ls.reverse[a]'(ha.trans hk)).resolvent
          (ls.reverse[b]'(hb.trans hk)) v := by
  intro k hk
  induction ls generalizing k with
  | nil => cases hk
  | cons d ls₀ ih =>
    simp only [List.reverse_cons] at hk ⊢
    by_cases hlt : k < ls₀.reverse.length
    · refine (ih (by cases h <;> assumption) k hlt).imp
        (by simpa only [List.getElem_append_left hlt] using ·)
        fun ⟨a, b, ha, hb, v, h⟩ => ⟨a, b, ha, hb, v, ?_⟩
      simpa only [List.getElem_append_left hlt, List.getElem_append_left (ha.trans hlt),
        List.getElem_append_left (hb.trans hlt)] using h
    · obtain rfl : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      cases h with
      | mem _ hc => exact .inl (by simp [hc])
      | resolvent v _ h₁ h₂ hv₁ hv₂ =>
        obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
        obtain ⟨b, hb, hb_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
        exact .inr ⟨a, b, ha, hb, v, by
          simp [List.getElem_append_left ha, List.getElem_append_left hb, ha_eq, hb_eq, hv₁, hv₂]⟩

/-- The lines of a proof only mention variables of the formula. -/
theorem fst_mem_vars (h : φ.IsProof ls) (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ φ.vars :=
  (isProof_iff_lineProof.1 h).holds (Sem := fun d => ∀ x ∈ d, x.1 ∈ φ.vars)
    (fun d hd x hx => CNF.mem_vars.2 ⟨d, hd, x.2, hx⟩)
    (fun _ hr hp' _ hx => resolutionRules_fst_mem hr hp' hx) c hc l hl

/-- A line of a proof from `φ` is at most twice as wide as `φ` has variables. -/
theorem width_le (h : φ.IsProof ls) (hc : c ∈ ls) : c.width ≤ 2 * φ.vars.toFinset.card :=
  (Finset.card_le_card (t := φ.vars.toFinset.image (·, true) ∪ φ.vars.toFinset.image (·, false))
    fun ⟨_, b⟩ hl => by
      have hv := List.mem_toFinset.2 (h.fst_mem_vars hc (List.mem_toFinset.1 hl))
      cases b <;> simpa using hv).trans <|
    (Finset.card_union_le _ _).trans <|
      Nat.two_mul _ ▸ Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Every derivable clause `c ∈ ls` in a resolution proof has a subproof `ms` (a sublist of `ls`,
hence of length at most `ls.length`) in which every clause has distinct-literal width at most
`c.width + ms.length - 1`. -/
theorem exists_subproof_width_le_add_length (h : φ.IsProof ls) (hc : c ∈ ls) :
    ∃ ms : List (Clause V), φ.IsProof ms ∧ ms.Sublist ls ∧ c ∈ ms ∧
      ∀ d ∈ ms, d.width + 1 ≤ c.width + ms.length := by
  suffices ∀ {ls}, φ.IsProof ls → ∀ (S : Finset (Clause V)) (M : ℕ),
      (∀ x ∈ S, x ∈ ls) → (∀ x ∈ S, x.width ≤ M) →
      ∃ ms : List (Clause V), φ.IsProof ms ∧ ms.Sublist ls ∧ (∀ x ∈ S, x ∈ ms) ∧
        ∀ y ∈ ms, y.width + 1 ≤ M + ms.length by
    obtain ⟨ms, hms, hsub, hmem, hw⟩ := this h {c} c.width (by simpa) (by simp)
    exact ⟨ms, hms, hsub, hmem c (Finset.mem_singleton_self c), hw⟩
  intro ls'
  induction ls' with
  | nil =>
    exact fun _ _ _ hS _ =>
      ⟨[], .nil, .slnil, fun _ hx => (List.not_mem_nil (hS _ hx)).elim, by simp⟩
  | cons d ls₀ ih =>
    intro h S M hS hM
    by_cases hd : d ∈ S
    · obtain ⟨hp, P, hP, hrule⟩ : φ.IsProof ls₀ ∧ ∃ P : Finset (Clause V),
          (∀ x ∈ P, x ∈ ls₀ ∧ x.width ≤ d.width + 1) ∧
          ∀ ms, φ.IsProof ms → (∀ x ∈ P, x ∈ ms) → φ.IsProof (d :: ms) := by
        cases h with
        | mem hp hc => exact ⟨hp, ∅, by simp, fun _ hms _ => hms.mem hc⟩
        | resolvent v hp h₁ h₂ hv₁ hv₂ =>
          exact ⟨hp, {_, _}, fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact ⟨h₁, Clause.width_le_width_add_one (x := (v, true)) fun l hl =>
                (em _).symm.imp_left fun hne => Clause.mem_resolvent.2 (.inl ⟨hl, hne⟩)⟩
            · exact ⟨Finset.mem_singleton.1 hx ▸ h₂,
                Finset.mem_singleton.1 hx ▸ Clause.width_le_width_add_one (x := (v, false))
                  fun _ hl => (em _).symm.imp_left fun h => Clause.mem_resolvent.2 (.inr ⟨hl, h⟩)⟩,
            fun _ hms hm => hms.resolvent v (hm _ (by simp)) (hm _ (by simp)) hv₁ hv₂⟩
      obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih hp (P ∪ S.erase d) (M + 1)
        (fun x hx => (Finset.mem_union.1 hx).elim (fun h => (hP x h).1) fun h =>
          (List.mem_cons.1 (hS x (Finset.mem_of_mem_erase h))).resolve_left
            (Finset.ne_of_mem_erase h))
        (fun x hx => (Finset.mem_union.1 hx).elim
          (fun h => (hP x h).2.trans (Nat.succ_le_succ (hM d hd)))
          fun h => (hM x (Finset.mem_of_mem_erase h)).trans (Nat.le_succ _))
      exact ⟨d :: ms, hrule ms hms fun x hx => hmem x (Finset.mem_union_left _ hx),
        hsub.cons_cons d, fun x hx => (eq_or_ne x d).elim (· ▸ .head _) fun hne =>
          .tail _ (hmem x (by simp [hne, hx])),
        List.forall_mem_cons.2 ⟨Nat.succ_le_succ ((hM d hd).trans (Nat.le_add_right _ _)),
          fun y hy => Nat.add_right_comm M 1 ms.length ▸ hw y hy⟩⟩
    · obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih (by cases h <;> assumption) S M
        (fun x hx => (List.mem_cons.1 (hS x hx)).resolve_left fun e => hd (e ▸ hx)) hM
      exact ⟨ms, hms, hsub.cons d, hmem, hw⟩

end IsProof

/-- The resolvent on the variable of `l` of a clause `d₀`, meant to contain `l`, and a clause `d₁`,
meant to contain its negation: the premise with the positive literal is taken first. -/
def resolveOn (l : Literal V) (d₀ d₁ : Clause V) : Clause V :=
  if l.2 then d₀.resolvent d₁ l.1 else d₁.resolvent d₀ l.1

/-- The literals of `resolveOn l d₀ d₁` are those of `d₀` other than `l` and those of `d₁` other
than the negation of `l`. -/
theorem mem_resolveOn {l m : Literal V} {d₀ d₁ : Clause V} :
    m ∈ resolveOn l d₀ d₁ ↔ (m ∈ d₀ ∧ m ≠ l) ∨ (m ∈ d₁ ∧ m ≠ l.negate) := by
  obtain ⟨v, _ | _⟩ := l
  · exact Clause.mem_resolvent.trans Or.comm
  · exact Clause.mem_resolvent

/-- Resolving a line containing `l` with a line containing its negation adds a line to a proof. -/
theorem IsProof.resolveOn (h : φ.IsProof ls) {l : Literal V} {d₀ d₁ : Clause V} (h₀ : d₀ ∈ ls)
    (h₁ : d₁ ∈ ls) (hl₀ : l ∈ d₀) (hl₁ : l.negate ∈ d₁) :
    φ.IsProof (CNF.resolveOn l d₀ d₁ :: ls) := by
  obtain ⟨v, _ | _⟩ := l
  · exact h.resolvent v h₁ h₀ hl₁ hl₀
  · exact h.resolvent v h₀ h₁ hl₀ hl₁

/-- A derivable clause is a line of some proof. -/
theorem Derives.exists_isProof (h : φ.Derives c) : ∃ ls, φ.IsProof ls ∧ c ∈ ls := by
  induction h with
  | mem hc => exact ⟨[_], IsProof.nil.mem hc, List.mem_singleton_self _⟩
  | resolvent v _ _ hv₁ hv₂ ih₁ ih₂ =>
    obtain ⟨ls₁, h₁, hc₁⟩ := ih₁
    obtain ⟨ls₂, h₂, hc₂⟩ := ih₂
    exact ⟨_, (h₁.append h₂).resolvent v (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂) hv₁ hv₂, List.mem_cons_self⟩

/-- **Derivable clauses are the lines of proofs.** -/
theorem derives_iff_exists_isProof : φ.Derives c ↔ ∃ ls, φ.IsProof ls ∧ c ∈ ls :=
  ⟨Derives.exists_isProof, fun ⟨_, h, hc⟩ => h.derives hc⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, by refutations of some size. -/
theorem exists_refutableInSize_iff_not_satisfiable :
    (∃ s, φ.RefutableInSize s) ↔ ¬ φ.Satisfiable := by
  rw [← derives_nil_iff_not_satisfiable, derives_iff_exists_isProof]
  exact ⟨fun ⟨_, ls, h, hnil, _⟩ => ⟨ls, h, hnil⟩, fun ⟨ls, h, hnil⟩ => ⟨_, ls, h, hnil, le_rfl⟩⟩

/-- A refutation within some width is a refutation of some size. -/
theorem RefutableInWidth.exists_refutableInSize {w : ℕ} (h : φ.RefutableInWidth w) :
    ∃ s, φ.RefutableInSize s :=
  let ⟨ls, h, hnil, _⟩ := h
  ⟨_, ls, h, hnil, le_rfl⟩

/-- `RefutableInSize` is monotone in the size bound. -/
theorem RefutableInSize.mono {s t : ℕ} (h : φ.RefutableInSize s) (hst : s ≤ t) :
    φ.RefutableInSize t :=
  let ⟨ls, h, hnil, hlen⟩ := h
  ⟨ls, h, hnil, hlen.trans hst⟩

/-- `RefutableInWidth` is monotone in the width bound. -/
theorem RefutableInWidth.mono {w w' : ℕ} (h : φ.RefutableInWidth w) (hww' : w ≤ w') :
    φ.RefutableInWidth w' :=
  let ⟨ls, h, hnil, hw⟩ := h
  ⟨ls, h, hnil, fun c hc => (hw c hc).trans hww'⟩

/-- An assignment satisfying every clause of `φ` of width at most `w` rules out refutations of
width `w`. -/
theorem not_refutableInWidth_of_eval {w : ℕ} {σ : V → Bool}
    (hσ : ∀ c ∈ φ, c.width ≤ w → c.eval σ = true) : ¬ φ.RefutableInWidth w := by
  rintro ⟨ls, hp, hnil, hw⟩
  have hholds := (isProof_iff_lineProof.1 hp).restrict.holds
    (Sem := fun c => c.eval σ = true)
    (fun c ⟨hcφ, hcls⟩ => hσ c hcφ (hw c hcls))
    (fun r hr hp' => resolutionRules_sound hr hp')
  simpa using hholds [] hnil

/-- Along a map `f` injective on the variables of `φ`, relabelling every line of a proof from `φ`
yields a proof from `φ.relabel f`. -/
theorem IsProof.relabel_of_injOn {W : Type*} [DecidableEq W] {f : V → W}
    (hf : ∀ u ∈ φ.vars, ∀ v ∈ φ.vars, f u = f v → u = v) (h : φ.IsProof ls) :
    (φ.relabel f).IsProof (ls.map (Clause.relabel f)) := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem (List.mem_map_of_mem hc)
  | resolvent v hprev h₁ h₂ hv₁ hv₂ ih =>
    rw [List.map_cons, Clause.relabel_resolvent_of_injOn
      (fun _ hl hne heq => hne (hf _ (hprev.fst_mem_vars h₁ hl) v (hprev.fst_mem_vars h₁ hv₁) heq))
      (fun _ hl hne heq => hne (hf _ (hprev.fst_mem_vars h₂ hl) v (hprev.fst_mem_vars h₁ hv₁) heq))]
    exact ih.resolvent (f v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (Clause.mem_relabel_iff.2 ⟨v, hv₁, rfl⟩) (Clause.mem_relabel_iff.2 ⟨v, hv₂, rfl⟩)

/-- Along an injective map `f`, relabelling every line of a proof from `φ` yields a proof from
`φ.relabel f`. -/
theorem IsProof.relabel {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (h : φ.IsProof ls) : (φ.relabel f).IsProof (ls.map (Clause.relabel f)) :=
  h.relabel_of_injOn fun _ _ _ _ h => hf h

/-- Along an arbitrary map `f`, a proof from `φ` maps to a proof from `φ.relabel f` of at most as
many lines whose clauses are subclauses of relabelled lines of `ls`, covering every line of `ls`. -/
private theorem IsProof.exists_relabel_subclause {W : Type*} [DecidableEq W] (f : V → W)
    (h : φ.IsProof ls) :
    ∃ ls' : List (Clause W), (φ.relabel f).IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c.relabel f) ∧
      ∀ c' ∈ ls', ∃ c ∈ ls, ∀ l ∈ c', l ∈ c.relabel f := by
  induction ls with
  | nil => exact ⟨[], .nil, le_rfl, by simp, by simp⟩
  | cons c ls₀ ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih (by cases h <;> assumption)
    suffices (∃ c' ∈ ls', ∀ l ∈ c', l ∈ c.relabel f) ∨
        ∃ c', (φ.relabel f).IsProof (c' :: ls') ∧ ∀ l ∈ c', l ∈ c.relabel f by
      rcases this with ⟨c', hc', hsub⟩ | ⟨c', hc', hsub⟩
      · exact ⟨ls', h', hlen.trans (Nat.le_succ _), List.forall_mem_cons.2 ⟨⟨c', hc', hsub⟩, hup⟩,
          fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩
      · exact ⟨c' :: ls', hc', Nat.succ_le_succ hlen,
          List.forall_mem_cons.2 ⟨⟨c', .head _, hsub⟩,
            fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
          List.forall_mem_cons.2 ⟨⟨c, .head _, hsub⟩,
            fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩
    cases h with
    | mem _ hc => exact .inr ⟨c.relabel f, h'.mem (List.mem_map_of_mem hc), fun _ => id⟩
    | @resolvent _ c₁ c₂ v hp h₁ h₂ _ _ =>
      obtain ⟨c₁', hc₁', hsub₁⟩ := hup c₁ h₁
      obtain ⟨c₂', hc₂', hsub₂⟩ := hup c₂ h₂
      have lift {d' : Clause W}
          (hd : ∀ l ∈ d', l ∈ (c₁.relabel f).resolvent (c₂.relabel f) (f v)) :
          ∀ l ∈ d', l ∈ (c₁.resolvent c₂ v).relabel f := fun ⟨_, _⟩ hl => by
        clear hp h' ih
        grind [Clause.mem_resolvent, Clause.mem_relabel_iff]
      if hu₁' : (f v, true) ∈ c₁' then
        if hu₂' : (f v, false) ∈ c₂' then
          exact .inr ⟨_, h'.resolvent (f v) hc₁' hc₂' hu₁' hu₂',
            lift (Clause.resolvent_subset_resolvent hsub₁ hsub₂)⟩
        else exact .inl ⟨c₂', hc₂', lift (Clause.subset_resolvent_right hsub₂ hu₂')⟩
      else exact .inl ⟨c₁', hc₁', lift (Clause.subset_resolvent_left hsub₁ hu₁')⟩

/-- **Relabelling forward a size-bounded refutation.** Along any map `f`, a refutation of `φ` gives
a refutation of `φ.relabel f` with at most as many lines. -/
theorem RefutableInSize.relabel {W : Type*} [DecidableEq W] (f : V → W)
    {s : ℕ} (h : φ.RefutableInSize s) :
    (φ.relabel f).RefutableInSize s := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', hp', hlen', hup, -⟩ := hp.exists_relabel_subclause f
  obtain ⟨c', hc', hsub⟩ := hup [] hnil
  exact ⟨ls', hp',
    List.eq_nil_of_subset_nil (fun l hl => by simpa [Clause.relabel] using hsub l hl) ▸ hc',
    hlen'.trans hlen⟩

/-- **Relabelling forward a width-bounded refutation.** Along any map `f`, a refutation of `φ` gives
a refutation of `φ.relabel f` with at most the same width bound. -/
theorem RefutableInWidth.relabel {W : Type*} [DecidableEq W] (f : V → W)
    {w : ℕ} (h : φ.RefutableInWidth w) :
    (φ.relabel f).RefutableInWidth w := by
  obtain ⟨ls, hp, hnil, hw⟩ := h
  obtain ⟨ls', hp', -, hup, hdown⟩ := hp.exists_relabel_subclause f
  obtain ⟨c', hc', hsub⟩ := hup [] hnil
  refine ⟨ls', hp',
    List.eq_nil_of_subset_nil (fun l hl => by simpa [Clause.relabel] using hsub l hl) ▸ hc',
    fun d hd => ?_⟩
  obtain ⟨c, hc, hd_sub⟩ := hdown d hd
  exact ((Clause.width_le_width hd_sub).trans (by
    simpa only [Clause.width, Clause.relabel, List.toFinset_map] using Finset.card_image_le)).trans
    (hw c hc)

/-- Along an injective map `f`, a proof from `φ.relabel f` is a relabelled proof from `φ`. -/
private theorem IsProof.exists_of_relabel {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {ls : List (Clause W)} (h : (φ.relabel f).IsProof ls) :
    ∃ ls', φ.IsProof ls' ∧ ls'.map (Clause.relabel f) = ls := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | mem _ hc ih =>
    obtain ⟨ls', h', rfl⟩ := ih
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨c' :: ls', h'.mem hc', rfl⟩
  | resolvent _ _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ls', h', rfl⟩ := ih
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 h₂
    obtain ⟨u, hu₁, rfl⟩ := Clause.mem_relabel_iff.1 hv₁
    obtain ⟨u', hu₂, hfu⟩ := Clause.mem_relabel_iff.1 hv₂
    exact ⟨_ :: ls', h'.resolvent u hc₁ hc₂ hu₁ (hf hfu ▸ hu₂),
      by rw [List.map_cons, Clause.relabel_resolvent hf]⟩

/-- **Relabelling back a refutation.** Along an injective map `f`, a refutation of `φ.relabel f`
gives a refutation of `φ` with the same number of lines. -/
theorem RefutableInSize.of_relabel {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {s : ℕ} (h : (φ.relabel f).RefutableInSize s) :
    φ.RefutableInSize s := by
  obtain ⟨ls, h, hnil, hlen⟩ := h
  obtain ⟨ls', h', rfl⟩ := h.exists_of_relabel hf
  obtain ⟨c, hc, hc'⟩ := List.mem_map.1 hnil
  exact ⟨ls', h', List.map_eq_nil_iff.1 hc' ▸ hc, by simpa using hlen⟩

/-! ### Restricting and lifting proofs -/

/-- The lines of a proof from a formula with `v` fixed do not mention `v`. -/
theorem IsProof.fst_ne_of_restrict {v : V} {b : Bool} (h : (φ.restrict v b).IsProof ls)
    (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) : l.1 ≠ v :=
  (Finset.mem_erase.1 (vars_restrict_subset (List.mem_toFinset.2 (h.fst_mem_vars hc hl)))).1

/-- **Lifting a proof.** A proof from `φ` with `v` fixed to `b` lifts to a proof from `φ`. Every
line of the original proof is contained in a line of the lifted proof that has, besides its
literals, at most the literal `(v, !b)` falsified by `b`, and every line of the lifted proof has,
besides the literals of a line of the original proof, at most that literal. -/
theorem IsProof.lift {v : V} {b : Bool} (h : (φ.restrict v b).IsProof ls') :
    ∃ ls, φ.IsProof ls ∧
      (∀ c' ∈ ls', ∃ c ∈ ls, (∀ l ∈ c', l ∈ c) ∧ ∀ l ∈ c, l ∈ c' ∨ l = (v, !b)) ∧
      ∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c, l ∈ c' ∨ l = (v, !b) := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | mem _ hc' ih =>
    obtain ⟨ls, h, hup, hdown⟩ := ih
    obtain ⟨d, hd, hsub, hd'⟩ := exists_of_mem_restrict hc'
    exact ⟨d :: ls, h.mem hd,
      List.forall_mem_cons.2 ⟨⟨d, .head _, hsub, hd'⟩,
        fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
      List.forall_mem_cons.2 ⟨⟨_, .head _, hd'⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩
  | resolvent u _ h₁ h₂ hu₁ hu₂ ih =>
    obtain ⟨ls, h, hup, hdown⟩ := ih
    obtain ⟨d₁, hd₁, hsub₁, hsup₁⟩ := hup _ h₁
    obtain ⟨d₂, hd₂, hsub₂, hsup₂⟩ := hup _ h₂
    have hd := Clause.resolvent_subset_resolvent_or_eq (v := u) hsup₁ hsup₂
    exact ⟨_ :: ls, h.resolvent u hd₁ hd₂ (hsub₁ _ hu₁) (hsub₂ _ hu₂),
      List.forall_mem_cons.2 ⟨⟨_, .head _, Clause.resolvent_subset_resolvent hsub₁ hsub₂, hd⟩,
        fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
      List.forall_mem_cons.2 ⟨⟨_, .head _, hd⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩

/-- **Composing proofs.** A proof from `ψ` replays on top of a proof from `φ` among whose lines are
all clauses of `ψ`. The lines added are lines of the proof from `ψ`, and every line of the proof
from `ψ` is a line of the result. -/
theorem IsProof.comp (hψ : ψ.IsProof ls') (h : φ.IsProof ls) (hψφ : ∀ c ∈ ψ, c ∈ ls) :
    ∃ ls'', φ.IsProof (ls'' ++ ls) ∧ (∀ c ∈ ls', c ∈ ls'' ++ ls) ∧ ∀ c ∈ ls'', c ∈ ls' := by
  obtain ⟨ls'', h'', hup, hsub, -, -⟩ := (isProof_iff_lineProof.1 hψ).comp
    (isProof_iff_lineProof.1 h) fun c hc => Or.inr (hψφ c hc)
  exact ⟨ls'', isProof_iff_lineProof.2 h'', hup, fun _ hc => hsub.subset hc⟩

/-! ### Unfolding extension-variable chains -/

/-- **Unfolding an extension-variable start/step/stop chain.** Given `n : ℕ`, an extension-variable
family `ext : Fin (n + 1) → V`, and optional item literals `item : Fin n → Option (Literal V)`
disjoint from `ext`, if `φ` contains the start clause `[(ext 0, true)]`, the stop clause
`[(ext (Fin.last n), false)]`, and every step clause
`((ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)])`, then `φ` has a resolution
proof of at most `2 * n + 3` lines, all of width at most `max 3 n`, deriving
`(List.finRange n).filterMap item`. Resolving the final step clause with the stop clause first
avoids overshooting width `n` on the last step. -/
theorem IsProof.exists_chain {n : ℕ} (ext : Fin (n + 1) → V)
    (item : Fin n → Option (Literal V))
    (hdisj : ∀ k r l, item k = some l → l.1 ≠ ext r)
    (hstart : [(ext 0, true)] ∈ φ) (hstop : [(ext (Fin.last n), false)] ∈ φ)
    (hstep : ∀ k : Fin n,
      ((ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)]) ∈ φ) :
    ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ 2 * n + 3 ∧
      (∀ c ∈ ls, c.width ≤ max 3 n) ∧ (List.finRange n).filterMap item ∈ ls := by
  have res {ls} {a b : Clause V} {v} (hp : φ.IsProof ls) (ha : a ++ [(v, true)] ∈ ls)
      (hb : ((v, false) :: b) ∈ ls) (hfa : ∀ l ∈ a, l ≠ (v, true)) (hfb : ∀ l ∈ b, l ≠ (v, false)) :
      φ.IsProof ((a ++ b) :: ls) := by
    have h : (a ++ [(v, true)]).resolvent ((v, false) :: b) v = a ++ b := by
      simp only [Clause.resolvent, List.filter_append, List.filter_cons, List.filter_nil, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.filter_eq_self.2 fun l hl => decide_eq_true (hfa l hl),
        List.filter_eq_self.2 fun l hl => decide_eq_true (hfb l hl)]
    exact h ▸ hp.resolvent v ha hb (by simp) (.head _)
  rcases n with _ | n
  · exact ⟨[[], [(ext 0, false)], [(ext 0, true)]],
      res (a := []) (b := []) ((IsProof.nil.mem hstart).mem hstop) (.tail _ (.head _)) (.head _)
        (by simp) (by simp), by simp, by simp [Clause.width], .head _⟩
  let pref (r : ℕ) : Clause V := ((List.finRange (n + 1)).take r).filterMap item
  have htake {r : ℕ} (hr : r < n + 1) : pref r ++ (item ⟨r, hr⟩).toList = pref (r + 1) := by
    simp [pref, List.take_succ_eq_append_getElem (by simpa using hr : r < (List.finRange _).length),
      List.filterMap_eq_flatMap_toList]
  have hpref_len (r : ℕ) : (pref r).length ≤ r :=
    (List.length_filterMap_le item ((List.finRange (n + 1)).take r)).trans (by simp)
  have hitem {k : Fin (n + 1)} {i : Fin (n + 2)} {b} : ∀ l ∈ (item k).toList, l ≠ (ext i, b) :=
    fun l hl h => hdisj k i l (Option.mem_toList.1 hl) (congrArg Prod.fst h)
  have hdisjP {r : ℕ} {i : Fin (n + 2)} : ∀ l ∈ pref r, l ≠ (ext i, true) := fun l hl h =>
    (List.mem_filterMap.1 hl).elim fun k hk => hdisj k i l hk.2 (congrArg Prod.fst h)
  have hpref : ∀ r (hr : r ≤ n), ∃ ls, φ.IsProof ls ∧ ls.length ≤ 2 * r + 1 ∧
    (∀ c ∈ ls, c.length ≤ max 3 (n + 1)) ∧ pref r ++ [(ext ⟨r, by omega⟩, true)] ∈ ls := fun r => by
    induction r with
    | zero => exact fun _ => ⟨[[(ext 0, true)]], IsProof.nil.mem hstart, le_rfl, by simp, .head _⟩
    | succ r ih =>
      intro hr
      obtain ⟨ls₀, hp₀, hlen₀, hw₀, hmem₀⟩ := ih (by omega)
      have := Option.length_toList_le (o := item ⟨r, by omega⟩)
      have := hpref_len r
      exact ⟨_, res (a := pref r)
          (b := (item ⟨r, by omega⟩).toList ++ [(ext ⟨r + 1, by omega⟩, true)])
          (hp₀.mem (hstep ⟨r, by omega⟩)) (.tail _ hmem₀) (.head _) hdisjP
          (fun _ hl => (List.mem_append.1 hl).elim (hitem _)
            fun h e => by cases congrArg Prod.snd ((List.mem_singleton.1 h).symm.trans e)),
        by simp only [List.length_cons]; omega, fun c hc => by
          rcases (by simpa only [List.mem_cons] using hc) with rfl | rfl | hc <;>
            first | exact hw₀ c hc |
              (simp only [List.length_cons, List.length_append, List.length_nil]; omega),
        by simpa only [← List.append_assoc, htake (by omega : r < n + 1)] using List.mem_cons_self⟩
  obtain ⟨ls₀, hp₀, hlen₀, hw₀, hmem₀⟩ := hpref n le_rfl
  let kL : Fin (n + 1) := Fin.last n
  have := Option.length_toList_le (o := item kL)
  have := hpref_len n
  have hp₃ := res (a := (ext kL.castSucc, false) :: (item kL).toList) (b := [])
    ((hp₀.mem (by simpa [kL, Fin.succ_last] using hstep kL)).mem hstop) (.tail _ (.head _))
    (.head _) (List.forall_mem_cons.2 ⟨by simp, hitem⟩) (by simp)
  have hp₄ := res (a := pref n) (b := (item kL).toList) hp₃
    (.tail _ (.tail _ (.tail _ hmem₀))) (List.append_nil _ ▸ List.mem_cons_self) hdisjP hitem
  refine ⟨_, hp₄, by simp only [List.length_cons]; omega,
    fun c hc => (List.toFinset_card_le c).trans ?_, ?_⟩
  · rcases (by simpa only [List.mem_cons] using hc) with rfl | rfl | rfl | rfl | hc <;>
      first | exact hw₀ c hc |
        (simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  · simpa only [pref, show kL = ⟨n, Nat.lt_succ_self n⟩ from rfl, htake (Nat.lt_succ_self n),
      List.take_of_length_le (by simp : (List.finRange (n + 1)).length ≤ n + 1)] using
      List.mem_cons_self

/-! ### Restricting proofs by partial assignments -/

/-- `φ` restricted by the partial assignment `ρ`, which fixes every variable `v` with
`ρ v = some b` to `b`: the clauses that `ρ` satisfies are dropped, and the literals of fixed
variables are removed from the others. -/
def restrictBy (φ : CNF V) (ρ : V → Option Bool) : CNF V :=
  (φ.filter fun c => decide (∀ l ∈ c, ρ l.1 ≠ some l.2)).map
    (List.filter fun l => decide (ρ l.1 = none))

omit [DecidableEq V] in
/-- A clause belongs to `φ.restrictBy ρ` iff it is obtained from a clause of `φ` not satisfied by
`ρ` by keeping only the literals on variables where `ρ` is `none`. -/
@[simp] theorem mem_restrictBy {ρ : V → Option Bool} :
    c ∈ φ.restrictBy ρ ↔
      ∃ d ∈ φ, (∀ l ∈ d, ρ l.1 ≠ some l.2) ∧ d.filter (fun l => decide (ρ l.1 = none)) = c := by
  simp [restrictBy, and_assoc]

omit [DecidableEq V] in
/-- A formula restricted by `ρ` mentions only variables that `ρ` does not fix. -/
theorem eq_none_of_mem_restrictBy {ρ : V → Option Bool} (hc : c ∈ φ.restrictBy ρ)
    {l : Literal V} (hl : l ∈ c) : ρ l.1 = none := by
  obtain ⟨d, -, -, rfl⟩ := mem_restrictBy.1 hc
  exact of_decide_eq_true (List.mem_filter.1 hl).2

/-- The lines of a proof from a formula restricted by `ρ` mention only variables that `ρ` does not
fix. -/
theorem IsProof.eq_none_of_restrictBy {ρ : V → Option Bool} (h : (φ.restrictBy ρ).IsProof ls)
    (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) : ρ l.1 = none := by
  obtain ⟨d, hd, b, hb⟩ := mem_vars.1 (h.fst_mem_vars hc hl)
  exact eq_none_of_mem_restrictBy (l := (l.1, b)) hd hb

/-- Sublist-preserving variant of `Clause.subset_resolvent_left`. -/
private theorem sublist_resolvent_left {c c₁ c₂ : Clause V} {v : V} (h : c.Sublist c₁)
    (hv : (v, true) ∉ c) : c.Sublist (c₁.resolvent c₂ v) :=
  ((List.filter_eq_self (p := (· ≠ (v, true)))).2
    (fun _ hl => decide_eq_true fun he => hv (he ▸ hl)) ▸ h.filter _).trans
    (List.sublist_append_left _ _)

/-- Sublist-preserving variant of `Clause.subset_resolvent_right`. -/
private theorem sublist_resolvent_right {c c₁ c₂ : Clause V} {v : V} (h : c.Sublist c₂)
    (hv : (v, false) ∉ c) : c.Sublist (c₁.resolvent c₂ v) :=
  ((List.filter_eq_self (p := (· ≠ (v, false)))).2
    (fun _ hl => decide_eq_true fun he => hv (he ▸ hl)) ▸ h.filter _).trans
    (List.sublist_append_right _ _)

/-- **Restricting a proof by a partial assignment.** A proof from `φ` becomes a proof from `φ`
restricted by `ρ`. Every line of the original proof that `ρ` does not satisfy is replaced by a line
of the new proof that is a sublist of it, and the lines of the new proof are, in order, sublists of
distinct lines of the original proof that `ρ` does not satisfy. In particular the new proof has at
most as many lines with any property inherited by superlists (including width and encoded length)
as the original proof has unsatisfied lines with that property. -/
theorem IsProof.restrictBy (h : φ.IsProof ls) (ρ : V → Option Bool) :
    ∃ ls', (φ.restrictBy ρ).IsProof ls' ∧
      (∀ c ∈ ls, (∀ l ∈ c, ρ l.1 ≠ some l.2) → ∃ c' ∈ ls', c'.Sublist c) ∧
      ∃ ks, ks.Sublist ls ∧ (∀ c ∈ ks, ∀ l ∈ c, ρ l.1 ≠ some l.2) ∧
        List.Forall₂ (fun c' c : Clause V => c'.Sublist c) ls' ks := by
  induction ls with
  | nil => exact ⟨[], .nil, by simp, [], .slnil, by simp, .nil⟩
  | cons c ls₀ ih =>
    obtain ⟨ls', h', hsub, ks, hks, hfree, hF⟩ := ih (by cases h <;> assumption)
    by_cases hsat : ∀ l ∈ c, ρ l.1 ≠ some l.2
    swap
    · exact ⟨ls', h', List.forall_mem_cons.2 ⟨fun h => absurd h hsat, hsub⟩,
        ks, hks.cons c, hfree, hF⟩
    suffices (∃ c' ∈ ls', c'.Sublist c) ∨
        ∃ c', (φ.restrictBy ρ).IsProof (c' :: ls') ∧ c'.Sublist c by
      rcases this with ⟨c', hc', hsubc⟩ | ⟨c', hc', hsubc⟩
      · exact ⟨ls', h', List.forall_mem_cons.2 ⟨fun _ => ⟨c', hc', hsubc⟩, hsub⟩,
          ks, hks.cons c, hfree, hF⟩
      · exact ⟨c' :: ls', hc', List.forall_mem_cons.2 ⟨fun _ => ⟨c', .head _, hsubc⟩,
            fun e he hfe => List.exists_mem_cons_of_exists (hsub e he hfe)⟩,
          c :: ks, hks.cons_cons c, List.forall_mem_cons.2 ⟨hsat, hfree⟩, .cons hsubc hF⟩
    cases h with
    | mem _ hc => exact .inr ⟨_, h'.mem (mem_restrictBy.2 ⟨c, hc, hsat, rfl⟩), List.filter_sublist⟩
    | @resolvent _ c₁ c₂ u hp h₁ h₂ _ _ =>
      if hv₁ : ∀ l ∈ c₁, ρ l.1 ≠ some l.2 then
        if hv₂ : ∀ l ∈ c₂, ρ l.1 ≠ some l.2 then
          obtain ⟨c₁', hc₁', hsub₁⟩ := hsub c₁ h₁ hv₁
          obtain ⟨c₂', hc₂', hsub₂⟩ := hsub c₂ h₂ hv₂
          if hu₁' : (u, true) ∈ c₁' then
            if hu₂' : (u, false) ∈ c₂' then
              exact .inr ⟨_, h'.resolvent u hc₁' hc₂' hu₁' hu₂',
                (hsub₁.filter _).append (hsub₂.filter _)⟩
            else exact .inl ⟨c₂', hc₂', sublist_resolvent_right hsub₂ hu₂'⟩
          else exact .inl ⟨c₁', hc₁', sublist_resolvent_left hsub₁ hu₁'⟩
        else
          obtain ⟨l, hl, hρl⟩ : ∃ l ∈ c₂, ρ l.1 = some l.2 := by
            simpa only [not_forall, not_not, exists_prop] using hv₂
          obtain ⟨c₁', hc₁', hsub₁⟩ := hsub c₁ h₁ hv₁
          exact .inl ⟨c₁', hc₁', sublist_resolvent_left hsub₁ fun hu => by
            have := h'.eq_none_of_restrictBy hc₁' hu
            clear hp h' ih
            grind [Clause.mem_resolvent]⟩
      else
        obtain ⟨l, hl, hρl⟩ : ∃ l ∈ c₁, ρ l.1 = some l.2 := by
          simpa only [not_forall, not_not, exists_prop] using hv₁
        obtain ⟨c₂', hc₂', hsub₂⟩ := hsub c₂ h₂ fun l' hl' hρ => by
          clear hp h' ih
          grind [Clause.mem_resolvent]
        exact .inl ⟨c₂', hc₂', sublist_resolvent_right hsub₂ fun hu => by
          have := h'.eq_none_of_restrictBy hc₂' hu
          clear hp h' ih
          grind [Clause.mem_resolvent]⟩

private theorem countP_le_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} {p : α → Bool} {q : β → Bool} (h : List.Forall₂ R xs ys)
    (hpq : ∀ {x y}, R x y → p x → q y) : xs.countP p ≤ ys.countP q := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih => simp only [List.countP_cons]; split_ifs <;> grind

/-- **Restricting a proof.** A proof from `φ` becomes a proof from `φ` with `v` fixed to `b`, with
at most as many lines. Every line of the original proof that does not contain the literal `(v, b)`
is replaced by a line of the new proof with a subset of its literals, and for every `w` the new
proof has at most as many lines wider than `w` as the original proof has lines without `(v, b)`
wider than `w`. -/
theorem IsProof.restrict (h : φ.IsProof ls) (v : V) (b : Bool) :
    ∃ ls', (φ.restrict v b).IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c ∈ ls, (v, b) ∉ c → ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c) ∧
      ∀ w, ls'.countP (fun c => w < c.width) ≤ ls.countP (fun c => (v, b) ∉ c ∧ w < c.width) := by
  let ρ : V → Option Bool := fun u => if u = v then some b else none
  have hfree {c : Clause V} : (∀ l ∈ c, ρ l.1 ≠ some l.2) ↔ (v, b) ∉ c := by
    clear h
    grind
  have hformula : φ.restrictBy ρ ⊆ φ.restrict v b := fun _ hc => by
    obtain ⟨d, hd, hdc, rfl⟩ := mem_restrictBy.1 hc
    exact mem_restrict.2 ⟨d, hd, hfree.1 hdc, List.filter_congr fun ⟨u, a⟩ hl => by
      clear h
      have := hfree.1 hdc; cases a <;> cases b <;> grind⟩
  obtain ⟨ls', h', hsub, ks, hks, hfreeks, hF⟩ := h.restrictBy ρ
  refine ⟨ls', h'.mono hformula, hF.length_eq.le.trans hks.length_le,
    fun c hc hvc => let ⟨c', hc', hsl⟩ := hsub c hc (hfree.2 hvc)
      ⟨c', hc', fun _ => (hsl.subset ·)⟩,
    fun w => (countP_le_of_forall₂ hF fun hsub hw => decide_eq_true <|
      (of_decide_eq_true hw).trans_le (Clause.width_le_width fun _ => (hsub.subset ·))).trans <|
      (List.countP_mono_left fun c hc hw =>
        decide_eq_true ⟨hfree.1 (hfreeks c hc), of_decide_eq_true hw⟩).trans hks.countP_le⟩

end CNF

end Cslib.Logic.PL
