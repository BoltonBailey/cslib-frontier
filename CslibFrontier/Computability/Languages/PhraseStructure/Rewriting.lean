/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.WordRewrite
import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Semi-Thue rewriting laws for grammar normal forms

Extends `CslibFrontier.Foundations.Computability.WordRewrite` (`Cslib.PostCorrespondence.Domino`,
`Cslib.PostCorrespondence.Rewrites`) with structural rewriting lemmas used across phrase-structure
and context-sensitive grammar transformations:

* monotonicity in the rule set, functoriality along symbol maps, and reversal;
* the **barrier fusion lemma** (`reflTransGen_rewrites_barrier_iff`): replacing a rule
  `u₁ ++ u₂ → v₁ ++ v₂` by two rules `u₁ → v₁ ++ [z]` and `z :: u₂ → v₂` with a fresh separator
  symbol `z` preserves reachability between `z`-free words;
* the **context-sensitive pair-swap simulation** (`reflTransGen_rewrites_pairSwap_iff`): replacing a
  length-2 rule `A B → C D` by the four context-sensitive rules `A B → Z₁ B`, `Z₁ B → Z₁ Z₂`,
  `Z₁ Z₂ → C Z₂`, `C Z₂ → C D` preserves reachability between `{Z₁, Z₂}`-free words whenever all
  other rules are non-erasing with nonempty left-hand sides.

## Main definitions

* `Cslib.PostCorrespondence.Domino.reverse`: reverse both words of a domino.

## Main results

* `Cslib.PostCorrespondence.reflTransGen_rewrites_mono`: monotonicity in the rule set.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_map_iff`: injective letter maps preserve and
  reflect rewriting.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_reverse_iff`: reversing every rule reverses the
  rewriting relation.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_barrier_iff`: barrier fusion for splitting rules
  with a fresh separator symbol.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_pairSwap_iff`: four-step context-sensitive
  simulation of a binary rewrite rule `A B → C D`.
-/

public section

namespace Cslib.PostCorrespondence

open Relation

variable {α β : Type*}

/-! ### Domino reversal and basic functoriality -/

/-- Reverse both words of a domino. -/
@[expose] def Domino.reverse (d : Domino α) : Domino α :=
  ⟨d.top.reverse, d.bottom.reverse⟩

@[simp] theorem Domino.reverse_top (d : Domino α) : d.reverse.top = d.top.reverse := rfl

@[simp] theorem Domino.reverse_bottom (d : Domino α) : d.reverse.bottom = d.bottom.reverse := rfl

@[simp] theorem Domino.reverse_reverse (d : Domino α) : d.reverse.reverse = d := by
  cases d
  simp [Domino.reverse]

theorem reflTransGen_rewrites_mono {R S : Domino α → Prop} (hRS : ∀ d, R d → S d) {u v : List α}
    (h : ReflTransGen (Rewrites R) u v) : ReflTransGen (Rewrites S) u v :=
  ReflTransGen.lift id (fun _ _ hr => Rewrites.mono hRS hr) _ _ h

theorem Rewrites.map {R : Domino α → Prop} {S : Domino β → Prop} (f : α → β)
    (hRS : ∀ d, R d → S (d.map f)) {u v : List α} (h : Rewrites R u v) :
    Rewrites S (u.map f) (v.map f) := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨p.map f, d.map f, s.map f, hRS d hd, by simp [Domino.map], by simp [Domino.map]⟩

theorem reflTransGen_rewrites_map {R : Domino α → Prop} {S : Domino β → Prop} (f : α → β)
    (hRS : ∀ d, R d → S (d.map f)) {u v : List α} (h : ReflTransGen (Rewrites R) u v) :
    ReflTransGen (Rewrites S) (u.map f) (v.map f) :=
  ReflTransGen.lift (List.map f) (fun _ _ hr => hr.map f hRS) _ _ h

theorem reflTransGen_rewrites_map_iff {R : Domino α → Prop} {f : α → β}
    (hf : Function.Injective f) {u v : List α} :
    ReflTransGen (Rewrites (fun e => ∃ d, R d ∧ e = d.map f)) (u.map f) (v.map f) ↔
      ReflTransGen (Rewrites R) u v := by
  refine ⟨fun h => ?_, reflTransGen_rewrites_map f fun d hd => ⟨d, hd, rfl⟩⟩
  generalize hx : u.map f = x at h
  induction h using ReflTransGen.head_induction_on generalizing u with
  | refl => exact (List.map_injective_iff.mpr hf hx) ▸ .refl
  | head hstep _ ih =>
    subst hx
    obtain ⟨_, ⟨d, hd, rfl⟩, hrew⟩ := rewrites_iff_exists_domino.mp hstep
    obtain ⟨u', hrew', rfl⟩ := (Domino.rewrites_map_iff hf).mp hrew
    exact .head (rewrites_iff_exists_domino.mpr ⟨d, hd, hrew'⟩) (ih rfl)

theorem Rewrites.reverse {R : Domino α → Prop} {u v : List α} (h : Rewrites R u v) :
    Rewrites (fun e => R e.reverse) u.reverse v.reverse := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  refine ⟨s.reverse, d.reverse, p.reverse, by simpa using hd, ?_, ?_⟩ <;>
    simp [List.append_assoc]

theorem reflTransGen_rewrites_reverse_iff {R : Domino α → Prop} {u v : List α} :
    ReflTransGen (Rewrites (fun e => R e.reverse)) u.reverse v.reverse ↔
      ReflTransGen (Rewrites R) u v :=
  ⟨fun h => by
      simpa only [Function.onFun, List.reverse_reverse, Domino.reverse_reverse] using
        ReflTransGen.lift List.reverse (fun _ _ hr => hr.reverse) _ _ h,
    ReflTransGen.lift List.reverse (fun _ _ hr => hr.reverse) _ _⟩

/-! ### Barrier fusion lemma -/

private theorem barrier_decompose {R₀ : Domino α → Prop} {z : α} {u₁ v₁ u₂ v₂ : List α}
    (hzR : ∀ d, R₀ d → z ∉ d.top) (hzu₁ : z ∉ u₁) (hzu₂ : z ∉ u₂) :
    let R' : Domino α → Prop := fun d => R₀ d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
    ∀ {m : ℕ} {L Rw w₂ : List α}, z ∉ w₂ →
      RelatesInSteps (Rewrites R') (L ++ [z] ++ Rw) w₂ m →
      ∃ k₁ k₂ k₃ L' s, k₁ + k₂ + 1 + k₃ = m ∧
        RelatesInSteps (Rewrites R') L L' k₁ ∧
        RelatesInSteps (Rewrites R') Rw (u₂ ++ s) k₂ ∧
        RelatesInSteps (Rewrites R') (L' ++ v₂ ++ s) w₂ k₃ := by
  intro R' m L Rw w₂ hzw h
  induction m generalizing L Rw with
  | zero =>
    cases h
    exact absurd (by simp) hzw
  | succ m ih =>
    obtain ⟨w₁, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩ := h.succ'
    have hztail : z ∉ d.top.tail := by
      rcases hd with h0 | rfl | rfl
      · exact fun hz => hzR d h0 (List.mem_of_mem_tail hz)
      · exact fun hz => hzu₁ (List.mem_of_mem_tail hz)
      · exact hzu₂
    have hsplit : (p = L ∧ ∃ t, d.top = z :: t ∧ Rw = t ++ s) ∨
        (∃ q, L = p ++ d.top ++ q ∧ q ++ [z] ++ Rw = s) ∨
        (∃ q, p = L ++ [z] ++ q ∧ Rw = q ++ d.top ++ s) := by
      rw [List.append_assoc L, List.append_assoc p, List.singleton_append] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
      · cases a with
        | nil =>
          cases ht : d.top with
          | nil => exact .inr (.inl ⟨[], by simp, by simpa [ht] using ha⟩)
          | cons x t =>
            simp only [ht, List.nil_append, List.cons_append, List.cons.injEq] at ha
            exact .inl ⟨by simp, t, by simp [ha.1], ha.2⟩
        | cons y q =>
          simp only [List.cons_append, List.cons.injEq] at ha
          exact .inr (.inr ⟨q, by simp [ha.1], by simp [ha.2, List.append_assoc]⟩)
      · rcases List.append_eq_append_iff.mp ha with ⟨q, rfl, hq⟩ | ⟨b, hb, hq⟩
        · exact .inr (.inl ⟨q, by simp [List.append_assoc], by simpa using hq.symm⟩)
        · cases b with
          | nil => exact .inr (.inl ⟨[], by simp [hb], by simpa using hq⟩)
          | cons y b' =>
            simp only [List.cons_append, List.cons.injEq] at hq
            cases a with
            | nil => exact .inl ⟨by simp, b', by simpa [hq.1] using hb, hq.2⟩
            | cons _ a' => exact absurd (by simp [hb, hq.1]) hztail
    rcases hsplit with ⟨rfl, t, htop, rfl⟩ | ⟨q, hL, hR⟩ | ⟨q, hp, hR⟩
    · rcases hd with h0 | rfl | rfl
      · exact absurd (htop ▸ List.mem_cons_self) (hzR d h0)
      · exact absurd ((show u₁ = z :: t from htop) ▸ List.mem_cons_self) hzu₁
      · obtain rfl := (List.cons.inj htop).2
        exact ⟨0, 0, m, p, s, by omega, .refl _, .refl _, hrest⟩
    · obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ :=
        ih (show RelatesInSteps (Rewrites R') ((p ++ d.bottom ++ q) ++ [z] ++ Rw) w₂ m by
          simpa only [← hR, List.append_assoc] using hrest)
      exact ⟨k₁ + 1, k₂, k₃, L', s', by omega, h1.head _ _ _ _ ⟨p, d, q, hd, hL, rfl⟩, h2, h3⟩
    · obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ :=
        ih (show RelatesInSteps (Rewrites R') (L ++ [z] ++ (q ++ d.bottom ++ s)) w₂ m by
          simpa only [hp, List.append_assoc] using hrest)
      exact ⟨k₁, k₂ + 1, k₃, L', s', by omega, h1, h2.head _ _ _ _ ⟨q, d, s, hd, hR, rfl⟩, h3⟩

/-- **Barrier fusion lemma.** Replacing a rule `u₁ ++ u₂ → v₁ ++ v₂` by two rules
`u₁ → v₁ ++ [z]` and `z :: u₂ → v₂`, where the separator symbol `z` does not appear in any rule of
`R` or in `u₁, v₁, u₂, v₂`, preserves derivability between `z`-free words. -/
theorem reflTransGen_rewrites_barrier_iff {R : Domino α → Prop} {z : α} {u₁ v₁ u₂ v₂ : List α}
    (hzR : ∀ d, R d → z ∉ d.top ∧ z ∉ d.bottom)
    (hzu₁ : z ∉ u₁) (hzv₁ : z ∉ v₁) (hzu₂ : z ∉ u₂) (hzv₂ : z ∉ v₂)
    {w₁ w₂ : List α} (hzw₁ : z ∉ w₁) (hzw₂ : z ∉ w₂) :
    ReflTransGen (Rewrites fun d => R d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩) w₁ w₂ ↔
      ReflTransGen (Rewrites fun d => R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩) w₁ w₂ := by
  let Rsplit : Domino α → Prop := fun d => R d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
  let Rfused : Domino α → Prop := fun d => R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩
  let Rboth : Domino α → Prop := fun d => Rfused d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
  have hzF : ∀ d, Rfused d → z ∉ d.top ∧ z ∉ d.bottom := fun d hd => by
    rcases hd with h | rfl
    · exact hzR d h
    · simp [hzu₁, hzu₂, hzv₁, hzv₂]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (reflTransGen_rewrites_mono (S := Rboth)
      (fun d hd => by rcases hd with h | h | h <;> simp [Rboth, Rfused, h]) h).relatesInSteps
    suffices ∀ m a b, z ∉ a → z ∉ b → RelatesInSteps (Rewrites Rboth) a b m →
        ReflTransGen (Rewrites Rfused) a b from this n w₁ w₂ hzw₁ hzw₂ hn
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro a b hza hzb hab
    cases m with
    | zero =>
      cases hab
      exact .refl
    | succ m' =>
      obtain ⟨_, ⟨p, d, s, hd, rfl, rfl⟩, hrest⟩ := hab.succ'
      rcases hd with hdF | rfl | rfl
      · exact ReflTransGen.head ⟨p, d, s, hdF, rfl, rfl⟩
          (ih m' (Nat.lt_succ_self _) _ _
            (by simp_all [(hzF d hdF).2]) hzb hrest)
      · obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ :=
          barrier_decompose (R₀ := Rfused) (v₁ := v₁) (v₂ := v₂) (fun d hd => (hzF d hd).1)
            hzu₁ hzu₂ hzb (show RelatesInSteps (Rewrites Rboth) ((p ++ v₁) ++ [z] ++ s) b m' by
              simpa only [List.append_assoc] using hrest)
        have stepB : Rewrites Rboth (p ++ u₁ ++ (u₂ ++ s')) (p ++ v₁ ++ (v₂ ++ s')) :=
          ⟨p, ⟨u₁ ++ u₂, v₁ ++ v₂⟩, s', .inl (.inr rfl),
            by simp only [List.append_assoc], by simp only [List.append_assoc]⟩
        exact ih (k₂ + 1 + k₁ + k₃) (by omega) _ _ hza hzb
          ((((h2.map ((p ++ u₁) ++ ·) fun _ _ hr => hr.append_left _).tail _ _ _ _ stepB).trans
            (h1.map (· ++ (v₂ ++ s')) fun _ _ hr => hr.append_right _)).trans
            (by simpa only [List.append_assoc] using h3))
      · simp at hza
  · intro h
    exact h.rec .refl fun _ hstep ih => by
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases hd with hdR | rfl
      · exact ih.tail ⟨p, d, s, .inl hdR, rfl, rfl⟩
      · exact (ih.tail (⟨p, ⟨u₁, v₁ ++ [z]⟩, u₂ ++ s, .inr (.inl rfl),
            by simp only [List.append_assoc], rfl⟩ : Rewrites Rsplit _ _)).tail
          ⟨p ++ v₁, ⟨z :: u₂, v₂⟩, s, .inr (.inr rfl),
            by simp only [List.append_assoc, List.cons_append, List.nil_append],
            by simp only [List.append_assoc]⟩

/-! ### Four-step context-sensitive pair-swap simulation -/

section PairSwap

variable [DecidableEq α]

/-- One-pass context projection mapping adjacent `Z₁ Z₂` to `C D`, isolated `Z₁` to `A`, and
isolated `Z₂` to `D`. -/
private def pairProj (A C D Z₁ Z₂ : α) : List α → List α
  | [] => []
  | [x] => [if x = Z₁ then A else if x = Z₂ then D else x]
  | x :: y :: rest =>
    if x = Z₁ ∧ y = Z₂ then C :: D :: pairProj A C D Z₁ Z₂ rest
    else (if x = Z₁ then A else if x = Z₂ then D else x) :: pairProj A C D Z₁ Z₂ (y :: rest)

private theorem pairProj_eq_self {A C D Z₁ Z₂ : α} :
    ∀ {w : List α}, Z₁ ∉ w → Z₂ ∉ w → pairProj A C D Z₁ Z₂ w = w
  | [], _, _ => rfl
  | [x], h1, h2 => by
    simp only [List.mem_singleton] at h1 h2
    simp [pairProj, Ne.symm h1, Ne.symm h2]
  | x :: y :: rest, h1, h2 => by
    have hx1 : x ≠ Z₁ := fun h => h1 (by simp [h])
    have hx2 : x ≠ Z₂ := fun h => h2 (by simp [h])
    simp [pairProj, hx1, hx2, pairProj_eq_self (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h))]

private theorem pairProj_append {A C D Z₁ Z₂ : α} :
    ∀ (u v : List α), u.getLast? ≠ some Z₁ ∨ v.head? ≠ some Z₂ →
      pairProj A C D Z₁ Z₂ (u ++ v) = pairProj A C D Z₁ Z₂ u ++ pairProj A C D Z₁ Z₂ v
  | [], _, _ => rfl
  | [x], [], _ => by simp [pairProj]
  | [x], y :: v, h => by
    have hne : ¬ (x = Z₁ ∧ y = Z₂) := by
      simp only [List.getLast?_singleton, List.head?_cons, ne_eq, Option.some.injEq] at h
      tauto
    simp [pairProj, hne]
  | x :: y :: u, v, h => by
    simp only [List.cons_append, pairProj]
    by_cases hxy : x = Z₁ ∧ y = Z₂
    · have h' : u.getLast? ≠ some Z₁ ∨ v.head? ≠ some Z₂ := by
        cases u with
        | nil => exact .inl (by simp)
        | cons _ _ => simpa using h
      simp [hxy, pairProj_append u v h']
    · have h' : (y :: u).getLast? ≠ some Z₁ ∨ v.head? ≠ some Z₂ := by simpa using h
      rw [ite_eq_right hxy, ite_eq_right hxy, ← List.cons_append, pairProj_append (y :: u) v h',
        List.cons_append]

end PairSwap

/-- **Four-step context-sensitive pair-swap simulation.** Replacing a binary rule `A B → C D` by
the four context-sensitive rules `A B → Z₁ B`, `Z₁ B → Z₁ Z₂`, `Z₁ Z₂ → C Z₂`, `C Z₂ → C D`
with fresh nonterminals `Z₁ ≠ Z₂` preserves derivability between `{Z₁, Z₂}`-free words, provided
every rule of `R` has nonempty top and bottom words avoiding `Z₁` and `Z₂`. -/
theorem reflTransGen_rewrites_pairSwap_iff {R : Domino α → Prop} {A B C D Z₁ Z₂ : α}
    (hne : Z₁ ≠ Z₂)
    (hfresh : Z₁ ≠ A ∧ Z₁ ≠ B ∧ Z₁ ≠ C ∧ Z₁ ≠ D ∧ Z₂ ≠ A ∧ Z₂ ≠ B ∧ Z₂ ≠ C ∧ Z₂ ≠ D)
    (hR : ∀ d, R d → d.top ≠ [] ∧ d.bottom ≠ [] ∧
      Z₁ ∉ d.top ∧ Z₂ ∉ d.top ∧ Z₁ ∉ d.bottom ∧ Z₂ ∉ d.bottom)
    {w₁ w₂ : List α} (hw₁ : Z₁ ∉ w₁ ∧ Z₂ ∉ w₁) (hw₂ : Z₁ ∉ w₂ ∧ Z₂ ∉ w₂) :
    ReflTransGen (Rewrites fun d =>
      R d ∨ d = ⟨[A, B], [Z₁, B]⟩ ∨ d = ⟨[Z₁, B], [Z₁, Z₂]⟩ ∨
        d = ⟨[Z₁, Z₂], [C, Z₂]⟩ ∨ d = ⟨[C, Z₂], [C, D]⟩) w₁ w₂ ↔
      ReflTransGen (Rewrites fun d => R d ∨ d = ⟨[A, B], [C, D]⟩) w₁ w₂ := by
  classical
  let Rpair : Domino α → Prop := fun d => R d ∨ d = ⟨[A, B], [C, D]⟩
  obtain ⟨h1A, h1B, h1C, h1D, h2A, h2B, h2C, h2D⟩ := hfresh
  constructor
  · intro h
    have hmid (p w s : List α) (hw : w ≠ []) (hh : w.head? ≠ some Z₂)
        (hl : w.getLast? ≠ some Z₁) :
        pairProj A C D Z₁ Z₂ (p ++ w ++ s) =
          pairProj A C D Z₁ Z₂ p ++ pairProj A C D Z₁ Z₂ w ++ pairProj A C D Z₁ Z₂ s := by
      rw [List.append_assoc,
        pairProj_append p (w ++ s) (.inr (by rwa [List.head?_append_of_ne_nil _ hw])),
        pairProj_append w s (.inl hl), List.append_assoc]
    have hproj : ReflTransGen (Rewrites Rpair)
        (pairProj A C D Z₁ Z₂ w₁) (pairProj A C D Z₁ Z₂ w₂) :=
      h.rec .refl fun _ hstep ih => by
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hbounds : (d.top ≠ [] ∧ d.top.head? ≠ some Z₂ ∧ d.top.getLast? ≠ some Z₁) ∧
            (d.bottom ≠ [] ∧ d.bottom.head? ≠ some Z₂ ∧ d.bottom.getLast? ≠ some Z₁) := by
          rcases hd with hdR | rfl | rfl | rfl | rfl
          · obtain ⟨ht, hb, h1t, h2t, h1b, h2b⟩ := hR d hdR
            exact ⟨⟨ht, fun h => h2t (List.mem_of_head? h), fun h => h1t (List.mem_of_getLast? h)⟩,
              ⟨hb, fun h => h2b (List.mem_of_head? h), fun h => h1b (List.mem_of_getLast? h)⟩⟩
          all_goals grind
        rw [hmid p d.top s hbounds.1.1 hbounds.1.2.1 hbounds.1.2.2] at ih
        rw [hmid p d.bottom s hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2]
        rcases hd with hdR | rfl | rfl | rfl | rfl
        · obtain ⟨-, -, h1t, h2t, h1b, h2b⟩ := hR d hdR
          rw [pairProj_eq_self h1t h2t] at ih
          rw [pairProj_eq_self h1b h2b]
          exact ih.tail ⟨pairProj A C D Z₁ Z₂ p, d, pairProj A C D Z₁ Z₂ s, .inl hdR, rfl, rfl⟩
        · simpa [pairProj, h1A.symm, h2A.symm, h1B.symm, h2B.symm] using ih
        · exact (by simpa [pairProj, h1B.symm, h2B.symm] using ih :
              ReflTransGen (Rewrites Rpair) _ (pairProj A C D Z₁ Z₂ p ++ [A, B] ++
                pairProj A C D Z₁ Z₂ s)).tail
            ⟨pairProj A C D Z₁ Z₂ p, ⟨[A, B], [C, D]⟩, pairProj A C D Z₁ Z₂ s, .inr rfl, rfl,
              by simp [pairProj]⟩
        · simpa [pairProj, h1C.symm, h2C.symm, hne.symm] using ih
        · simpa [pairProj, h1C.symm, h2C.symm, h1D.symm, h2D.symm, hne.symm] using ih
    rwa [pairProj_eq_self hw₁.1 hw₁.2, pairProj_eq_self hw₂.1 hw₂.2] at hproj
  · intro h
    exact h.rec .refl fun _ hstep ih => by
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases hd with hdR | rfl
      · exact ih.tail ⟨p, d, s, .inl hdR, rfl, rfl⟩
      · exact (((ih.tail ⟨p, ⟨[A, B], [Z₁, B]⟩, s, .inr (.inl rfl), rfl, rfl⟩).tail
            ⟨p, ⟨[Z₁, B], [Z₁, Z₂]⟩, s, .inr (.inr (.inl rfl)), rfl, rfl⟩).tail
            ⟨p, ⟨[Z₁, Z₂], [C, Z₂]⟩, s, .inr (.inr (.inr (.inl rfl))), rfl, rfl⟩).tail
            ⟨p, ⟨[C, Z₂], [C, D]⟩, s, .inr (.inr (.inr (.inr rfl))), rfl, rfl⟩

end Cslib.PostCorrespondence
