/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith

/-!
# Pumping lemma for context-free languages

This module proves the Bar-Hillel pumping lemma [BarHillelPerlesShamir1961] for arbitrary
Mathlib `ContextFreeGrammar`s (without requiring Chomsky normal form or `ε`-freeness) using
minimum-size derivation trees, together with standard non-context-free separation languages
`Cslib.Language.pow2` (`{a^{2^n} | n ∈ ℕ}`) and `Cslib.Language.aba`
(`{a^n b^n a^n | n ≥ 1}`).

## Main definitions

* `Cslib.Language.pow2`: the unary power-of-two language `{a^{2^n} | n ∈ ℕ}`.
* `Cslib.Language.aba`: the language `{a^n b^n a^n | n ≥ 1}` over two letters.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.pumping_lemma`: the pumping lemma for a context-free grammar
  `g`.
* `Cslib.ForMathlib.Language.IsContextFree.pumping_lemma`: the pumping lemma for any context-free
  language `L`.
* `Cslib.Language.not_isContextFree_pow2`: `{a^{2^n} | n ∈ ℕ}` is not context-free.
* `Cslib.Language.not_isContextFree_aba`: `{a^n b^n a^n | n ≥ 1}` is not context-free for
  distinct letters `a ≠ b`.

## References

* [Y. Bar-Hillel, M. Perles, and E. Shamir, *On Formal Properties of Simple Phrase Structure
  Grammars*][BarHillelPerlesShamir1961]
-/

public section

namespace ContextFreeGrammar

section Pumping

variable {T : Type*}

mutual

/-- A derivation tree in `g` rooted at symbol `s` with terminal yield `w`. -/
private inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → List T → Type _
  | leaf (a : T) : ParseTree g (.terminal a) [a]
  | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {w : List T}
      (ch : ParseForest g r.output w) : ParseTree g (.nonterminal r.input) w

/-- A forest of derivation trees in `g` rooted at `ss` with concatenated terminal yield `w`. -/
private inductive ParseForest (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List T → Type _
  | nil : ParseForest g [] []
  | cons {s : Symbol T g.NT} {ss : List (Symbol T g.NT)} {w₁ w₂ : List T}
      (t : ParseTree g s w₁) (ts : ParseForest g ss w₂) :
      ParseForest g (s :: ss) (w₁ ++ w₂)

end

mutual

/-- Total number of nodes (internal and leaf) in a derivation tree. -/
private def ParseTree.size {g : ContextFreeGrammar T} {s : Symbol T g.NT} {w : List T} :
    ParseTree g s w → ℕ
  | .leaf _ => 1
  | .node _ _ ch => 1 + ch.size

/-- Total number of nodes in a derivation forest. -/
private def ParseForest.size {g : ContextFreeGrammar T} {ss : List (Symbol T g.NT)} {w : List T} :
    ParseForest g ss w → ℕ
  | .nil => 0
  | .cons t ts => t.size + ts.size

end

mutual

/-- Height of a derivation tree (leaves have height `0`). -/
private def ParseTree.height {g : ContextFreeGrammar T} {s : Symbol T g.NT} {w : List T} :
    ParseTree g s w → ℕ
  | .leaf _ => 0
  | .node _ _ ch => 1 + ch.height

/-- Maximum height among trees in a derivation forest (`0` if empty). -/
private def ParseForest.height {g : ContextFreeGrammar T} {ss : List (Symbol T g.NT)} {w : List T} :
    ParseForest g ss w → ℕ
  | .nil => 0
  | .cons t ts => max t.height ts.height

end

/-- Concatenation of two derivation forests. -/
private def ParseForest.append {g : ContextFreeGrammar T} {ss₁ ss₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} :
    ParseForest g ss₁ w₁ → ParseForest g ss₂ w₂ → ParseForest g (ss₁ ++ ss₂) (w₁ ++ w₂)
  | .nil, f₂ => f₂
  | .cons t ts, f₂ =>
    have hss : _ :: (_ ++ ss₂) = (_ :: _) ++ ss₂ := rfl
    have hw : _ ++ (_ ++ w₂) = (_ ++ _) ++ w₂ := (List.append_assoc _ _ _).symm
    hw ▸ hss ▸ .cons t (ts.append f₂)

/-- Rewriting along an equality index preserves the value of any index-independent measurement. -/
private theorem eqRec_apply {α : Type*} (F : α → Type*) {β : Type*}
    (f : ∀ a, F a → β) {a₁ a₂ : α} (h : a₁ = a₂) (x : F a₁) :
    f a₂ (h ▸ x) = f a₁ x := by
  cases h; rfl

private theorem ParseForest.size_append {g : ContextFreeGrammar T} {ss₁ ss₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} :
    (f₁ : ParseForest g ss₁ w₁) → (f₂ : ParseForest g ss₂ w₂) →
    (f₁.append f₂).size = f₁.size + f₂.size
  | .nil, _ => by simp [ParseForest.append, ParseForest.size]
  | .cons t ts, f₂ => by
    simp only [ParseForest.append]
    rw [eqRec_apply (ParseForest g _) (fun _ => ParseForest.size)]
    simp only [ParseForest.size, ts.size_append f₂]
    omega

mutual

/-- Every derivation tree witnesses a `ContextFreeGrammar.Derives` derivation. -/
private theorem ParseTree.derives {g : ContextFreeGrammar T} {s : Symbol T g.NT} {w : List T} :
    ParseTree g s w → g.Derives [s] (w.map .terminal)
  | .leaf a => .refl _
  | .node r hr ch =>
    (ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩).trans
      ch.derives

/-- Every derivation forest witnesses a `ContextFreeGrammar.Derives` derivation. -/
private theorem ParseForest.derives {g : ContextFreeGrammar T} {ss : List (Symbol T g.NT)}
    {w : List T} : ParseForest g ss w → g.Derives ss (w.map .terminal)
  | .nil => .refl _
  | .cons t ts => by
    rw [List.map_append]
    exact ContextFreeGrammar.Derives.append (u := [_]) t.derives ts.derives

end

/-- Completeness of derivation trees and forests with respect to `RelatesInSteps`. -/
private theorem exists_parseForest_of_relatesInSteps {g : ContextFreeGrammar T} :
    ∀ n {ss : List (Symbol T g.NT)} {w : List T},
      Relation.RelatesInSteps g.Produces ss (w.map .terminal) n →
      Nonempty (ParseForest g ss w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ss
    induction ss generalizing n with
    | nil =>
      intro w h
      have hw := h.reflTransGen
      have h0 := (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [])).mp hw
      simp only [List.map_nil] at h0
      have hwnil : w = [] := List.map_eq_nil_iff.mp h0
      subst hwnil
      exact ⟨.nil⟩
    | cons s rest ihss =>
      intro w h
      obtain ⟨x, y, n₁, n₂, hx, hy, hsum, hxy⟩ :=
        relatesInSteps_append_split (u := [s]) (v := rest) h
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      have hrest : Nonempty (ParseForest g rest w₂) :=
        ihss n₂ (fun m hm => ih m (by omega)) hy
      have htree : Nonempty (ParseTree g s w₁) := by
        cases s with
        | terminal a =>
          have hax := (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [a])).mp
            hx.reflTransGen
          have hw₁ : w₁ = [a] := List.map_injective_iff.mpr
            (fun _ _ h => Symbol.terminal.inj h) hax
          subst hw₁
          exact ⟨.leaf a⟩
        | nonterminal A =>
          cases n₁ with
          | zero =>
            have h0 := hx.zero
            cases w₁ <;> simp at h0
          | succ m =>
            obtain ⟨v, hv, hvm⟩ := hx.succ'
            obtain ⟨r, hr, rfl, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
            obtain ⟨ch⟩ := ih m (by omega) hvm
            exact ⟨.node r hr ch⟩
      exact ⟨.cons htree.some hrest.some⟩

/-- Every `g.Derives [s] (w.map .terminal)` has a derivation tree. -/
private theorem exists_parseTree_of_derives {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    {w : List T} (h : g.Derives [s] (w.map .terminal)) : Nonempty (ParseTree g s w) := by
  obtain ⟨n, hn⟩ := h.relatesInSteps
  obtain ⟨f⟩ := exists_parseForest_of_relatesInSteps n hn
  cases f with
  | cons t ts =>
    cases ts
    simpa using Nonempty.intro t

/-- A one-hole derivation-tree context in `g` rooted at `root` with a hole of symbol `hole`,
contributing terminal prefix `u` to the left of the hole and suffix `z` to the right. -/
private inductive TreeCtx (g : ContextFreeGrammar T) (hole : Symbol T g.NT) :
    Symbol T g.NT → List T → List T → Type _
  | here : TreeCtx g hole hole [] []
  | step (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
      {ss₁ ss₂ : List (Symbol T g.NT)} {s : Symbol T g.NT}
      (hsplit : r.output = ss₁ ++ s :: ss₂)
      {wl wr u z : List T}
      (left : ParseForest g ss₁ wl)
      (mid : TreeCtx g hole s u z)
      (right : ParseForest g ss₂ wr) :
      TreeCtx g hole (.nonterminal r.input) (wl ++ u) (z ++ wr)

/-- Number of nodes outside the hole in a tree context. -/
private def TreeCtx.size {g : ContextFreeGrammar T} {hole root : Symbol T g.NT} {u z : List T} :
    TreeCtx g hole root u z → ℕ
  | .here => 0
  | .step _ _ _ l m r => 1 + l.size + m.size + r.size

/-- Plug a tree into the hole of a context. -/
private def TreeCtx.plug {g : ContextFreeGrammar T} {hole root : Symbol T g.NT} {u x z : List T} :
    TreeCtx g hole root u z → ParseTree g hole x → ParseTree g root (u ++ x ++ z)
  | .here, t =>
    have hw : x = [] ++ x ++ [] := by simp
    hw ▸ t
  | .step r hr hsplit (wl := wl) (wr := wr) (u := um) (z := zm) l m r', t =>
    let f0 : ParseForest g (r.output) (wl ++ (um ++ x ++ zm ++ wr)) :=
      hsplit.symm ▸ l.append (.cons (m.plug t) r')
    have hw : wl ++ (um ++ x ++ zm ++ wr) = wl ++ um ++ x ++ (zm ++ wr) := by
      simp [List.append_assoc]
    .node r hr (hw ▸ f0)

/-- Size of plugging a tree into a context equals the sum of their sizes. -/
private theorem TreeCtx.size_plug {g : ContextFreeGrammar T} {hole root : Symbol T g.NT}
    {u x z : List T} (c : TreeCtx g hole root u z) (t : ParseTree g hole x) :
    (c.plug t).size = c.size + t.size := by
  induction c with
  | here =>
    simp only [TreeCtx.plug, TreeCtx.size, Nat.zero_add]
    exact eqRec_apply (ParseTree g hole) (fun _ => ParseTree.size) _ t
  | step r hr hsplit l m r' ih =>
    simp only [TreeCtx.plug, TreeCtx.size, ParseTree.size]
    rw [eqRec_apply (ParseForest g _) (fun _ => ParseForest.size),
      eqRec_apply (fun ss => ParseForest g ss _) (fun _ => ParseForest.size),
      ParseForest.size_append]
    simp only [ParseForest.size, ih]
    omega

/-- Compose two tree contexts. -/
private def TreeCtx.comp {g : ContextFreeGrammar T} {hole mid root : Symbol T g.NT}
    {u₁ z₁ u₂ z₂ : List T} :
    TreeCtx g mid root u₁ z₁ → TreeCtx g hole mid u₂ z₂ →
    TreeCtx g hole root (u₁ ++ u₂) (z₂ ++ z₁)
  | .here, c₂ =>
    have hu : u₂ = [] ++ u₂ := by simp
    have hz : z₂ = z₂ ++ [] := by simp
    hz ▸ hu ▸ c₂
  | .step r hr hsplit (wl := wl) (wr := wr) (u := u) (z := z) l m r', c₂ =>
    have hu : wl ++ (u ++ u₂) = (wl ++ u) ++ u₂ := by simp [List.append_assoc]
    have hz : (z₂ ++ z) ++ wr = z₂ ++ (z ++ wr) := by simp [List.append_assoc]
    hz ▸ hu ▸ TreeCtx.step r hr hsplit l (m.comp c₂) r'

/-- Size of a composed context equals the sum of the two context sizes. -/
private theorem TreeCtx.size_comp {g : ContextFreeGrammar T} {hole mid root : Symbol T g.NT}
    {u₁ z₁ u₂ z₂ : List T} (c₁ : TreeCtx g mid root u₁ z₁) (c₂ : TreeCtx g hole mid u₂ z₂) :
    (c₁.comp c₂).size = c₁.size + c₂.size := by
  induction c₁ with
  | here =>
    simp only [TreeCtx.comp, TreeCtx.size, Nat.zero_add]
    exact eqRec_apply (TreeCtx g hole mid _) (fun _ => TreeCtx.size) _ _
  | step r hr hsplit l m r' ih =>
    simp only [TreeCtx.comp, TreeCtx.size]
    rw [eqRec_apply (TreeCtx g hole _ _) (fun _ => TreeCtx.size),
      eqRec_apply (fun a => TreeCtx g hole _ a _) (fun _ => TreeCtx.size)]
    simp only [TreeCtx.size, ih]
    omega

/-- Iterating a loop context `k` times yields `k`-fold pumped prefix and suffix. -/
private def TreeCtx.iter {g : ContextFreeGrammar T} {s : Symbol T g.NT} {v y : List T}
    (d : TreeCtx g s s v y) :
    (k : ℕ) → TreeCtx g s s (List.replicate k v).flatten (List.replicate k y).flatten
  | 0 => .here
  | k + 1 =>
    have h1 : v ++ (List.replicate k v).flatten = (List.replicate (k + 1) v).flatten := by
      simp [List.replicate_succ]
    have h2 : (List.replicate k y).flatten ++ y = (List.replicate (k + 1) y).flatten := by
      simp [List.replicate_succ']
    h2 ▸ h1 ▸ d.comp (d.iter k)

/-- Maximum branching factor of `g` (at least `2` so `M ^ h` is strictly increasing in `h`). -/
private def maxRhsLen (g : ContextFreeGrammar T) : ℕ :=
  max 2 (g.rules.sup fun r => r.output.length)

private theorem two_le_maxRhsLen (g : ContextFreeGrammar T) : 2 ≤ maxRhsLen g :=
  le_max_left _ _

private theorem rhsLen_le_maxRhsLen {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : r.output.length ≤ maxRhsLen g :=
  le_trans (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr)
    (le_max_right _ _)

mutual

/-- Yield length of a derivation tree is bounded by `maxRhsLen g ^ t.height`. -/
private theorem ParseTree.length_le_pow_height {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    {w : List T} : (t : ParseTree g s w) → w.length ≤ maxRhsLen g ^ t.height
  | .leaf _ => by simp [ParseTree.height]
  | .node r hr ch => by
    have hch := ch.length_le_length_mul_pow_height
    have hlen : r.output.length ≤ maxRhsLen g := rhsLen_le_maxRhsLen hr
    have hmul : r.output.length * maxRhsLen g ^ ch.height ≤
        maxRhsLen g * maxRhsLen g ^ ch.height := Nat.mul_le_mul_right _ hlen
    calc w.length ≤ r.output.length * maxRhsLen g ^ ch.height := hch
      _ ≤ maxRhsLen g * maxRhsLen g ^ ch.height := hmul
      _ = maxRhsLen g ^ (1 + ch.height) := by rw [Nat.add_comm, pow_succ']

/-- Yield length of a forest is bounded by `ss.length * maxRhsLen g ^ f.height`. -/
private theorem ParseForest.length_le_length_mul_pow_height {g : ContextFreeGrammar T}
    {ss : List (Symbol T g.NT)} {w : List T} :
    (f : ParseForest g ss w) → w.length ≤ ss.length * maxRhsLen g ^ f.height
  | .nil => by simp [ParseForest.height]
  | .cons t ts => by
    have hM : 1 ≤ maxRhsLen g := le_trans (by decide) (two_le_maxRhsLen g)
    have ht : _ ≤ maxRhsLen g ^ max t.height ts.height :=
      le_trans t.length_le_pow_height (Nat.pow_le_pow_right hM (le_max_left _ _))
    have hts : _ ≤ _ * maxRhsLen g ^ max t.height ts.height :=
      le_trans ts.length_le_length_mul_pow_height
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_right _ _)))
    simp only [List.length_append, List.length_cons, ParseForest.height, Nat.succ_mul]
    linarith

end

/-- Split a nonempty-height forest at a child achieving its maximum height. -/
private theorem ParseForest.exists_max_child {g : ContextFreeGrammar T}
    {ss : List (Symbol T g.NT)} {w : List T} :
    (f : ParseForest g ss w) → (hpos : 0 < f.height) →
    ∃ (ss₁ ss₂ : List (Symbol T g.NT)) (s : Symbol T g.NT) (wl wt wr : List T)
      (_hss : ss = ss₁ ++ s :: ss₂) (_hw : w = wl ++ wt ++ wr)
      (l : ParseForest g ss₁ wl) (t : ParseTree g s wt) (r : ParseForest g ss₂ wr),
      t.height = f.height ∧ f.size = l.size + t.size + r.size
  | .nil, hpos => by simp [ParseForest.height] at hpos
  | @ParseForest.cons _ _ s ss' w₁ w₂ t ts, hpos => by
    simp only [ParseForest.height] at hpos ⊢
    by_cases hle : ts.height ≤ t.height
    · refine ⟨[], ss', s, [], w₁, w₂, rfl, by simp, .nil, t, ts, (max_eq_left hle).symm, ?_⟩
      simp [ParseForest.size]
    · have hts_pos : 0 < ts.height := by omega
      obtain ⟨ss₁, ss₂, s', wl, wt, wr, rfl, rfl, l, t', r', hth, hsz⟩ :=
        ts.exists_max_child hts_pos
      refine ⟨s :: ss₁, ss₂, s', w₁ ++ wl, wt, wr, by simp, by simp [List.append_assoc],
        .cons t l, t', r', ?_, ?_⟩
      · rw [hth, max_eq_right (le_of_not_ge hle)]
      · simp [ParseForest.size, hsz, Nat.add_assoc]

/-- Any tree of height at least `h ≥ 1` contains a subtree of exact height `h`. -/
private theorem exists_subtree_height_eq {g : ContextFreeGrammar T} :
    ∀ n {root : Symbol T g.NT} {w : List T} (t : ParseTree g root w),
      t.size = n → ∀ {h : ℕ}, 1 ≤ h → h ≤ t.height →
      ∃ (s : Symbol T g.NT) (u w' z : List T) (c : TreeCtx g s root u z) (t₀ : ParseTree g s w'),
        t₀.height = h ∧ w = u ++ w' ++ z ∧ t.size = c.size + t₀.size := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro root w t hsz h h1 hh
    cases t with
    | leaf a =>
      simp [ParseTree.height] at hh
      omega
    | @node r hr w ch =>
      by_cases heq : 1 + ch.height = h
      · exact ⟨.nonterminal r.input, [], w, [], .here, .node r hr ch, heq, by simp,
          by simp [TreeCtx.size]⟩
      · have hle : h ≤ ch.height := by simp only [ParseTree.height] at hh; omega
        have hpos : 0 < ch.height := by omega
        obtain ⟨ss₁, ss₂, s, wl, wt, wr, hsplit, rfl, l, tc, r', hth, hchsz⟩ :=
          ch.exists_max_child hpos
        have htc_lt : tc.size < n := by
          subst hsz; simp only [ParseTree.size]; omega
        obtain ⟨s₀, u₀, w', z₀, c₀, t₀, ht₀h, rfl, htcsz⟩ :=
          ih tc.size htc_lt tc rfl h1 (hth ▸ hle)
        refine ⟨s₀, wl ++ u₀, w', z₀ ++ wr, .step r hr hsplit l c₀ r', t₀, ht₀h,
          by simp [List.append_assoc], ?_⟩
        simp only [ParseTree.size, TreeCtx.size]
        omega

open Classical in
/-- Finite set of nonterminals appearing on the left-hand side of a rule of `g`. -/
private noncomputable def usedNT (g : ContextFreeGrammar T) : Finset g.NT :=
  g.rules.image (·.input)

/-- Pigeonhole search along a max-height spine of `t`: if `seen ⊆ usedNT g` and
`(usedNT g).card < seen.card + t.height`, then either a subtree of `t` has root in `seen`,
or `t` itself contains a proper nonterminal repeat `(c, d, t₂)`. -/
private theorem find_repeat {g : ContextFreeGrammar T} :
    ∀ n {s : Symbol T g.NT} {w : List T} (t : ParseTree g s w),
      t.size = n → ∀ (seen : Finset g.NT),
      seen ⊆ usedNT g → (usedNT g).card < seen.card + t.height →
      (∃ A ∈ seen, ∃ u x z, ∃ (c : TreeCtx g (.nonterminal A) s u z)
          (t₂ : ParseTree g (.nonterminal A) x),
          w = u ++ x ++ z ∧ t.size = c.size + t₂.size) ∨
      (∃ A u v x y z, ∃ (c : TreeCtx g (.nonterminal A) s u z)
          (d : TreeCtx g (.nonterminal A) (.nonterminal A) v y)
          (t₂ : ParseTree g (.nonterminal A) x),
          0 < d.size ∧ w = u ++ v ++ x ++ y ++ z ∧ t.size = c.size + d.size + t₂.size) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s w t hsz seen hseen hh
    cases t with
    | leaf a =>
      have hcard := Finset.card_le_card hseen
      simp only [ParseTree.height, Nat.add_zero] at hh
      omega
    | @node r hr w ch =>
      by_cases hmem : r.input ∈ seen
      · exact Or.inl ⟨r.input, hmem, [], w, [], .here, .node r hr ch, by simp,
          by simp [TreeCtx.size]⟩
      · have hsub : insert r.input seen ⊆ usedNT g := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_image_of_mem _ hr
          · exact hseen hx
        have hcard_ins : (insert r.input seen).card = seen.card + 1 :=
          Finset.card_insert_of_notMem hmem
        have hle_used := Finset.card_le_card hsub
        simp only [ParseTree.height] at hh
        have hch_pos : 0 < ch.height := by omega
        obtain ⟨ss₁, ss₂, s', wl, wt, wr, hsplit, rfl, l, tc, r', hth, hchsz⟩ :=
          ch.exists_max_child hch_pos
        have htc_lt : tc.size < n := by subst hsz; simp only [ParseTree.size]; omega
        have htc_hh : (usedNT g).card < (insert r.input seen).card + tc.height := by omega
        rcases ih tc.size htc_lt tc rfl (insert r.input seen) hsub htc_hh with
          ⟨B, hB, u', x, z', c', t₂, rfl, htcsz⟩ |
          ⟨B, u', v, x, y, z', c', d, t₂, hdpos, rfl, htcsz⟩
        · rcases Finset.mem_insert.mp hB with rfl | hBseen
          · refine Or.inr ⟨r.input, [], wl ++ u', x, z' ++ wr, [], .here,
              .step r hr hsplit l c' r', t₂, ?_, by simp [List.append_assoc], ?_⟩
            · simp only [TreeCtx.size]; omega
            · simp only [ParseTree.size, TreeCtx.size]; omega
          · refine Or.inl ⟨B, hBseen, wl ++ u', x, z' ++ wr,
              .step r hr hsplit l c' r', t₂, by simp [List.append_assoc], ?_⟩
            simp only [ParseTree.size, TreeCtx.size]; omega
        · refine Or.inr ⟨B, wl ++ u', v, x, y, z' ++ wr,
            .step r hr hsplit l c' r', d, t₂, hdpos, by simp [List.append_assoc], ?_⟩
          simp only [ParseTree.size, TreeCtx.size]; omega

/-- **Bar-Hillel pumping lemma for context-free grammars** [BarHillelPerlesShamir1961]:
every context-free grammar `g` admits a pumping length `p ≥ 1` such that every word `w ∈ g.language`
of length at least `p` splits as `w = u ++ v ++ x ++ y ++ z` with `|v x y| ≤ p`, `v ++ y ≠ []`,
and `u ++ v^k ++ x ++ y^k ++ z ∈ g.language` for all `k : ℕ`. -/
theorem _root_.Cslib.ForMathlib.ContextFreeGrammar.pumping_lemma (g : ContextFreeGrammar T) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ g.language, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        (v ++ x ++ y).length ≤ p ∧
        v ++ y ≠ [] ∧
        ∀ k : ℕ, u ++ (List.replicate k v).flatten ++ x ++
          (List.replicate k y).flatten ++ z ∈ g.language := by
  classical
  let m := (usedNT g).card
  let M := maxRhsLen g
  let p := M ^ (m + 1)
  have hM2 : 2 ≤ M := two_le_maxRhsLen g
  have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  refine ⟨p, hp1, fun w hw hlen => ?_⟩
  have hex : ∃ n : ℕ, Nonempty {t : ParseTree g (.nonterminal g.initial) w // t.size = n} := by
    obtain ⟨t⟩ := exists_parseTree_of_derives hw
    exact ⟨t.size, ⟨⟨t, rfl⟩⟩⟩
  let nMin := Nat.find hex
  obtain ⟨⟨t, ht_sz⟩⟩ := Nat.find_spec hex
  have hmin : ∀ t' : ParseTree g (.nonterminal g.initial) w, t.size ≤ t'.size :=
    fun t' => ht_sz ▸ Nat.find_min' hex ⟨⟨t', rfl⟩⟩
  have ht_height : m + 1 ≤ t.height := by
    by_contra hlt
    have hle : t.height ≤ m := by omega
    have hpow_le : M ^ t.height ≤ M ^ m := Nat.pow_le_pow_right (by omega) hle
    have hpow_lt : M ^ m < M ^ (m + 1) := by
      rw [pow_succ]
      have hpos : 0 < M ^ m := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      nlinarith
    have hbound := t.length_le_pow_height
    change w.length ≤ M ^ t.height at hbound
    omega
  obtain ⟨s₀, u₁, w₀, z₁, c₁, t₀, ht₀_h, rfl, ht_eq₁⟩ :=
    exists_subtree_height_eq t.size t rfl (h := m + 1) (by omega) ht_height
  have hrep := find_repeat t₀.size t₀ rfl ∅ (Finset.empty_subset _) (by simp [ht₀_h, m])
  rcases hrep with ⟨A, hA, -⟩ | ⟨A, u₂, v, x, y, z₂, c₂, d, t₂, hd_pos, rfl, ht₀_eq⟩
  · exact absurd hA (Finset.notMem_empty _)
  · refine ⟨u₁ ++ u₂, v, x, y, z₂ ++ z₁, by simp [List.append_assoc], ?_, ?_, ?_⟩
    · have hw₀_le : (u₂ ++ v ++ x ++ y ++ z₂).length ≤ p := by
        have hb := t₀.length_le_pow_height
        rwa [ht₀_h] at hb
      simp only [List.length_append] at hw₀_le ⊢
      omega
    · intro hvy
      obtain ⟨hv, hy⟩ := List.append_eq_nil_iff.mp hvy
      subst hv hy
      let t_small := (c₁.comp c₂).plug t₂
      have hw_eq : (u₁ ++ u₂) ++ x ++ (z₂ ++ z₁) =
          u₁ ++ (u₂ ++ [] ++ x ++ [] ++ z₂) ++ z₁ := by simp [List.append_assoc]
      have hsz_small : t_small.size < t.size := by
        rw [TreeCtx.size_plug, TreeCtx.size_comp]
        omega
      have hmin' := hmin (hw_eq ▸ t_small)
      rw [eqRec_apply (ParseTree g _) (fun _ => ParseTree.size)] at hmin'
      omega
    · intro k
      have hder := ((c₁.comp c₂).plug ((d.iter k).plug t₂)).derives
      simpa [ContextFreeGrammar.mem_language_iff, List.append_assoc] using hder

end Pumping

end ContextFreeGrammar

namespace Cslib.ForMathlib.Language

/-- **Bar-Hillel pumping lemma for context-free languages** [BarHillelPerlesShamir1961]. -/
theorem IsContextFree.pumping_lemma {T : Type*} {L : _root_.Language T} (hL : L.IsContextFree) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        (v ++ x ++ y).length ≤ p ∧
        v ++ y ≠ [] ∧
        ∀ k : ℕ, u ++ (List.replicate k v).flatten ++ x ++
          (List.replicate k y).flatten ++ z ∈ L := by
  obtain ⟨g, rfl⟩ := hL
  exact Cslib.ForMathlib.ContextFreeGrammar.pumping_lemma g

end Cslib.ForMathlib.Language

namespace Cslib.Language

variable {T : Type*}

/-- The unary power-of-two language `{a^{2^n} | n ∈ ℕ}`. -/
@[expose] def pow2 (a : T) : _root_.Language T :=
  { w | ∃ n : ℕ, w = List.replicate (2 ^ n) a }

/-- The language `{a^{2^n} | n ∈ ℕ}` is not context-free. -/
theorem not_isContextFree_pow2 (a : T) : ¬ (pow2 a).IsContextFree := by
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := Cslib.ForMathlib.Language.IsContextFree.pumping_lemma hcf
  have hlt : p < 2 ^ p := Nat.lt_two_pow_self
  have hmem : List.replicate (2 ^ p) a ∈ pow2 a := ⟨p, rfl⟩
  have hlen : p ≤ (List.replicate (2 ^ p) a).length := by simp; omega
  obtain ⟨u, v, x, y, z, hw, hvxy, hvy, hk⟩ := hpump _ hmem hlen
  obtain ⟨n, hn⟩ := hk 2
  have hlen_w : u.length + v.length + x.length + y.length + z.length = 2 ^ p := by
    have := congrArg List.length hw
    simpa [List.length_append, Nat.add_assoc] using this.symm
  have hlen_2 : u.length + (v.length + v.length) + x.length + (y.length + y.length) + z.length =
      2 ^ n := by
    have := congrArg List.length hn
    simpa [List.replicate_succ, List.length_append, Nat.add_assoc] using this
  have hvy_pos : 1 ≤ v.length + y.length := by
    have := List.length_pos_of_ne_nil hvy
    simp only [List.length_append] at this; omega
  have hvy_le : v.length + y.length ≤ p := by
    simp only [List.length_append] at hvxy; omega
  have hgt : 2 ^ p < 2 ^ n := by omega
  have hlt2 : 2 ^ n < 2 ^ (p + 1) := by rw [pow_succ]; omega
  have hpn : p + 1 ≤ n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  have hge : 2 ^ (p + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hpn
  omega

/-- The language `{a^n b^n a^n | n ≥ 1}` over two letters. -/
@[expose] def aba (a b : T) : _root_.Language T :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b ++ List.replicate n a }

/-- For distinct letters `a ≠ b`, `{a^n b^n a^n | n ≥ 1}` is not context-free. -/
theorem not_isContextFree_aba {a b : T} (hab : a ≠ b) : ¬ (aba a b).IsContextFree := by
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := Cslib.ForMathlib.Language.IsContextFree.pumping_lemma hcf
  let w := List.replicate p a ++ List.replicate p b ++ List.replicate p a
  have hlen : p ≤ w.length := by simp [w]
  obtain ⟨u, v, x, y, z, hw, hvxy, hvy, hk⟩ := hpump w ⟨p, hp1, rfl⟩ hlen
  obtain ⟨m, hm1, hm⟩ := hk 0
  clear hk
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at hm
  have hlen_w : u.length + v.length + x.length + y.length + z.length = 3 * p := by
    have := congrArg List.length hw
    simp only [w, List.length_append, List.length_replicate] at this
    omega
  have hlen_0 : u.length + x.length + z.length = 3 * m := by
    have := congrArg List.length hm
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hvy_pos : 1 ≤ v.length + y.length := by
    have := List.length_pos_of_ne_nil hvy
    simp only [List.length_append] at this
    omega
  have hmlt : m < p := by omega
  wlog hu : p ≤ u.length generalizing u v x y z
  · have hrev : ∀ n : ℕ, (List.replicate n a ++ List.replicate n b ++ List.replicate n a).reverse =
        List.replicate n a ++ List.replicate n b ++ List.replicate n a := fun n => by
      simp [List.append_assoc]
    have hw' : w = z.reverse ++ y.reverse ++ x.reverse ++ v.reverse ++ u.reverse := by
      have := congrArg List.reverse hw
      simpa [w, hrev, List.append_assoc] using this
    have hm' : z.reverse ++ x.reverse ++ u.reverse =
        List.replicate m a ++ List.replicate m b ++ List.replicate m a := by
      have := congrArg List.reverse hm
      simpa [hrev, List.append_assoc] using this
    exact this z.reverse y.reverse x.reverse v.reverse u.reverse hw'
      (by simp only [List.length_append, List.length_reverse] at hvxy ⊢; omega)
      (by intro h; simp only [List.append_eq_nil_iff, List.reverse_eq_nil_iff] at h
          exact hvy (by simp [h.1, h.2]))
      hm' (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
      (by simp only [List.length_reverse]; omega)
      (by simp only [List.length_append] at hvxy; simp only [List.length_reverse]; omega)
  have hget_w : w[m]'(by simp [w]; omega) = a := by
    simp only [w, List.append_assoc]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hget_u : u[m]'(by omega) = a := by
    have h1 : (u ++ v ++ x ++ y ++ z)[m]'(by simp; omega) = u[m]'(by omega) := by
      simp only [List.append_assoc]
      rw [List.getElem_append_left (by omega)]
    rw [← h1]
    simpa [hw] using hget_w
  have hget_0 : (u ++ x ++ z)[m]'(by simp; omega) = b := by
    have h2 : (List.replicate m a ++ List.replicate m b ++ List.replicate m a)[m]'(by simp; omega)
        = b := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_replicate]
    simpa [hm] using h2
  have hget_0' : (u ++ x ++ z)[m]'(by simp; omega) = u[m]'(by omega) := by
    simp only [List.append_assoc]
    rw [List.getElem_append_left (by omega)]
  exact hab (hget_u.symm.trans (hget_0'.symm.trans hget_0))

/-- When the middle letter differs from both outer letters, the language
`{aⁿbⁿcⁿ | n ≥ 1}` is not context-free. -/
theorem not_isContextFree_anbncn {a b c : T} (hab : a ≠ b) (hbc : b ≠ c) :
    ¬ Language.IsContextFree ({w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} : _root_.Language T) := by
  classical
  intro h
  let f (x : T) : Bool := decide (x = b)
  have hmap := _root_.Language.IsContextFree.map f h
  have mapped : _root_.Language.map f ({w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} : _root_.Language T) =
      aba false true := by
    ext w
    change (∃ u, (∃ n, u = List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
      List.replicate (n + 1) c) ∧ u.map f = w) ↔ _
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, by omega, by simp [f, hab, hbc.symm]⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine ⟨_, ⟨m, rfl⟩, ?_⟩
      simp [f, hab, hbc.symm, Nat.add_comm]
  rw [mapped] at hmap
  exact not_isContextFree_aba Bool.false_ne_true hmap

end Cslib.Language
