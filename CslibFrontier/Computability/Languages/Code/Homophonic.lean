/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.LanguageHom
public import CslibFrontier.Computability.Languages.EqualitySet
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Fintype.Option
import CslibFrontier.Foundations.Data.List.Forall2

/-!
# Unique decodability of finite homophonic codes is decidable

A *homophonic encoding* `f` of an alphabet `X` into an alphabet `Y` assigns to every source symbol
a set of codewords. A source word is encoded by encoding each of its symbols independently and
nondeterministically and concatenating the results [JurgensenKonstantinidis1997, §5, p. 541].
Following Definition 5.1 (p. 541) for finite words, the `f`-encodings of `x` are the words
`y = w₁ ⋯ wₙ` with `wᵢ ∈ f xᵢ`, that is, the members of `Language.substWord f x`.
Definition 5.3 (p. 543) calls `f` *uniquely `*`-decodable* if every word has at most one source
word that it encodes (`IsUniquelyDecodable f`).

Theorem 5.3 (p. 545, citing [117]) states that unique `*`-decodability is decidable when every
`f x` is finite. The chapter does not contain a proof; this module gives its own.

The property does not reduce to the code property of the set of all codewords. For example
`f a = {0, 01}`, `f b = {12, 2}` is uniquely decodable, but `0 · 12 = 01 · 2` shows that
`{0, 01, 12, 2}` is not a code. Unique decodability only requires that the two factorizations
carry the same source symbols.

## Proof sketch

A pair of labelled factorizations of the same word is written as one word over the letters
`PairLetter X Y`, which carry a letter of `Y` and one optional label per track. Each track marks
the last letter of every factor with the source symbol of that factor. A finite automaton
(`labeledPairDFA f`) checks that both tracks are valid labelled factorizations. The two label
sequences are the outputs of the run; `f` is uniquely decodable iff no codeword is empty and
every accepted run has equal outputs.

Equality of the outputs is not a regular condition, because the two label tracks may drift apart
without bound. We show instead that it suffices to check runs of length `< 2N`, where `N` is the
number of automaton states. The argument is the classical delay argument for functionality of
transducers. Choose for every reachable state a run of length
`< N` that reaches it. If all short runs have equal outputs, then by induction along any accepted
run, its prefix has the same *delay* (the unmatched part of the outputs) as the chosen
representative of its state. A short completion shows this, because a delay is determined by any
completion that balances it. The bounded check is computed by a saturation over pairs of a state
and an overflow word (`Cslib.Language.Overflow`, `reachConfigs`). States in which a track is
dead are pruned, which keeps the search small on small inputs.

## Main definitions

* `Cslib.Language.Homophonic.IsUniquelyDecodable`: Definition 5.3 for `η = *`.
* `Cslib.Language.Homophonic.PairLetter`: a letter carrying one optional label per track.
* `Cslib.Language.Homophonic.labeledPairDFA`: the automaton of pairs of labelled factorizations.
* `Cslib.Language.Homophonic.encodingBound`: the length bound `2 · (|codePrefixes f| + 1)²`.
* `Cslib.Language.Homophonic.reachConfigs`: bounded saturation of states and output delays.

## Main results

* `Cslib.Language.Homophonic.isUniquelyDecodable_iff_length_lt`: for finite `f`, unique
  decodability is determined by words shorter than the computable bound `encodingBound f`.
* `Cslib.Language.Homophonic.isUniquelyDecodable_iff_reachConfigs`: the characterization behind
  the decision procedure.
* `Cslib.Language.Homophonic.instDecidableIsUniquelyDecodable`: Theorem 5.3.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language.Homophonic

universe u v w

/-! ### Encodings determined by a relation -/

section Definitions

variable {α : Type u} {β : Type v}

/-- `f` is *uniquely `*`-decodable* [JurgensenKonstantinidis1997, Definition 5.3, p. 543, case
`η = *`]: every word that is an `f`-encoding is the `f`-encoding of exactly one source word. The
relation `f ⊆ X × Y*` is given as the substitution `a ↦ {w | (a, w) ∈ f}`, and the `f`-encodings of
`x` (Definition 5.1, p. 541, finite words: `y = w₁ ⋯ wₙ` with `wᵢ ∈ f xᵢ`) are the members of
`Language.substWord f x` (see `Language.mem_substWord_iff`). -/
@[expose] def IsUniquelyDecodable (f : α → Language β) : Prop :=
  ∀ ⦃x₁ x₂ : List α⦄ ⦃y : List β⦄, y ∈ Language.substWord f x₁ → y ∈ Language.substWord f x₂ →
    x₁ = x₂

end Definitions

/-! ### Short runs determine the outputs of a finite transducer -/

section Bounded

variable {Γ : Type u} {σ : Type v} {γ : Type w} (D : DFA Γ σ) (o₁ o₂ : Γ → Option γ)

private theorem exists_short_evalFrom [Fintype σ] (s : σ) (x : List Γ) :
    ∃ x', x'.length < Fintype.card σ ∧ D.evalFrom s x' = D.evalFrom s x := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hlen : Fintype.card σ ≤ x.length
    · obtain ⟨q, a, b, c, rfl, -, hb, ha, -, hc⟩ := D.evalFrom_split hlen rfl
      have hbl : 0 < b.length := List.length_pos_iff.mpr hb
      obtain ⟨x', hx', he⟩ :=
        ih (a ++ c).length (by simp only [List.length_append] at hn ⊢; omega) (a ++ c) rfl
      have hac : D.evalFrom s (a ++ c) = D.evalFrom q c := by rw [DFA.evalFrom_of_append, ha]
      exact ⟨x', hx', by rw [he, hac, hc]⟩
    · exact ⟨x, by omega, rfl⟩

/-- An overflow is determined by any completion that balances it. -/
private theorem ofPair_eq_of_append_eq [DecidableEq γ] {p₁ p₂ q₁ q₂ s t : List γ}
    (hp : p₁ ++ s = p₂ ++ t) (hq : q₁ ++ s = q₂ ++ t) :
    Overflow.ofPair p₁ p₂ = Overflow.ofPair q₁ q₂ := by
  have hp' := Overflow.ofPair_eq_some_zero_iff.mpr hp
  have hq' := Overflow.ofPair_eq_some_zero_iff.mpr hq
  rw [Overflow.ofPair_append] at hp' hq'
  obtain ⟨d₁, hd₁, h₁⟩ := Option.bind_eq_some_iff.mp hp'
  obtain ⟨d₂, hd₂, h₂⟩ := Option.bind_eq_some_iff.mp hq'
  rw [hd₁, hd₂, Overflow.eq_of_step_eq_some_zero h₁ h₂]

/-- If every accepted run shorter than twice the number of states has equal outputs, then every
accepted run has equal outputs. -/
private theorem forall_filterMap_eq_of_short [Fintype σ]
    (h : ∀ z ∈ D.accepts, z.length < 2 * Fintype.card σ → z.filterMap o₁ = z.filterMap o₂)
    {z : List Γ} (hz : z ∈ D.accepts) : z.filterMap o₁ = z.filterMap o₂ := by
  classical
  choose rep hrepl hreps using fun u : List Γ => exists_short_evalFrom D D.start u
  replace hreps : ∀ u, D.eval (rep u) = D.eval u := hreps
  have hcomp : ∀ u v, u ++ v ∈ D.accepts → ∃ g : List Γ, g.length < Fintype.card σ ∧
      ∀ r, D.eval r = D.eval u → r ++ g ∈ D.accepts := by
    intro u v huv
    obtain ⟨g, hg, hge⟩ := exists_short_evalFrom D (D.eval u) v
    refine ⟨g, hg, fun r hr => ?_⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, hr, hge, DFA.eval,
      ← DFA.evalFrom_of_append]
    exact huv
  have hbal : ∀ r g : List Γ, r.length < Fintype.card σ → g.length < Fintype.card σ →
      r ++ g ∈ D.accepts →
        r.filterMap o₁ ++ g.filterMap o₁ = r.filterMap o₂ ++ g.filterMap o₂ := by
    intro r g hr hg hrg
    simpa only [List.filterMap_append] using h _ hrg (by simp only [List.length_append]; omega)
  have key : ∀ u v, u ++ v ∈ D.accepts → Overflow.ofPair (u.filterMap o₁) (u.filterMap o₂) =
      Overflow.ofPair ((rep u).filterMap o₁) ((rep u).filterMap o₂) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro v hv
      obtain ⟨g, hg, hga⟩ := hcomp [] v hv
      exact ofPair_eq_of_append_eq (hbal [] g (by simp; omega) hg (hga [] rfl))
        (hbal _ g (hrepl _) hg (hga _ (hreps _)))
    | append_singleton u c ih =>
      intro v hv
      have hu := ih (c :: v) (by simpa using hv)
      obtain ⟨g, hg, hga⟩ := hcomp (u ++ [c]) v hv
      have hstep : D.eval (rep u ++ [c]) = D.eval (u ++ [c]) := by
        rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hreps]
      have h₁ := hbal (rep (u ++ [c])) g (hrepl _) hg (hga _ (hreps _))
      have h₂ : (rep u ++ [c]).filterMap o₁ ++ g.filterMap o₁ =
          (rep u ++ [c]).filterMap o₂ ++ g.filterMap o₂ := by
        have := h _ (hga _ hstep)
          (by have := hrepl u; simp only [List.length_append, List.length_singleton]; omega)
        simpa only [List.filterMap_append] using this
      rw [List.filterMap_append, List.filterMap_append, Overflow.ofPair_append, hu,
        ← Overflow.ofPair_append, ← List.filterMap_append, ← List.filterMap_append]
      exact ofPair_eq_of_append_eq h₂ h₁
  have hr : rep z ∈ D.accepts := by rw [DFA.mem_accepts, hreps]; exact hz
  have hz' := key z [] (by simpa using hz)
  rw [Overflow.ofPair_eq_some_zero_iff.mpr (h _ hr (by have := hrepl z; omega))] at hz'
  exact Overflow.ofPair_eq_some_zero_iff.mp hz'

end Bounded

/-! ### Bounded saturation of states and output delays -/

section Configs

variable {Γ : Type u} {σ : Type v} {γ : Type w} [DecidableEq σ] [DecidableEq γ]
  (D : DFA Γ σ) (o₁ o₂ : Γ → Option γ)

/-- One step on a configuration: a state of `D` and the normalized delay between the outputs. -/
@[expose] def configStep (c : σ × Option (Overflow γ)) (x : Γ) :
    σ × Option (Overflow γ) :=
  (D.step c.1 x, c.2.bind fun d => d.step (o₁ x).toList (o₂ x).toList)

/-- The configurations reached by runs of length at most `k` over the letters `G` that only
pass through states satisfying `live`. -/
@[expose] def reachConfigs (live : σ → Bool) (G : Finset Γ) (k : ℕ) :
    Finset (σ × Option (Overflow γ)) :=
  DFA.finsetClosure
    (fun S => S ∪ S.biUnion fun c => (G.image (configStep D o₁ o₂ c)).filter (live ·.1)) k
    (({(D.start, some .zero)} : Finset _).filter (live ·.1))

omit [DecidableEq σ] in
private theorem configStep_eval (z : List Γ) (x : Γ) :
    configStep D o₁ o₂ (D.eval z, Overflow.ofPair (z.filterMap o₁) (z.filterMap o₂)) x =
      (D.eval (z ++ [x]),
        Overflow.ofPair ((z ++ [x]).filterMap o₁) ((z ++ [x]).filterMap o₂)) := by
  have ho : ∀ o : Γ → Option γ, [x].filterMap o = (o x).toList := fun o => by
    cases h : o x <;> simp [h]
  rw [configStep, DFA.eval_append_singleton, List.filterMap_append, List.filterMap_append, ho,
    ho, Overflow.ofPair_append]

/-- A configuration is reached iff it is the state and normalized output delay of a run of length
at most `k` over the letters `G` all of whose prefixes end in `live` states. -/
theorem mem_reachConfigs_iff (live : σ → Bool) (G : Finset Γ) (k : ℕ)
    (c : σ × Option (Overflow γ)) :
    c ∈ reachConfigs D o₁ o₂ live G k ↔ ∃ z : List Γ, z.length ≤ k ∧ (∀ x ∈ z, x ∈ G) ∧
      (∀ u, u <+: z → live (D.eval u)) ∧
        c = (D.eval z, Overflow.ofPair (z.filterMap o₁) (z.filterMap o₂)) := by
  rw [reachConfigs, DFA.finsetClosure_eq_iterate]
  induction k generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_filter, Finset.mem_singleton, Nat.le_zero,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, hl⟩
      exact ⟨[], rfl, by simp, fun u hu => by simpa [List.prefix_nil.mp hu] using hl,
        by simp⟩
    · rintro ⟨z, rfl, -, hl, rfl⟩
      exact ⟨by simp, hl [] List.prefix_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (hc | ⟨c', hc', ⟨x, hx, rfl⟩, hl⟩)
      · obtain ⟨z, hz, hG, hlz, rfl⟩ := (ih c).mp hc
        exact ⟨z, by omega, hG, hlz, rfl⟩
      · obtain ⟨z, hz, hG, hlz, rfl⟩ := (ih c').mp hc'
        rw [configStep_eval] at hl ⊢
        refine ⟨z ++ [x], by simp only [List.length_append, List.length_singleton]; omega,
          fun y hy => ?_, fun u hu => ?_, rfl⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact hG y hy
          · exact List.mem_singleton.mp hy ▸ hx
        · rcases List.prefix_concat_iff.mp hu with rfl | hu
          · exact hl
          · exact hlz u hu
    · rintro ⟨z, hz, hG, hlz, rfl⟩
      rcases Nat.lt_or_ge z.length (k + 1) with hlt | hge
      · exact Or.inl ((ih _).mpr ⟨z, by omega, hG, hlz, rfl⟩)
      obtain ⟨z', x, rfl⟩ : ∃ z' x, z = z' ++ [x] := by
        refine ⟨z.dropLast, z.getLast (List.ne_nil_of_length_pos (by omega)), ?_⟩
        exact (List.dropLast_append_getLast _).symm
      refine Or.inr ⟨_, (ih _).mpr ⟨z',
        by simp only [List.length_append, List.length_singleton] at hz; omega,
        fun y hy => hG y (by simp [hy]),
        fun u hu => hlz u (hu.trans (List.prefix_append _ _)), rfl⟩,
        ⟨x, hG x (by simp), configStep_eval D o₁ o₂ z' x⟩, hlz _ List.prefix_rfl⟩

end Configs

/-! ### Labelled factorizations -/

section Labeled

variable {α : Type u} {β : Type v}

/-- A codeword `s` with the source symbol `a` written on its last letter. -/
private def markLabel (a : α) : List β → List (β × Option α)
  | [] => []
  | [b] => [(b, some a)]
  | b :: c :: s => (b, none) :: markLabel a (c :: s)

/-- A labelled factorization written as one word, each factor labelled on its last letter. -/
private def encodeLabeled (L : List (α × List β)) : List (β × Option α) :=
  L.flatMap fun q => markLabel q.1 q.2

private theorem map_fst_markLabel (a : α) : ∀ s : List β, (markLabel a s).map Prod.fst = s
  | [] => rfl
  | [_] => rfl
  | b :: c :: s => by simp [markLabel, map_fst_markLabel a (c :: s)]

private theorem filterMap_snd_markLabel (a : α) :
    ∀ s : List β, s ≠ [] → (markLabel a s).filterMap Prod.snd = [a]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | b :: c :: s, _ => by simp [markLabel, filterMap_snd_markLabel a (c :: s) (by simp)]

private theorem markLabel_cons_of_ne_nil (a : α) (b : β) {s : List β} (hs : s ≠ []) :
    markLabel a (b :: s) = (b, none) :: markLabel a s := by
  obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  rfl

/-- Every factor carries a codeword of its label, and no codeword is empty. -/
private def Valid (f : α → Set (List β)) (L : List (α × List β)) : Prop :=
  ∀ q ∈ L, q.2 ∈ f q.1 ∧ q.2 ≠ []

private theorem map_fst_encodeLabeled (L : List (α × List β)) :
    (encodeLabeled L).map Prod.fst = (L.map Prod.snd).flatten := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [encodeLabeled, List.flatMap_cons, List.map_append, map_fst_markLabel,
      List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

private theorem filterMap_snd_encodeLabeled {f : α → Set (List β)} {L : List (α × List β)}
    (hL : Valid f L) : (encodeLabeled L).filterMap Prod.snd = L.map Prod.fst := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have hq := hL q (by simp)
    simp only [encodeLabeled, List.flatMap_cons, List.filterMap_append,
      filterMap_snd_markLabel _ _ hq.2, List.map_cons, List.singleton_append] at ih ⊢
    rw [ih fun r hr => hL r (by simp [hr])]

private theorem mem_substWord_of_valid {f : α → Set (List β)} {L : List (α × List β)}
    (hL : Valid f L) : (L.map Prod.snd).flatten ∈ Language.substWord f (L.map Prod.fst) := by
  refine Language.mem_substWord_iff.mpr ⟨L.map Prod.snd, ?_, rfl⟩
  induction L with
  | nil => exact .nil
  | cons q L ih => exact .cons (hL q (by simp)).1 (ih fun r hr => hL r (by simp [hr]))

private theorem exists_valid_of_mem_substWord {f : α → Set (List β)} (hf : ∀ a, [] ∉ f a)
    {x : List α} {y : List β} (h : y ∈ Language.substWord f x) :
    ∃ L, Valid f L ∧ L.map Prod.fst = x ∧ (L.map Prod.snd).flatten = y := by
  obtain ⟨ws, hws, rfl⟩ := Language.mem_substWord_iff.mp h
  clear h
  induction hws with
  | nil => exact ⟨[], by simp [Valid], rfl, rfl⟩
  | @cons a w x ws haw _ ih =>
    obtain ⟨L, hL, rfl, hLy⟩ := ih
    refine ⟨(a, w) :: L, ?_, rfl, by simp [hLy]⟩
    exact List.forall_mem_cons.mpr ⟨⟨haw, fun h => hf a (h ▸ haw)⟩, hL⟩

private theorem nil_not_mem_of_isUniquelyDecodable {f : α → Language β} {a : α}
    (h : [] ∈ Language.substWord f [] → [] ∈ Language.substWord f [a] → ([] : List α) = [a]) :
    [] ∉ f a := fun ha =>
  (List.cons_ne_nil a []).symm (h (Language.nil_mem_substWord_iff.mpr nofun)
    (Language.nil_mem_substWord_iff.mpr fun _ hb => List.mem_singleton.mp hb ▸ ha))

/-- A letter of a word carrying two labelled factorizations: the underlying letter and, for each
track, the label of the factor that ends at this letter (`none` inside a factor). -/
structure PairLetter (α : Type u) (β : Type v) where
  /-- The underlying letter. -/
  letter : β
  /-- The label on the first track. -/
  left : Option α
  /-- The label on the second track. -/
  right : Option α
  deriving @[expose] DecidableEq

/-- Two words with the same first components are the two tracks of one word. -/
private theorem exists_tracks :
    ∀ {t₁ t₂ : List (β × Option α)}, t₁.map Prod.fst = t₂.map Prod.fst →
      ∃ z : List (PairLetter α β), z.map (fun x => (x.letter, x.left)) = t₁ ∧
        z.map (fun x => (x.letter, x.right)) = t₂
  | [], [], _ => ⟨[], rfl, rfl⟩
  | (b, l₁) :: t₁, (_, l₂) :: t₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨z, rfl, rfl⟩ := exists_tracks h
    exact ⟨⟨b, l₁, l₂⟩ :: z, rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

end Labeled

/-! ### The automaton of pairs of labelled factorizations -/

section Automaton

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq β]

/-- The proper prefixes of the codewords, together with the empty word. -/
@[expose] def codePrefixes (f : α → Finset (List β)) : Finset (List β) :=
  insert [] (Finset.univ.biUnion fun a => (f a).biUnion fun w => w.inits.toFinset.erase w)

private theorem mem_codePrefixes {f : α → Finset (List β)} {a : α} {u v : List β}
    (h : u ++ v ∈ f a) (hv : v ≠ []) : u ∈ codePrefixes f := by
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩)
  · simpa using hv
  · simp [List.mem_inits]

/-- The empty codeword prefix: the state between two factors. -/
@[expose] def emptyPrefix (f : α → Finset (List β)) : {p // p ∈ codePrefixes f} :=
  ⟨[], Finset.mem_insert_self _ _⟩

/-- The automaton of labelled factorizations: the state is the prefix of the current factor that
has been read so far (`none` is the dead state). A letter labelled `some a` ends the factor, which
must be a codeword of `a`. -/
@[expose] def trackDFA (f : α → Finset (List β)) :
    DFA (β × Option α) (Option {p // p ∈ codePrefixes f}) where
  step s x := s.bind fun p => match x with
    | (b, none) => if h : p.val ++ [b] ∈ codePrefixes f then some ⟨_, h⟩ else none
    | (b, some a) => if p.val ++ [b] ∈ f a then some (emptyPrefix f) else none
  start := some (emptyPrefix f)
  accept := {some (emptyPrefix f)}

/-- The automaton of pairs of labelled factorizations of the same word: a letter `⟨b, l₁, l₂⟩`
carries the letter `b` and the labels of the two tracks. -/
@[expose] def labeledPairDFA (f : α → Finset (List β)) :
    DFA (PairLetter α β)
      (Option {p // p ∈ codePrefixes f} × Option {p // p ∈ codePrefixes f}) :=
  ((trackDFA f).comap fun x => (x.letter, x.left)).inter
    ((trackDFA f).comap fun x => (x.letter, x.right))

/-- The states of `labeledPairDFA f` in which neither track is dead. -/
@[expose] def pairLive (f : α → Finset (List β))
    (q : Option {p // p ∈ codePrefixes f} × Option {p // p ∈ codePrefixes f}) :
    Bool :=
  q.1.isSome && q.2.isSome

/-- The letters that occur in a codeword, paired with all labels. -/
@[expose] def pairLetters [DecidableEq α] (f : α → Finset (List β)) : Finset (PairLetter α β) :=
  (Finset.univ.biUnion fun a => (f a).biUnion fun w => w.toFinset).biUnion fun b =>
    Finset.univ.biUnion fun l => Finset.univ.image fun r => ⟨b, l, r⟩

/-- The length bound: twice the number of states of `labeledPairDFA f`. -/
@[expose] def encodingBound (f : α → Finset (List β)) : ℕ :=
  2 * ((codePrefixes f).card + 1) ^ 2

variable {f : α → Finset (List β)}

private theorem card_states :
    2 * Fintype.card (Option {p // p ∈ codePrefixes f} × Option {p // p ∈ codePrefixes f}) =
      encodingBound f := by
  simp [encodingBound, Fintype.card_option, sq]

private theorem trackDFA_evalFrom_none (t : List (β × Option α)) :
    (trackDFA f).evalFrom none t = none := by
  induction t with
  | nil => rfl
  | cons x t ih => exact ih

private theorem trackDFA_evalFrom_markLabel {a : α} :
    ∀ {s : List β} (p : {p // p ∈ codePrefixes f}), s ≠ [] → p.val ++ s ∈ f a →
      (trackDFA f).evalFrom (some p) (markLabel a s) = (trackDFA f).start
  | [], _, hs, _ => absurd rfl hs
  | [b], p, _, h => by simp [markLabel, trackDFA, DFA.evalFrom, h]
  | b :: c :: s, p, _, h => by
    have hp : p.val ++ [b] ∈ codePrefixes f :=
      mem_codePrefixes (v := c :: s) (by simpa using h) (by simp)
    have := trackDFA_evalFrom_markLabel (s := c :: s) ⟨_, hp⟩ (by simp) (by simpa using h)
    simpa [markLabel, trackDFA, DFA.evalFrom_cons, hp] using this

private theorem trackDFA_evalFrom_encodeLabeled {L : List (α × List β)}
    (hL : Valid (fun a => (f a : Set (List β))) L) :
    (trackDFA f).evalFrom (trackDFA f).start (encodeLabeled L) = (trackDFA f).start := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have hq := hL q (by simp)
    rw [encodeLabeled, List.flatMap_cons, DFA.evalFrom_of_append]
    rw [show (trackDFA f).start = some (emptyPrefix f) from rfl,
      trackDFA_evalFrom_markLabel (emptyPrefix f) hq.2 (by simpa [emptyPrefix] using hq.1)]
    exact ih fun r hr => hL r (by simp [hr])

private theorem exists_of_trackDFA_evalFrom :
    ∀ {t : List (β × Option α)} {p : {p // p ∈ codePrefixes f}},
      (trackDFA f).evalFrom (some p) t = (trackDFA f).start →
      (p.val = [] ∧ t = []) ∨ ∃ a s L, s ≠ [] ∧ p.val ++ s ∈ f a ∧
        Valid (fun a => (f a : Set (List β))) L ∧ t = markLabel a s ++ encodeLabeled L
  | [], p, h => by
    simp only [DFA.evalFrom_nil, trackDFA, emptyPrefix, Option.some.injEq] at h
    exact Or.inl ⟨by rw [h], rfl⟩
  | (b, none) :: t, p, h => by
    rw [DFA.evalFrom_cons] at h
    by_cases hp : p.val ++ [b] ∈ codePrefixes f
    · simp only [trackDFA, Option.bind_some, hp, dite_true] at h
      rcases exists_of_trackDFA_evalFrom h with ⟨hnil, -⟩ | ⟨a, s, L, hs, hf, hL, rfl⟩
      · simp at hnil
      · refine Or.inr ⟨a, b :: s, L, by simp, by simpa using hf, hL, ?_⟩
        rw [markLabel_cons_of_ne_nil a b hs, List.cons_append]
    · simp only [trackDFA, Option.bind_some, hp, dite_false] at h
      exact absurd (trackDFA_evalFrom_none t ▸ h) (by simp)
  | (b, some a) :: t, p, h => by
    rw [DFA.evalFrom_cons] at h
    by_cases hp : p.val ++ [b] ∈ f a
    · simp only [trackDFA, Option.bind_some, hp, ite_true] at h
      refine Or.inr ?_
      rcases exists_of_trackDFA_evalFrom h with ⟨-, rfl⟩ | ⟨a', s, L, hs, hf, hL, rfl⟩
      · exact ⟨a, [b], [], by simp, hp, by simp [Valid], rfl⟩
      · refine ⟨a, [b], (a', s) :: L, by simp, hp, ?_, rfl⟩
        exact List.forall_mem_cons.mpr ⟨⟨by simpa [emptyPrefix] using hf, hs⟩, hL⟩
    · simp only [trackDFA, Option.bind_some, hp, ite_false] at h
      exact absurd (trackDFA_evalFrom_none t ▸ h) (by simp)

private theorem mem_accepts_trackDFA {t : List (β × Option α)} :
    t ∈ (trackDFA f).accepts ↔
      ∃ L, Valid (fun a => (f a : Set (List β))) L ∧ t = encodeLabeled L := by
  constructor
  · intro h
    rcases exists_of_trackDFA_evalFrom (p := emptyPrefix f) h with ⟨-, rfl⟩ |
      ⟨a, s, L, hs, hf, hL, rfl⟩
    · exact ⟨[], by simp [Valid], rfl⟩
    · refine ⟨(a, s) :: L, ?_, rfl⟩
      exact List.forall_mem_cons.mpr ⟨⟨by simpa [emptyPrefix] using hf, hs⟩, hL⟩
  · rintro ⟨L, hL, rfl⟩
    rw [DFA.mem_accepts, DFA.eval, trackDFA_evalFrom_encodeLabeled hL]
    exact Set.mem_singleton _

private theorem mem_accepts_labeledPairDFA {z : List (PairLetter α β)} :
    z ∈ (labeledPairDFA f).accepts ↔ z.map (fun x => (x.letter, x.left)) ∈ (trackDFA f).accepts ∧
      z.map (fun x => (x.letter, x.right)) ∈ (trackDFA f).accepts := by
  rw [labeledPairDFA, DFA.accepts_inter, DFA.accepts_comap, DFA.accepts_comap]
  rfl

/-- One track of an accepted run encodes its labels as a source word of the underlying word. -/
private theorem mem_substWord_of_track {z : List (PairLetter α β)}
    {g : PairLetter α β → Option α}
    (h : z.map (fun x => (x.letter, g x)) ∈ (trackDFA f).accepts) :
    z.map PairLetter.letter ∈
      Language.substWord (fun a => (f a : Set (List β))) (z.filterMap g) := by
  obtain ⟨L, hL, he⟩ := mem_accepts_trackDFA.mp h
  have hy := congrArg (List.map Prod.fst) he
  have hx := congrArg (List.filterMap Prod.snd) he
  rw [List.map_map, map_fst_encodeLabeled] at hy
  rw [List.filterMap_map, filterMap_snd_encodeLabeled hL] at hx
  have hy' : z.map PairLetter.letter = (L.map Prod.snd).flatten := hy
  have hx' : z.filterMap g = L.map Prod.fst := hx
  rw [hy', hx']
  exact mem_substWord_of_valid hL

private theorem mem_substWord_of_mem_accepts {z : List (PairLetter α β)}
    (hz : z ∈ (labeledPairDFA f).accepts) :
    z.map PairLetter.letter ∈
        Language.substWord (fun a => (f a : Set (List β))) (z.filterMap PairLetter.left) ∧
      z.map PairLetter.letter ∈
        Language.substWord (fun a => (f a : Set (List β))) (z.filterMap PairLetter.right) :=
  ⟨mem_substWord_of_track (g := PairLetter.left) (mem_accepts_labeledPairDFA.mp hz).1,
    mem_substWord_of_track (g := PairLetter.right) (mem_accepts_labeledPairDFA.mp hz).2⟩

/-- The semantic characterization: `f` is uniquely decodable iff no codeword is empty and the two
label tracks of every accepted run of `labeledPairDFA f` agree. -/
private theorem isUniquelyDecodable_iff_accepts :
    IsUniquelyDecodable (fun a => (f a : Set (List β))) ↔ (∀ a, [] ∉ f a) ∧
      ∀ z ∈ (labeledPairDFA f).accepts,
        z.filterMap PairLetter.left = z.filterMap PairLetter.right := by
  constructor
  · intro hud
    refine ⟨fun a ha => nil_not_mem_of_isUniquelyDecodable (fun h₁ h₂ => hud h₁ h₂)
      (Finset.mem_coe.mpr ha), fun z hz => ?_⟩
    exact hud (mem_substWord_of_mem_accepts hz).1 (mem_substWord_of_mem_accepts hz).2
  · rintro ⟨hf, hz⟩ x₁ x₂ y h₁ h₂
    have hf' : ∀ a, [] ∉ (f a : Set (List β)) := fun a h => hf a (by simpa using h)
    obtain ⟨L₁, hL₁, rfl, hy₁⟩ := exists_valid_of_mem_substWord hf' h₁
    obtain ⟨L₂, hL₂, rfl, hy₂⟩ := exists_valid_of_mem_substWord hf' h₂
    obtain ⟨z, hz₁, hz₂⟩ := exists_tracks (t₁ := encodeLabeled L₁) (t₂ := encodeLabeled L₂)
      (by rw [map_fst_encodeLabeled, map_fst_encodeLabeled, hy₁, hy₂])
    have hacc : z ∈ (labeledPairDFA f).accepts := mem_accepts_labeledPairDFA.mpr
      ⟨hz₁ ▸ mem_accepts_trackDFA.mpr ⟨L₁, hL₁, rfl⟩, hz₂ ▸ mem_accepts_trackDFA.mpr ⟨L₂, hL₂, rfl⟩⟩
    have e₁ := congrArg (List.filterMap Prod.snd) hz₁
    have e₂ := congrArg (List.filterMap Prod.snd) hz₂
    simp only [List.filterMap_map, filterMap_snd_encodeLabeled hL₁,
      filterMap_snd_encodeLabeled hL₂] at e₁ e₂
    exact e₁.symm.trans ((hz z hacc).trans e₂)

/-- **Small witnesses for homophonic unique decodability.** If every `f a` is finite, then `f` is
uniquely `*`-decodable iff no word `y` shorter than `encodingBound f` is the `f`-encoding of two
different source words. -/
theorem isUniquelyDecodable_iff_length_lt :
    IsUniquelyDecodable (fun a => (f a : Set (List β))) ↔
      ∀ ⦃x₁ x₂ : List α⦄ ⦃y : List β⦄, y.length < encodingBound f →
        y ∈ Language.substWord (fun a => (f a : Set (List β))) x₁ →
          y ∈ Language.substWord (fun a => (f a : Set (List β))) x₂ → x₁ = x₂ := by
  refine ⟨fun h _ _ _ _ => @h _ _ _, fun h => ?_⟩
  have hpos : 0 < encodingBound f := by simp [encodingBound]
  refine isUniquelyDecodable_iff_accepts.mpr ⟨fun a ha => nil_not_mem_of_isUniquelyDecodable
    (h (y := []) hpos) (Finset.mem_coe.mpr ha), fun z hz => ?_⟩
  refine forall_filterMap_eq_of_short _ _ _ (fun z hz hlen => ?_) hz
  exact h (by rw [List.length_map, ← card_states]; exact hlen) (mem_substWord_of_mem_accepts hz).1
    (mem_substWord_of_mem_accepts hz).2

private theorem mem_accept_labeledPairDFA {q} :
    q ∈ (labeledPairDFA f).accept ↔ q = (labeledPairDFA f).start := by
  obtain ⟨q₁, q₂⟩ := q
  simp [labeledPairDFA, DFA.inter, DFA.comap, trackDFA]

private theorem pairLive_of_prefix {z u : List (PairLetter α β)}
    (hz : z ∈ (labeledPairDFA f).accepts) (hu : u <+: z) :
    pairLive f ((labeledPairDFA f).eval u) := by
  obtain ⟨v, rfl⟩ := hu
  have hdead : ∀ t : List (β × Option α), (trackDFA f).eval t = none →
      ∀ t', t ++ t' ∉ (trackDFA f).accepts := fun t ht t' h => by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, ht,
      trackDFA_evalFrom_none] at h
    simp [trackDFA] at h
  obtain ⟨h₁, h₂⟩ := mem_accepts_labeledPairDFA.mp hz
  rw [List.map_append] at h₁ h₂
  simp only [labeledPairDFA, DFA.eval, DFA.inter_start, DFA.comap_start,
    Cslib.ForMathlib.DFA.evalFrom_inter, DFA.evalFrom_comap, pairLive, Bool.and_eq_true,
    Option.isSome_iff_ne_none]
  exact ⟨fun h => hdead _ h _ h₁, fun h => hdead _ h _ h₂⟩

variable [DecidableEq α]

private theorem mem_pairLetters_of_mem_accepts {z : List (PairLetter α β)}
    (hz : z ∈ (labeledPairDFA f).accepts) {x} (hx : x ∈ z) : x ∈ pairLetters f := by
  obtain ⟨ws, hws, hy⟩ := Language.mem_substWord_iff.mp (mem_substWord_of_mem_accepts hz).1
  have hb : x.letter ∈ ws.flatten := hy ▸ List.mem_map_of_mem hx
  obtain ⟨w, hw, hbw⟩ := List.mem_flatten.mp hb
  obtain ⟨a, -, haw⟩ := hws.flip.exists_mem_of_mem hw
  simp only [pairLetters, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Finset.mem_image]
  exact ⟨x.letter, ⟨a, w, haw, hbw⟩, x.left, x.right, rfl⟩

/-- **Theorem 5.3, characterization.** `f` is uniquely `*`-decodable iff no codeword is empty and
every configuration of `labeledPairDFA f` that is reachable within `encodingBound f` steps and
whose state is accepting has balanced label tracks. -/
theorem isUniquelyDecodable_iff_reachConfigs :
    IsUniquelyDecodable (fun a => (f a : Set (List β))) ↔ (∀ a, [] ∉ f a) ∧
      ∀ c ∈ reachConfigs (labeledPairDFA f) PairLetter.left PairLetter.right (pairLive f)
        (pairLetters f) (encodingBound f),
        c.1 = (labeledPairDFA f).start → c.2 = some .zero := by
  rw [isUniquelyDecodable_iff_accepts]
  refine and_congr_right fun _ => ⟨fun h c hc hstart => ?_, fun h z hz => ?_⟩
  · obtain ⟨z, -, -, -, rfl⟩ := (mem_reachConfigs_iff _ _ _ _ _ _ _).mp hc
    exact Overflow.ofPair_eq_some_zero_iff.mpr (h z (mem_accept_labeledPairDFA.mpr hstart))
  · refine forall_filterMap_eq_of_short _ _ _ (fun z hz hlen => ?_) hz
    refine Overflow.ofPair_eq_some_zero_iff.mp (h _ ((mem_reachConfigs_iff _ _ _ _ _ _ _).mpr
      ⟨z, ?_, fun x hx => mem_pairLetters_of_mem_accepts hz hx,
        fun u hu => pairLive_of_prefix hz hu, rfl⟩)
      (mem_accept_labeledPairDFA.mp hz))
    rw [← card_states]
    exact hlen.le

/-- **Theorem 5.3** [JurgensenKonstantinidis1997, p. 545]: unique `*`-decodability of a
homophonic encoding with finite codeword sets is decidable. -/
instance instDecidableIsUniquelyDecodable :
    Decidable (IsUniquelyDecodable fun a => (f a : Set (List β))) :=
  decidable_of_iff _ isUniquelyDecodable_iff_reachConfigs.symm

end Automaton

/-! ### Checked examples -/

/-- `f false = {0, 01}`, `f true = {12, 2}` is uniquely decodable: both factorizations
`0 · 12` and `01 · 2` of `012` carry the source word `[false, true]`. -/
private example :
    IsUniquelyDecodable fun a : Bool => ((if a then {[1, 2], [2]} else {[0], [0, 1]} :
      Finset (List (Fin 3))) : Set (List (Fin 3))) := by
  decide

/-- The codewords of the previous example do not form a code: `0 · 12 = 01 · 2`. -/
private example :
    ¬ InformationTheory.IsUniquelyDecodable ({[0], [0, 1], [1, 2], [2]} : Set (List (Fin 3))) :=
  fun h => by
    have := h [[0], [1, 2]] [[0, 1], [2]] (by simp) (by simp) rfl
    simp at this

/-- `f false = {0, 1}`, `f true = {01}` is not uniquely decodable: `01` encodes both
`[false, false]` and `[true]`. -/
private example :
    ¬ IsUniquelyDecodable fun a : Bool =>
      ((if a then {[0, 1]} else {[0], [1]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

/-- Overlapping codeword sets are not uniquely decodable. -/
private example :
    ¬ IsUniquelyDecodable fun a : Bool =>
      ((if a then {[0]} else {[0], [1]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

/-- An empty codeword is never uniquely decodable. -/
private example :
    ¬ IsUniquelyDecodable fun a : Bool =>
      ((if a then {[]} else {[0]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

end Cslib.Language.Homophonic

end
