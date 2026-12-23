/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes

/-!
# Channels and error-correcting codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §§3–4] model a channel as a binary
relation between *instances* `[w, n]` of word schemata: the schema `w` sent from time `n` on
(p. 517). This file formalizes that model for finite and right-infinite word schemata, that is,
on `𝓘(X^{≤ω})` instead of on all of `𝓘(X^♦)`, and the notions of §4 for finite messages
(`η = *`) and right-infinite messages (`η = ω`).

* `WordSchema α`: a word schema with index set `n` (a list) or `ω` (an ω-sequence).
* `WordInstance α`: an instance `[w, n]`. Every instance of the empty schema is the empty map,
  so `WordSchema.atTime` puts it at position `0`; on all other schemata, `[w, n]` determines `n`.
* `Channel α`, `Channel.IsStationary`, `Channel.outputs` (`⟨y⟩_γ`): Definition 3.1.
* `Channel.IsAdmissible`: Definition 3.2, with factorizations being word schemata over the
  alphabet of words, as on p. 520.
* `Channel.PreservesFiniteness`, `Channel.HasAdmissibleFactorizations`,
  `Channel.IsContextIndependent`, `Channel.EmptyToEmpty`: conditions `𝒫₀`–`𝒫₃` (p. 523), and
  `Channel.IsPChannel`: Definition 3.3.
* `Channel.IsDetecting`, `Channel.IsCorrecting` and their ω-versions: Definition 4.1 for
  `η ∈ {*, ω}`.

## Main results

* `Channel.IsOmegaCorrecting.isCorrecting`: Proposition 4.1, first statement, for `η = ω`: if
  `|K| > 1` and `K` is `(γ, ω)`-correcting, then `K` is `(γ, *)`-correcting. Only `𝒫₂` is used.
  The deletion channels `δ(m, l)`, Example 4.1 and the remark after Proposition 4.1 are in
  the module ChannelsDeletion.
* `Channel.isPChannel_noiseless`: the noiseless channel is a P-channel (p. 524), and
  `Channel.isCorrecting_noiseless_iff`, `Channel.isOmegaCorrecting_noiseless_iff` and their
  detecting versions: for it, the correcting and the detecting codes are exactly the codes and
  the ω-codes (a sanity check of Definition 4.1; the chapter does not state it).
* `Channel.not_isContextIndependent_identity`: the relation `{(y | y)}` itself, which p. 524
  calls the noiseless channel, violates `𝒫₂`: by `𝒫₂` with `v = λ`, a P-channel must deliver
  `[w, n]` also at every other time `n'`, since all instances `[λ, n]` coincide. We therefore
  use the noiseless channel that ignores positions; it has the same output sets `⟨y⟩_γ = {y}`.
* `Channel.IsContextIndependent.mem_outputs_self`: `𝒫₂` and `𝒫₃` make error-free
  transmission possible (p. 524), indeed between any two times
  (`Channel.IsContextIndependent.atTime_self`). For such channels correcting codes are detecting
  (`Channel.IsCorrecting.isDetecting`).
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*}

/-- A word schema over `α` whose index set is finite or `ω` [JurgensenKonstantinidis1997, §2,
p. 517]: an element of `S(X^{≤ω})`. -/
inductive WordSchema (α : Type*) where
  /-- The finite word schema with index set `{0, …, |w| - 1}`. -/
  | fin (w : List α)
  /-- The right-infinite word schema with index set `ω`. -/
  | inf (s : ωSequence α)

namespace WordSchema

/-- Concatenation of word schemata (p. 518). It is defined when the left factor is finite; for
an infinite left factor we return the left factor, as in the extension on p. 530. -/
def append : WordSchema α → WordSchema α → WordSchema α
  | fin u, fin v => fin (u ++ v)
  | fin u, inf s => inf (u ++ω s)
  | inf s, _ => inf s

instance : Append (WordSchema α) := ⟨append⟩

@[simp]
theorem fin_append_fin (u v : List α) : fin u ++ fin v = fin (u ++ v) := rfl

@[simp]
theorem fin_append_inf (u : List α) (s : ωSequence α) : fin u ++ inf s = inf (u ++ω s) := rfl

@[simp]
theorem nil_append (y : WordSchema α) : fin [] ++ y = y := by
  cases y <;> rfl

@[simp]
theorem append_nil (y : WordSchema α) : y ++ fin [] = y := by
  cases y with
  | fin w => exact congrArg fin (List.append_nil w)
  | inf s => rfl

/-- The word schema is finite. -/
def IsFin : WordSchema α → Prop
  | fin _ => True
  | inf _ => False

/-- All letters of a word schema (for a factorization: all factors) satisfy `p`. -/
def Forall {β : Type*} (p : β → Prop) : WordSchema β → Prop
  | fin L => ∀ x ∈ L, p x
  | inf f => ∀ k, p (f k)

/-- Two word schemata have the same index set. -/
def SameIndex {β β' : Type*} : WordSchema β → WordSchema β' → Prop
  | fin L, fin L' => L.length = L'.length
  | inf _, inf _ => True
  | _, _ => False

/-- `φ.IsBlock s p` says that the convex set of `p` consecutive indices starting at `s`
(`p = none`: all indices from `s` on) is the image of an index mapping of a nonempty index set
into the index set of `φ` (p. 517). These are all such images. -/
def IsBlock {β : Type*} : WordSchema β → ℕ → Option ℕ → Prop
  | fin L, s, some p => 0 < p ∧ s + p ≤ L.length
  | fin _, _, none => False
  | inf _, _, some p => 0 < p
  | inf _, _, none => True

/-- The restriction `φψ` of `φ` along the index mapping `ψ` with image described by `s` and `p`
(see `IsBlock`), re-indexed from `0`. -/
def segment {β : Type*} : WordSchema β → ℕ → Option ℕ → WordSchema β
  | fin L, s, some p => fin ((L.drop s).take p)
  | fin L, s, none => fin (L.drop s)
  | inf f, s, some p => fin ((f.drop s).take p)
  | inf f, s, none => inf (f.drop s)

open Classical in
/-- The concatenation `[φ]` of a factorization `φ`, a word schema over the alphabet of words
(p. 519). An ω-sequence of words with only finitely many nonempty words has a finite
concatenation. -/
noncomputable def flatten [Inhabited α] : WordSchema (List α) → WordSchema α
  | fin L => fin L.flatten
  | inf f =>
    if h : ∃ N, ∀ k, N ≤ k → f k = [] then fin ((f.take h.choose).flatten)
    else inf (ωSequence.flatten fun k => f (Nat.nth (fun k => f k ≠ []) k))

/-- An ω-sequence of nonempty words concatenates to Cslib's `ωSequence.flatten`. -/
theorem flatten_inf_of_forall_ne_nil [Inhabited α] {f : ωSequence (List α)}
    (hf : ∀ k, f k ≠ []) : flatten (inf f) = inf (ωSequence.flatten f) := by
  have hne : ¬∃ N, ∀ k, N ≤ k → f k = [] := fun ⟨N, hN⟩ => hf N (hN N le_rfl)
  rw [flatten, dite_eq_right hne]
  congr 2
  exact ωSequence.ext fun k => by
    change f (Nat.nth (fun k => f k ≠ []) k) = f k
    rw [Nat.nth_of_forall fun n _ => hf n]

/-- An ω-sequence of empty words concatenates to the empty word. -/
theorem flatten_inf_const_nil [Inhabited α] :
    flatten (inf (ωSequence.const ([] : List α))) = fin [] := by
  have hex : ∃ N, ∀ k, N ≤ k → ωSequence.const ([] : List α) k = [] := ⟨0, fun _ _ => rfl⟩
  rw [flatten, dite_eq_left hex]
  refine congrArg fin (List.flatten_eq_nil_iff.mpr fun l hl => ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  simp [ωSequence.take_get]

end WordSchema

/-- An instance `[w, n]` of a word schema in `S(X^{≤ω})` [JurgensenKonstantinidis1997, §2,
p. 517]: the map `n + I_w → X`. The instances of the empty word schema are all the empty map;
they are represented with position `0`. -/
structure WordInstance (α : Type*) where
  /-- The word schema `w`. -/
  schema : WordSchema α
  /-- The position `n` at which `w(0)` is placed. -/
  pos : ℤ
  pos_eq_zero : schema = .fin [] → pos = 0

namespace WordSchema

/-- The instance `[w, n]`. -/
def atTime : WordSchema α → ℤ → WordInstance α
  | fin [], _ => ⟨fin [], 0, fun _ => rfl⟩
  | fin (a :: w), n => ⟨fin (a :: w), n, fun h => by cases h⟩
  | inf s, n => ⟨inf s, n, fun h => by cases h⟩

@[simp]
theorem schema_atTime (w : WordSchema α) (n : ℤ) : (w.atTime n).schema = w := by
  rcases w with ((_ | ⟨a, w⟩) | s) <;> rfl

theorem atTime_eq_atTime_iff {w w' : WordSchema α} {n n' : ℤ} :
    w'.atTime n' = w.atTime n ↔ w' = w ∧ (w = fin [] ∨ n' = n) := by
  constructor
  · intro h
    have hs : w' = w := by simpa using congrArg WordInstance.schema h
    subst hs
    refine ⟨rfl, ?_⟩
    rcases w' with ((_ | ⟨a, w⟩) | s)
    · exact .inl rfl
    · exact .inr (congrArg WordInstance.pos h)
    · exact .inr (congrArg WordInstance.pos h)
  · rintro ⟨rfl, rfl | rfl⟩ <;> rfl

end WordSchema

/-- The finite messages over `K`, the word schemata in `S(K^*)`. -/
def finMessages (K : Set (List α)) : Set (WordSchema α) :=
  {y | ∃ L : List (List α), (∀ w ∈ L, w ∈ K) ∧ y = .fin L.flatten}

/-- The right-infinite messages over `K`, the word schemata in `S(K^ω)`. -/
def omegaMessages [Inhabited α] (K : Set (List α)) : Set (WordSchema α) :=
  {y | ∃ ls : ωSequence (List α), (∀ k, ls k ∈ K) ∧ y = .inf ls.flatten}

/-- A channel over `α` [JurgensenKonstantinidis1997, Definition 3.1], restricted to instances of
finite and right-infinite word schemata: `γ y' y` means `(y' | y) ∈ γ`, that is, upon input `y`
the channel could output `y'`. -/
abbrev Channel (α : Type*) := WordInstance α → WordInstance α → Prop

namespace Channel

variable (γ : Channel α)

/-- A channel is *stationary* [JurgensenKonstantinidis1997, Definition 3.1] if
`([y', n'] | [y, n]) ∈ γ ↔ ([y', n' - n] | [y, 0]) ∈ γ`. -/
def IsStationary : Prop :=
  ∀ (y y' : WordSchema α) (n n' : ℤ),
    γ (y'.atTime n') (y.atTime n) ↔ γ (y'.atTime (n' - n)) (y.atTime 0)

/-- The possible outputs `⟨y⟩_γ` of `γ` on input `y` (p. 522). -/
def outputs (y : WordSchema α) : Set (WordSchema α) :=
  {y' | ∃ n n' : ℤ, γ (y'.atTime n') (y.atTime n)}

/-- The possible outputs `⟨Y⟩_γ` of `γ` on inputs from a set `Y` of finite words (p. 522). -/
def outputsOf (Y : Set (List α)) : Set (WordSchema α) :=
  ⋃ y ∈ Y, γ.outputs (.fin y)

/-- [JurgensenKonstantinidis1997, Definition 3.2] The factorization `φ'` of `w'` is
*`γ`-admissible* for the factorization `φ` of `w`: both have the same index set and, whenever
`([w', n'] | [w, n]) ∈ γ`, for every index mapping `ψ` of a nonempty index set into `I_φ` one has
`([[φ'ψ], n'] | [[φψ], n]) ∈ γ`. That `φ` and `φ'` are factorizations of `w` over `Y` and of
`w' ∈ ⟨w⟩_γ` over `⟨Y⟩_γ` is stated where the notion is used (`HasAdmissibleFactorizations`). -/
def IsAdmissible [Inhabited α] (w : WordSchema α) (φ : WordSchema (List α)) (w' : WordSchema α)
    (φ' : WordSchema (List α)) : Prop :=
  φ.SameIndex φ' ∧ ∀ n n' : ℤ, γ (w'.atTime n') (w.atTime n) → ∀ s p, φ.IsBlock s p →
    γ ((φ'.segment s p).flatten.atTime n') ((φ.segment s p).flatten.atTime n)

/-- Condition `𝒫₀` [JurgensenKonstantinidis1997, p. 523]: the channel preserves finiteness and
the type of infiniteness. -/
def PreservesFiniteness : Prop :=
  ∀ y y' : WordSchema α, y' ∈ γ.outputs y → (y'.IsFin ↔ y.IsFin)

/-- Condition `𝒫₁` [JurgensenKonstantinidis1997, p. 523]: if `y' ∈ ⟨y⟩_γ` and `φ` is a
factorization of `y` with nonempty index set over a set `Y` of nonempty words, then `y'` has a
factorization over `⟨Y⟩_γ` that is `γ`-admissible for `φ`. The factors of the output
factorization are finite words; under `𝒫₀` this is no restriction. -/
def HasAdmissibleFactorizations [Inhabited α] : Prop :=
  ∀ y y' : WordSchema α, y' ∈ γ.outputs y → ∀ Y : Set (List α), [] ∉ Y →
    ∀ φ : WordSchema (List α), φ.Forall (· ∈ Y) → φ ≠ .fin [] → φ.flatten = y →
      ∃ φ' : WordSchema (List α), φ'.Forall (fun x => .fin x ∈ γ.outputsOf Y) ∧
        φ'.flatten = y' ∧ γ.IsAdmissible y φ y' φ'

/-- Condition `𝒫₂` [JurgensenKonstantinidis1997, p. 523]: error-freeness does not depend on the
context: if `([v', n'] | [v, n]) ∈ γ` then `([uv'w, n'] | [uvw, n]) ∈ γ` whenever `uvw` is
defined. When `v'` is right-infinite, `uv'w` uses the extended concatenation of p. 530. -/
def IsContextIndependent : Prop :=
  ∀ (u : List α) (v v' w : WordSchema α) (n n' : ℤ), (v.IsFin ∨ w = .fin []) →
    γ (v'.atTime n') (v.atTime n) →
      γ ((WordSchema.fin u ++ v' ++ w).atTime n') ((WordSchema.fin u ++ v ++ w).atTime n)

/-- Condition `𝒫₃` [JurgensenKonstantinidis1997, p. 523]: empty input can always result in empty
output. -/
def EmptyToEmpty : Prop :=
  ∀ n n' : ℤ, γ ((WordSchema.fin []).atTime n') ((WordSchema.fin []).atTime n)

/-- A *P-channel* [JurgensenKonstantinidis1997, Definition 3.3]: a stationary channel that
accepts every input and satisfies `𝒫₀`–`𝒫₃`. -/
structure IsPChannel [Inhabited α] : Prop where
  isStationary : γ.IsStationary
  forall_exists_output : ∀ y : WordInstance α, ∃ y', γ y' y
  preservesFiniteness : γ.PreservesFiniteness
  hasAdmissibleFactorizations : γ.HasAdmissibleFactorizations
  isContextIndependent : γ.IsContextIndependent
  emptyToEmpty : γ.EmptyToEmpty

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = *`] `K` is `(γ, *)`-detecting: a code
such that no output of `γ` on a message `w` over `K` is a message other than `w`, and `w` is one
of its outputs. -/
def IsDetecting (K : Set (List α)) : Prop :=
  IsUniquelyDecodable K ∧ ∀ w ∈ finMessages K, γ.outputs w ∩ finMessages K = {w}

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = *`] `K` is `(γ, *)`-correcting: a code
such that different messages over `K` have disjoint sets of outputs. -/
def IsCorrecting (K : Set (List α)) : Prop :=
  IsUniquelyDecodable K ∧
    ∀ u ∈ finMessages K, ∀ w ∈ finMessages K, u ≠ w → Disjoint (γ.outputs u) (γ.outputs w)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ω`] `K` is `(γ, ω)`-detecting. -/
def IsOmegaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ ∀ w ∈ omegaMessages K, γ.outputs w ∩ omegaMessages K = {w}

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ω`] `K` is `(γ, ω)`-correcting. -/
def IsOmegaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧
    ∀ u ∈ omegaMessages K, ∀ w ∈ omegaMessages K, u ≠ w → Disjoint (γ.outputs u) (γ.outputs w)

variable {γ}

/-- With `𝒫₂` and `𝒫₃`, every schema `y` is transmitted unchanged between any two times: extend
the empty transmission `([λ, n'] | [λ, n])` of `𝒫₃` by the suffix `y`. -/
theorem IsContextIndependent.atTime_self (h₂ : γ.IsContextIndependent) (h₃ : γ.EmptyToEmpty)
    (y : WordSchema α) (n n' : ℤ) : γ (y.atTime n') (y.atTime n) := by
  simpa only [WordSchema.nil_append] using
    h₂ [] (.fin []) (.fin []) y n n' (.inl trivial) (h₃ n n')

/-- With `𝒫₂` and `𝒫₃`, error-free transmission is always possible (p. 524): `y ∈ ⟨y⟩_γ`. -/
theorem IsContextIndependent.mem_outputs_self (h₂ : γ.IsContextIndependent)
    (h₃ : γ.EmptyToEmpty) (y : WordSchema α) : y ∈ γ.outputs y :=
  ⟨0, 0, h₂.atTime_self h₃ y 0 0⟩

private theorem detecting_of_correcting {M : Set (WordSchema α)}
    (hself : ∀ y ∈ M, y ∈ γ.outputs y)
    (h : ∀ u ∈ M, ∀ w ∈ M, u ≠ w → Disjoint (γ.outputs u) (γ.outputs w)) :
    ∀ w ∈ M, γ.outputs w ∩ M = {w} := by
  intro w hw
  ext u
  refine ⟨fun ⟨hu, huM⟩ => ?_, fun hu => ?_⟩
  swap
  · rw [Set.mem_singleton_iff.mp hu]
    exact ⟨hself w hw, hw⟩
  by_contra hne
  exact Set.disjoint_left.mp (h u huM w hw hne) (hself u huM) hu

/-- A `(γ, *)`-correcting code is `(γ, *)`-detecting when `γ` can transmit its messages without
errors, for instance when `γ` satisfies `𝒫₂` and `𝒫₃`
(`IsContextIndependent.mem_outputs_self`). -/
theorem IsCorrecting.isDetecting {K : Set (List α)}
    (hself : ∀ w ∈ finMessages K, w ∈ γ.outputs w) (h : γ.IsCorrecting K) : γ.IsDetecting K :=
  ⟨h.1, detecting_of_correcting hself h.2⟩

/-- A `(γ, ω)`-correcting code is `(γ, ω)`-detecting when `γ` can transmit its ω-messages
without errors, for instance when `γ` satisfies `𝒫₂` and `𝒫₃`. -/
theorem IsOmegaCorrecting.isOmegaDetecting [Inhabited α] {K : Set (List α)}
    (hself : ∀ w ∈ omegaMessages K, w ∈ γ.outputs w) (h : γ.IsOmegaCorrecting K) :
    γ.IsOmegaDetecting K :=
  ⟨h.1, detecting_of_correcting hself h.2⟩

/-! ### Noiseless channels -/

variable (α) in
/-- The relation `{(y | y)}` on instances, which [JurgensenKonstantinidis1997, p. 524] calls the
noiseless channel. It is not a P-channel (`not_isContextIndependent_identity`). -/
def identity : Channel α := fun y' y => y' = y

variable (α) in
/-- The noiseless P-channel: it outputs the input schema at any time. -/
def noiseless : Channel α := fun y' y => y'.schema = y.schema

@[simp]
theorem outputs_identity (y : WordSchema α) : (identity α).outputs y = {y} := by
  ext y'
  exact ⟨fun ⟨n, n', h⟩ => (WordSchema.atTime_eq_atTime_iff.mp h).1, fun h => ⟨0, 0, h ▸ rfl⟩⟩

@[simp]
theorem outputs_noiseless (y : WordSchema α) : (noiseless α).outputs y = {y} := by
  ext y'
  refine ⟨fun ⟨n, n', h⟩ => ?_, fun h => ⟨0, 0, ?_⟩⟩
  · simpa [noiseless] using h
  · simp [noiseless, Set.mem_singleton_iff.mp h]

/-- The relation `{(y | y)}` violates `𝒫₂`: `([λ, 1] | [λ, 0])` belongs to it, as `[λ, 1]` and
`[λ, 0]` are the same instance, but `([a, 1] | [a, 0])` does not. -/
theorem not_isContextIndependent_identity [Nonempty α] :
    ¬(identity α).IsContextIndependent := by
  intro h
  have := h.atTime_self (fun _ _ => rfl) (.fin [Classical.arbitrary α]) 0 1
  simp [identity, WordSchema.atTime_eq_atTime_iff] at this

theorem isPChannel_noiseless [Inhabited α] : (noiseless α).IsPChannel where
  isStationary _ _ _ _ := by simp [noiseless]
  forall_exists_output y := ⟨y, rfl⟩
  preservesFiniteness y y' h := by simp_all
  hasAdmissibleFactorizations y y' h Y _ φ hφ _ hy := by
    obtain rfl : y' = y := by simpa using h
    refine ⟨φ, ?_, hy, ?_, fun _ _ _ _ _ => by simp [noiseless]⟩
    · cases φ with
      | fin L => exact fun x hx => Set.mem_biUnion (hφ x hx) (by simp)
      | inf f => exact fun k => Set.mem_biUnion (hφ k) (by simp)
    · cases φ <;> simp [WordSchema.SameIndex]
  isContextIndependent _ _ _ _ _ _ _ h := by simp_all [noiseless]
  emptyToEmpty _ _ := rfl

theorem isCorrecting_noiseless_iff {K : Set (List α)} :
    (noiseless α).IsCorrecting K ↔ IsUniquelyDecodable K := by
  simp [IsCorrecting]

theorem isDetecting_noiseless_iff {K : Set (List α)} :
    (noiseless α).IsDetecting K ↔ IsUniquelyDecodable K := by
  simp only [IsDetecting, outputs_noiseless, and_iff_left_iff_imp]
  exact fun _ w hw => Set.singleton_inter_of_mem hw

theorem isOmegaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsOmegaCorrecting K ↔ IsOmegaCode K := by
  simp [IsOmegaCorrecting]

theorem isOmegaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsOmegaDetecting K ↔ IsOmegaCode K := by
  simp only [IsOmegaDetecting, outputs_noiseless, and_iff_left_iff_imp]
  exact fun _ w hw => Set.singleton_inter_of_mem hw

/-! ### Proposition 4.1 -/

private theorem eq_of_append_const_eq {L₁ L₂ : List (List α)} {a : List α}
    (hle : L₁.length ≤ L₂.length) (hlast : ∀ h : L₂ ≠ [], L₂.getLast h ≠ a)
    (h : L₁ ++ω ωSequence.const a = L₂ ++ω ωSequence.const a) : L₁ = L₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    have hlt : L₁.length < L₂.length := lt_of_le_of_ne hle hne
    have hL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := congrArg (· (L₂.length - 1)) h
    simp only [get_append_right' (show L₁.length ≤ L₂.length - 1 by omega), get_const,
      get_append_left _ _ _ (show L₂.length - 1 < L₂.length by omega)] at this
    exact hlast hL₂ (by rw [List.getLast_eq_getElem]; exact this.symm)
  have := congrArg (ωSequence.take L₁.length) h
  rwa [take_append_of_le_length (h := le_rfl), take_append_of_le_length (h := hlen.le),
    List.take_length, hlen, List.take_length] at this

/-- **[JurgensenKonstantinidis1997, Proposition 4.1]**, first statement, for `η = ω`: if `K` has
more than one word and is `(γ, ω)`-correcting, then it is `(γ, *)`-correcting. Of the P-channel
conditions only `𝒫₂` is needed, read with the extended concatenation of p. 530; under a strict
reading of p. 523 the argument also needs `𝒫₀`, as the source's own proof does tacitly. -/
theorem IsOmegaCorrecting.isCorrecting [Inhabited α] (hγ : γ.IsContextIndependent)
    {K : Set (List α)} (hK : K.Nontrivial) (h : γ.IsOmegaCorrecting K) : γ.IsCorrecting K := by
  refine ⟨h.1.isUniquelyDecodable, ?_⟩
  -- `z ∈ ⟨u⟩ ∩ ⟨v⟩` forces `u = v` when the longer factorization is `L₂`.
  have key : ∀ L₁ L₂ : List (List α), (∀ w ∈ L₁, w ∈ K) → (∀ w ∈ L₂, w ∈ K) →
      L₁.length ≤ L₂.length → ∀ z, z ∈ γ.outputs (.fin L₁.flatten) →
        z ∈ γ.outputs (.fin L₂.flatten) → L₁ = L₂ := by
    intro L₁ L₂ h₁ h₂ hle z ⟨n₁, n₁', hz₁⟩ ⟨n₂, n₂', hz₂⟩
    obtain ⟨a, haK, ha⟩ : ∃ a ∈ K, ∀ h : L₂ ≠ [], L₂.getLast h ≠ a := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hK
      by_cases hL : ∃ h : L₂ ≠ [], L₂.getLast h = x
      · obtain ⟨h, hl⟩ := hL
        exact ⟨y, hy, fun _ => hl ▸ hxy⟩
      · exact ⟨x, hx, fun h hl => hL ⟨h, hl⟩⟩
    have hpos : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) →
        ∀ k, 0 < ((L ++ω ωSequence.const a) k).length := by
      intro L hL k
      refine List.length_pos_iff.mpr fun h0 => h.1.1 (h0 ▸ ?_)
      rcases lt_or_ge k L.length with hk | hk
      · rw [get_append_left _ _ _ hk]; exact hL _ (List.getElem_mem hk)
      · rw [get_append_right' hk, get_const]; exact haK
    have hmem : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) →
        ∀ k, (L ++ω ωSequence.const a) k ∈ K := by
      intro L hL k
      rcases lt_or_ge k L.length with hk | hk
      · rw [get_append_left _ _ _ hk]; exact hL _ (List.getElem_mem hk)
      · rw [get_append_right' hk, get_const]; exact haK
    have hflat : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) →
        (L ++ω ωSequence.const a).flatten = L.flatten ++ω (ωSequence.const a).flatten := by
      intro L hL
      rw [← append_flatten (hpos L hL) L.length, take_append_of_le_length (h := le_rfl),
        List.take_length, drop_append_ωSequence]
    have hout : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) → ∀ n n',
        γ (z.atTime n') ((WordSchema.fin L.flatten).atTime n) →
          z ++ .inf (ωSequence.const a).flatten ∈
            γ.outputs (.inf (L ++ω ωSequence.const a).flatten) := by
      intro L hL n n' hz
      refine ⟨n, n', ?_⟩
      simpa [hflat L hL] using hγ [] (.fin L.flatten) z (.inf (ωSequence.const a).flatten) n n'
        (.inl trivial) hz
    have heq : (WordSchema.inf (L₁ ++ω ωSequence.const a).flatten : WordSchema α) =
        .inf (L₂ ++ω ωSequence.const a).flatten := by
      by_contra hne
      exact Set.disjoint_left.mp (h.2 _ ⟨_, hmem L₁ h₁, rfl⟩ _ ⟨_, hmem L₂ h₂, rfl⟩ hne)
        (hout L₁ h₁ _ _ hz₁) (hout L₂ h₂ _ _ hz₂)
    exact eq_of_append_const_eq hle ha
      (h.1.2 _ _ (hmem L₁ h₁) (hmem L₂ h₂) (by simpa using heq))
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  rcases le_total L₁.length L₂.length with hle | hle
  · rw [key L₁ L₂ h₁ h₂ hle z hz₁ hz₂]
  · rw [key L₂ L₁ h₂ h₁ hle z hz₂ hz₁]

end Channel

end Cslib.Language
