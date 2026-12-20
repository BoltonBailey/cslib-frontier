/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.FindLastMatchIdx
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fintype

/-!
# Parameterized String Equivalence and Baker's `prev` Encoding

In Baker's parameterized pattern-matching model (`[Baker1996]`), a *p-string* is a word over the
disjoint union `σ ⊕ α` of a static (constant) alphabet `σ` and a parameter alphabet `α`. Two
equal-length p-strings match when static characters agree identically at every position and
parameter characters match via a consistent bijection. When `σ` is empty (all positions are
parameters, as for monoalphabetic substitution "isomorphs" in cryptanalysis), p-matching reduces
to preservation of pairwise character equalities.

Baker's transformation `pPrevEncode` replaces the first occurrence of each parameter by `0` and
each subsequent occurrence by the index distance to its most recent occurrence, leaving static
symbols unchanged. Two p-strings p-match if and only if their `prev` encodings are equal, even
across distinct parameter types `α` and `β`. Restricting to a suffix `t.drop s` clips any
parameter distance exceeding the local offset `k` to `0` (`pClipPrev`).

## Main definitions

* `Cslib.Algorithms.Lean.ParameterizedMatching.IsPMatch`: parameterized match relation between
  `List (σ ⊕ α)` and `List (σ ⊕ β)`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.mapActiveParam`: renaming of the parameter
  symbols that occur in a p-string.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pLastIdx?`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pPrevToken`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pPrevEncode`: the last occurrence of a parameter in
  a prefix, Baker's `prev` code of one symbol after a prefix, and the `prev` encoding of a
  p-string into `List (σ ⊕ ℕ)`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pClipPrev`: window-horizon clipping of a `prev`
  code at local offset `k`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.IsIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.prevEncode`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.clipPrev`: pure-parameter specializations on
  `List α` and `List ℕ`.

## Main results

* `Cslib.Algorithms.Lean.ParameterizedMatching.isPMatch_iff_exists_equiv`: `IsPMatch u v` holds
  iff there is a bijection between active parameters `{a // .inr a ∈ u}` and `{b // .inr b ∈ v}`
  mapping `u` to `v` while fixing static symbols.
* `Cslib.Algorithms.Lean.ParameterizedMatching.isPMatch_iff_exists_perm`: over a shared parameter
  type `α` (finite or infinite), `IsPMatch u v` holds iff some global permutation
  `π : Equiv.Perm α` satisfies `u.map (Sum.map id π) = v`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pPrevEncode_eq_iff_isPMatch`:
  `pPrevEncode u = pPrevEncode v ↔ IsPMatch u v` (`[Baker1996]`).
* `Cslib.Algorithms.Lean.ParameterizedMatching.getElem_pPrevEncode_drop`:
  `(pPrevEncode (t.drop s))[k] = pClipPrev ((pPrevEncode t)[s + k]) k` for `s + k < t.length`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.prevEncode_eq_iff_isIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.isIsomorph_iff_exists_perm`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.isIsomorph_of_injOn_map`: pure-parameter
  counterparts.

## References

* [B. S. Baker, *Parameterized Pattern Matching: Algorithms and Applications*][Baker1996],
  Section 2, p. 30: definitions of p-matches, `prev`, and the clipping transform `f`, and the
  statement that two p-strings p-match iff their `prev` encodings are equal (credited there to
  Baker's 1993 STOC paper, without proof)
-/

public section

namespace Cslib.Algorithms.Lean.ParameterizedMatching

/-! ## Parameterized equivalence (`IsPMatch`) -/

/-- Two p-strings `u : List (σ ⊕ α)` and `v : List (σ ⊕ β)` p-match when they have the same
length, static symbols from `σ` agree at every position, and pairwise symbol equalities match at
all position pairs (`[Baker1996]`). -/
@[expose] def IsPMatch {σ α β : Type*} (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) : Prop :=
  u.length = v.length ∧
    (∀ (i : ℕ) (c : σ), u[i]? = some (.inl c) ↔ v[i]? = some (.inl c)) ∧
    (∀ i j : ℕ, u[i]? = u[j]? ↔ v[i]? = v[j]?)

/-- In-bounds form of `IsPMatch`: equal lengths, and at every pair of positions the static symbols
and the pairwise equalities agree. -/
theorem isPMatch_iff_getElem {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} :
    IsPMatch u v ↔ ∃ h : u.length = v.length, ∀ i (hi : i < u.length),
      (∀ c, u[i] = .inl c ↔ v[i]'(h ▸ hi) = .inl c) ∧
        ∀ j (hj : j < u.length), u[i] = u[j] ↔ v[i]'(h ▸ hi) = v[j]'(h ▸ hj) := by
  constructor
  · rintro ⟨h, hs, hp⟩
    refine ⟨h, fun i hi => ⟨fun c => ?_, fun j hj => ?_⟩⟩
    · simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)] using hs i c
    · simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi),
        List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h ▸ hj)] using hp i j
  · rintro ⟨h, H⟩
    refine ⟨h, fun i c => ?_, fun i j => ?_⟩
    · by_cases hi : i < u.length
      · simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)] using (H i hi).1 c
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (h ▸ Nat.le_of_not_lt hi)]
    · rcases Nat.lt_or_ge i u.length with hi | hi <;> rcases Nat.lt_or_ge j u.length with hj | hj
      · simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi),
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h ▸ hj)] using (H i hi).2 j hj
      · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi),
          List.getElem?_eq_none hj, List.getElem?_eq_none (h ▸ hj : v.length ≤ j)]
      · simp [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi : v.length ≤ i),
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h ▸ hj)]
      · simp [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi : v.length ≤ i),
          List.getElem?_eq_none hj, List.getElem?_eq_none (h ▸ hj : v.length ≤ j)]

namespace IsPMatch

@[refl]
theorem refl {σ α : Type*} (u : List (σ ⊕ α)) : IsPMatch u u :=
  ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

@[symm]
theorem symm {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) :
    IsPMatch v u :=
  ⟨h.1.symm, fun i c => (h.2.1 i c).symm, fun i j => (h.2.2 i j).symm⟩

theorem trans {σ α β γ : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} {w : List (σ ⊕ γ)}
    (h₁ : IsPMatch u v) (h₂ : IsPMatch v w) : IsPMatch u w :=
  ⟨h₁.1.trans h₂.1, fun i c => (h₁.2.1 i c).trans (h₂.2.1 i c),
    fun i j => (h₁.2.2 i j).trans (h₂.2.2 i j)⟩

@[simp]
theorem nil_iff_nil {σ α β : Type*} {v : List (σ ⊕ β)} :
    IsPMatch ([] : List (σ ⊕ α)) v ↔ v = [] :=
  ⟨fun h => List.eq_nil_of_length_eq_zero h.1.symm, fun h => h ▸ ⟨rfl, by simp, by simp⟩⟩

theorem drop {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) (k : ℕ) :
    IsPMatch (u.drop k) (v.drop k) := by
  refine ⟨by simp only [List.length_drop, h.1], fun i c => ?_, fun i j => ?_⟩
  · simpa only [List.getElem?_drop] using h.2.1 (k + i) c
  · simpa only [List.getElem?_drop] using h.2.2 (k + i) (k + j)

theorem take {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) (k : ℕ) :
    IsPMatch (u.take k) (v.take k) := by
  refine ⟨by simp only [List.length_take, h.1], fun i c => ?_, fun i j => ?_⟩
  · rw [List.getElem?_take, List.getElem?_take]
    split_ifs
    · exact h.2.1 i c
    · simp
  · rw [List.getElem?_take, List.getElem?_take, List.getElem?_take, List.getElem?_take]
    split_ifs
    · exact h.2.2 i j
    · rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, h.1]
    · rw [eq_comm (a := none), eq_comm (a := none),
        List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, h.1]
    · simp

/-- Under `IsPMatch u v`, a position in `u` holds a parameter iff the corresponding position in
`v` holds a parameter. -/
theorem isRight_eq {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v)
    {i : ℕ} (hi : i < u.length) :
    (u[i]'hi).isRight = (v[i]'(h.1 ▸ hi)).isRight := by
  have hs := ((isPMatch_iff_getElem.mp h).2 i hi).1
  rcases hu : u[i]'hi with c | a <;> rcases hv : v[i]'(h.1 ▸ hi) with c' | b <;> simp_all

end IsPMatch

/-! ## Bijection and `Set.InjOn` characterizations -/

/-- Lift a function on active parameters of `u` to elements occurring in `u`, fixing static
symbols. -/
def mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α)) (f : {a : α // .inr a ∈ u} → β) :
    List (σ ⊕ β) :=
  u.attach.map fun p =>
    match hp : p.val with
    | .inl c => .inl c
    | .inr a => .inr (f ⟨a, hp ▸ p.property⟩)

@[simp]
theorem length_mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) :
    (mapActiveParam u f).length = u.length := by
  simp [mapActiveParam]

theorem getElem_mapActiveParam_inl {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) {i : ℕ} (hi : i < u.length) {c : σ}
    (hc : u[i]'hi = .inl c) :
    (mapActiveParam u f)[i]'(by simp only [length_mapActiveParam]; exact hi) = .inl c := by
  have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
  simp only [mapActiveParam, List.getElem_map]
  split
  · rename_i c' heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (hc.symm.trans hval.symm).trans heq
    rfl
  · rename_i a heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (hc.symm.trans hval.symm).trans heq

theorem getElem_mapActiveParam_inr {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) {i : ℕ} (hi : i < u.length) {a : α}
    (ha : u[i]'hi = .inr a) :
    (mapActiveParam u f)[i]'(by simp only [length_mapActiveParam]; exact hi) =
      .inr (f ⟨a, ha ▸ List.getElem_mem hi⟩) := by
  have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
  simp only [mapActiveParam, List.getElem_map]
  split
  · rename_i c heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (ha.symm.trans hval.symm).trans heq
  · rename_i a' heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases Sum.inr.inj ((ha.symm.trans hval.symm).trans heq)
    rfl

theorem isPMatch_mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α))
    {f : {a : α // .inr a ∈ u} → β} (hf : Function.Injective f) :
    IsPMatch u (mapActiveParam u f) := by
  refine isPMatch_iff_getElem.mpr ⟨(length_mapActiveParam u f).symm, fun i hi =>
    ⟨fun c => ?_, fun j hj => ?_⟩⟩
  · rcases hu : u[i]'hi with c' | a
    · simp [getElem_mapActiveParam_inl u f hi hu]
    · simp [getElem_mapActiveParam_inr u f hi hu]
  · rcases hui : u[i]'hi with ci | ai <;> rcases huj : u[j]'hj with cj | aj
    · simp [getElem_mapActiveParam_inl u f hi hui, getElem_mapActiveParam_inl u f hj huj]
    · simp [getElem_mapActiveParam_inl u f hi hui, getElem_mapActiveParam_inr u f hj huj]
    · simp [getElem_mapActiveParam_inr u f hi hui, getElem_mapActiveParam_inl u f hj huj]
    · simp [getElem_mapActiveParam_inr u f hi hui, getElem_mapActiveParam_inr u f hj huj,
        hf.eq_iff]

/-- `mapActiveParam` along the restriction of a total map is `List.map`. -/
theorem mapActiveParam_eq_map {σ α β : Type*} (u : List (σ ⊕ α))
    {g : {a : α // .inr a ∈ u} → β} {f : α → β} (h : ∀ x, g x = f x.val) :
    mapActiveParam u g = u.map (Sum.map id f) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < u.length := by simpa using hi
  rw [List.getElem_map]
  rcases hui : u[i]'hi' with c | a
  · rw [getElem_mapActiveParam_inl u g hi' hui]
    rfl
  · rw [getElem_mapActiveParam_inr u g hi' hui, h]
    rfl

private noncomputable def partnerParam {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    (h : IsPMatch u v) (x : {a : α // .inr a ∈ u}) : {b : β // .inr b ∈ v} :=
  open scoped Classical in
  let i := u.idxOf (.inr x.val)
  have hi_u : i < u.length := List.idxOf_lt_length_of_mem x.property
  have hui : u[i]'hi_u = .inr x.val := List.getElem_idxOf hi_u
  have hi_v : i < v.length := h.1 ▸ hi_u
  match hvi : v[i]'hi_v with
  | .inl c => False.elim (by
      have hr := h.isRight_eq hi_u
      simp [hui, hvi] at hr)
  | .inr b => ⟨b, hvi ▸ List.getElem_mem hi_v⟩

private theorem partnerParam_spec {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    (h : IsPMatch u v) {k : ℕ} (hk : k < u.length) {a : α} (ha : u[k]'hk = .inr a) :
    v[k]'(h.1 ▸ hk) = .inr (partnerParam h ⟨a, ha ▸ List.getElem_mem hk⟩).val := by
  classical
  have hmem : (.inr a : σ ⊕ α) ∈ u := ha ▸ List.getElem_mem hk
  let i := u.idxOf (.inr a)
  have hi_u : i < u.length := List.idxOf_lt_length_of_mem hmem
  have hui : u[i]'hi_u = .inr a := List.getElem_idxOf hi_u
  have hi_v : i < v.length := h.1 ▸ hi_u
  have hk_v : k < v.length := h.1 ▸ hk
  have hu_eq : u[k]? = u[i]? := by
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi_u, ha, hui]
  have hv_eq : v[k]'hk_v = v[i]'hi_v := by
    have := (h.2.2 k i).mp hu_eq
    rwa [List.getElem?_eq_getElem hk_v, List.getElem?_eq_getElem hi_v, Option.some.injEq] at this
  rw [hv_eq]
  unfold partnerParam
  dsimp only
  split
  · rename_i c hvi
    have hr := h.isRight_eq hi_u
    change v[i]'hi_v = .inl c at hvi
    rw [hui, hvi] at hr
    cases hr
  · rename_i b hvi
    exact hvi

/-- Two p-strings p-match iff there is a bijection between their active parameters mapping `u`
to `v` while preserving static symbols. -/
theorem isPMatch_iff_exists_equiv {σ α β : Type*} (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) :
    IsPMatch u v ↔
      ∃ e : {a : α // .inr a ∈ u} ≃ {b : β // .inr b ∈ v},
        mapActiveParam u (fun x => (e x).val) = v := by
  constructor
  · intro h
    refine ⟨{
      toFun := partnerParam h
      invFun := partnerParam h.symm
      left_inv := fun ⟨a, ha⟩ => by
        obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
        have hvk := partnerParam_spec h hk hka
        have huk := partnerParam_spec h.symm (h.1 ▸ hk) hvk
        ext
        exact Sum.inr.inj (huk.symm.trans hka)
      right_inv := fun ⟨b, hb⟩ => by
        obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.mp hb
        have huk := partnerParam_spec h.symm hk hkb
        have hvk := partnerParam_spec h (h.1.symm ▸ hk) huk
        ext
        exact Sum.inr.inj (hvk.symm.trans hkb)
    }, List.ext_getElem (by simp only [length_mapActiveParam, h.1]) fun k hk1 hk2 => ?_⟩
    have hku : k < u.length := by simpa only [length_mapActiveParam] using hk1
    rcases huk : u[k]'hku with c | a
    · rw [getElem_mapActiveParam_inl u _ hku huk]
      have hvc : v[k]? = some (.inl c) :=
        (h.2.1 k c).mp (by rw [List.getElem?_eq_getElem hku, huk])
      rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hvc
      exact hvc.symm
    · rw [getElem_mapActiveParam_inr u _ hku huk]
      exact (partnerParam_spec h hku huk).symm
  · rintro ⟨e, he⟩
    rw [← he]
    exact isPMatch_mapActiveParam u (Subtype.val_injective.comp e.injective)

/-- Any mapping `Sum.map id f` that is injective on `u`'s active parameters produces a p-match. -/
theorem isPMatch_of_injOn_map {σ α β : Type*} (u : List (σ ⊕ α)) {f : α → β}
    (hf : Set.InjOn f {a : α | .inr a ∈ u}) :
    IsPMatch u (u.map (Sum.map id f)) := by
  rw [← mapActiveParam_eq_map u (g := fun x => f x.val) fun _ => rfl]
  exact isPMatch_mapActiveParam u fun x₁ x₂ hfx => Subtype.ext (hf x₁.property x₂.property hfx)

/-- Over a common parameter alphabet `α` (finite or infinite), two p-strings p-match iff there
exists a global permutation `π : Equiv.Perm α` renaming parameters of `u` to `v` while fixing
static symbols. -/
theorem isPMatch_iff_exists_perm {σ α : Type*} (u v : List (σ ⊕ α)) :
    IsPMatch u v ↔ ∃ π : Equiv.Perm α, u.map (Sum.map id π) = v := by
  classical
  refine ⟨fun h => ?_, fun ⟨π, hπ⟩ => hπ ▸ isPMatch_of_injOn_map u π.injective.injOn⟩
  obtain ⟨e, he⟩ := (isPMatch_iff_exists_equiv u v).mp h
  have : Finite {a : α | .inr a ∈ u} :=
    Finite.of_injective (β := {y // y ∈ u}) (fun x => ⟨.inr x.val, x.property⟩)
      fun x y hxy => Subtype.ext (Sum.inr_injective (congrArg Subtype.val hxy))
  exact ⟨e.extendSubtype, (mapActiveParam_eq_map u fun x =>
    (e.extendSubtype_apply_of_mem x.val x.property).symm).symm.trans he⟩

/-- When `β` is nonempty, `IsPMatch u v` yields a total parameter renaming `f : α → β` injective
on active parameters of `u`. -/
theorem exists_injOn_map_of_isPMatch {σ α β : Type*} [Nonempty β]
    {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) :
    ∃ f : α → β, Set.InjOn f {a : α | .inr a ∈ u} ∧ u.map (Sum.map id f) = v := by
  classical
  obtain ⟨e, he⟩ := (isPMatch_iff_exists_equiv u v).mp h
  let f : α → β := fun a =>
    if ha : (.inr a : σ ⊕ α) ∈ u then (e ⟨a, ha⟩).val else Classical.arbitrary β
  refine ⟨f, fun a₁ ha₁ a₂ ha₂ hfeq => ?_, he ▸ (mapActiveParam_eq_map u fun x => ?_).symm⟩
  · have ha₁' : (.inr a₁ : σ ⊕ α) ∈ u := ha₁
    have ha₂' : (.inr a₂ : σ ⊕ α) ∈ u := ha₂
    simp only [f, ha₁', ha₂', ↓reduceDIte] at hfeq
    exact congrArg Subtype.val (e.injective (Subtype.ext hfeq))
  · simp [f, x.property]

/-- Extending two equal-length p-strings by one symbol each preserves a p-match iff the new symbols
agree on static symbols and repeat exactly the same earlier positions. -/
theorem isPMatch_append_singleton_iff {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    {x : σ ⊕ α} {y : σ ⊕ β} (hlen : u.length = v.length) :
    IsPMatch (u ++ [x]) (v ++ [y]) ↔ IsPMatch u v ∧ (∀ c, x = .inl c ↔ y = .inl c) ∧
      ∀ j (hj : j < u.length), u[j] = x ↔ v[j]'(hlen ▸ hj) = y := by
  constructor
  · intro h
    obtain ⟨_, H⟩ := isPMatch_iff_getElem.mp h
    have hn : u.length < (u ++ [x]).length := by simp
    refine ⟨by simpa [hlen] using h.take u.length, fun c => ?_, fun j hj => ?_⟩
    · simpa [List.getElem_append, hlen] using (H u.length hn).1 c
    · have := (H j (by simp; omega)).2 _ hn
      have hjv : j < v.length := hlen ▸ hj
      simpa [List.getElem_append_left hj, List.getElem_append_left hjv, List.getElem_append,
        hlen] using this
  · rintro ⟨h, hx, hp⟩
    obtain ⟨_, H⟩ := isPMatch_iff_getElem.mp h
    refine isPMatch_iff_getElem.mpr ⟨by simp [hlen], fun i hi => ⟨fun c => ?_, fun j hj => ?_⟩⟩
    · have : (u ++ [x]).length = u.length + 1 := by simp
      simp only [List.getElem_append, List.getElem_singleton]
      split_ifs with h₁ h₂ h₂ <;> first | exact (H i h₁).1 c | exact hx c | omega
    · have : (u ++ [x]).length = u.length + 1 := by simp
      simp only [List.getElem_append, List.getElem_singleton]
      split_ifs <;> first
        | exact (H i ‹_›).2 j ‹_› | exact hp i ‹_› | exact eq_comm.trans ((hp j ‹_›).trans eq_comm)
        | omega | simp

/-! ## Baker's `prev` encoding (`pPrevEncode`) and substring horizon clipping (`pClipPrev`) -/

/-- Clip a `prev` code `x : σ ⊕ ℕ` to a local window offset `k`: parameter offsets exceeding `k`
referred to occurrences before the window start and become `0`. -/
@[expose] def pClipPrev {σ : Type*} (x : σ ⊕ ℕ) (k : ℕ) : σ ⊕ ℕ :=
  match x with
  | .inl c => .inl c
  | .inr d => .inr (if d ≤ k then d else 0)

@[simp]
theorem pClipPrev_inl {σ : Type*} (c : σ) (k : ℕ) : pClipPrev (.inl c : σ ⊕ ℕ) k = .inl c := rfl

@[simp]
theorem pClipPrev_inr {σ : Type*} (d k : ℕ) :
    pClipPrev (.inr d : σ ⊕ ℕ) k = .inr (if d ≤ k then d else 0) := rfl

/-- The last index of the parameter `a` in `pref`, if any. -/
@[expose] def pLastIdx? {σ α : Type*} [DecidableEq α] (pref : List (σ ⊕ α)) (a : α) :
    Option ℕ :=
  List.findLastMatchIdx? (fun y => decide (y.getRight? = some a)) pref

private theorem pLastIdx?_eq_none_iff {σ α : Type*} [DecidableEq α] {pref : List (σ ⊕ α)}
    {a : α} : pLastIdx? pref a = none ↔ (.inr a : σ ⊕ α) ∉ pref := by
  simp only [pLastIdx?, List.findLastMatchIdx?_eq_none_iff, decide_eq_false_iff_not,
    Sum.getRight?_eq_some_iff]
  exact ⟨fun h hm => h _ hm rfl, fun h y hy hya => h (hya ▸ hy)⟩

private theorem pLastIdx?_eq_some_iff {σ α : Type*} [DecidableEq α] {pref : List (σ ⊕ α)}
    {a : α} {r : ℕ} : pLastIdx? pref a = some r ↔ ∃ hr : r < pref.length,
      pref[r] = .inr a ∧ ∀ j (hj : j < pref.length), r < j → pref[j] ≠ .inr a := by
  simp [pLastIdx?, List.findLastMatchIdx?_eq_some_iff]

private theorem findLastMatchIdx?_eq_id_map {γ : Type*} (p : γ → Bool) (l : List γ) :
    List.findLastMatchIdx? p l = List.findLastMatchIdx? id (l.map p) := by
  simp [List.findLastMatchIdx?, List.foldl_map]

private theorem pLastIdx?_eq_of_forall_iff {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} {a : α} {b : β} (hlen : u.length = v.length)
    (h : ∀ j (hj : j < u.length), u[j] = .inr a ↔ v[j]'(hlen ▸ hj) = .inr b) :
    pLastIdx? u a = pLastIdx? v b := by
  have hmap : u.map (fun y => decide (y.getRight? = some a)) =
      v.map (fun y => decide (y.getRight? = some b)) :=
    List.ext_getElem (by simp [hlen]) fun j h₁ _ => by
      simpa [Sum.getRight?_eq_some_iff] using h j (by simpa using h₁)
  rw [pLastIdx?, pLastIdx?, findLastMatchIdx?_eq_id_map _ u, findLastMatchIdx?_eq_id_map _ v,
    hmap]

/-- Baker's `prev` code of the symbol `x` following the prefix `pref`: a static symbol is kept; a
parameter becomes `0` if it does not occur in `pref`, and otherwise the distance from the end of
`pref` back to its last occurrence there. -/
@[expose] def pPrevToken {σ α : Type*} [DecidableEq α] (pref : List (σ ⊕ α)) :
    (σ ⊕ α) → (σ ⊕ ℕ)
  | .inl c => .inl c
  | .inr a => .inr ((pLastIdx? pref a).elim 0 (pref.length - ·))

@[simp]
theorem pPrevToken_inl {σ α : Type*} [DecidableEq α] (pref : List (σ ⊕ α)) (c : σ) :
    pPrevToken pref (.inl c) = .inl c := rfl

/-- A parameter gets `prev` code `0` exactly on its first occurrence. -/
theorem pPrevToken_inr_eq_zero_iff {σ α : Type*} [DecidableEq α] {pref : List (σ ⊕ α)}
    {a : α} : pPrevToken pref (.inr a) = .inr 0 ↔ (.inr a : σ ⊕ α) ∉ pref := by
  simp only [pPrevToken, Sum.inr.injEq, ← pLastIdx?_eq_none_iff]
  rcases h : pLastIdx? pref a with _ | j
  · simp
  · have := (pLastIdx?_eq_some_iff.mp h).1
    simp only [Option.elim_some, reduceCtorEq, iff_false]
    omega

/-- A repeated parameter gets as `prev` code the positive distance `d` back to its most recent
occurrence. -/
theorem pPrevToken_inr_eq_inr_iff {σ α : Type*} [DecidableEq α] {pref : List (σ ⊕ α)}
    {a : α} {d : ℕ} (hd : 0 < d) :
    pPrevToken pref (.inr a) = .inr d ↔ ∃ hdl : d ≤ pref.length,
      pref[pref.length - d]'(by omega) = .inr a ∧
        ∀ j (hj : j < pref.length), pref.length - d < j → pref[j] ≠ .inr a := by
  simp only [pPrevToken, Sum.inr.injEq]
  rcases h : pLastIdx? pref a with _ | r
  · have := pLastIdx?_eq_none_iff.mp h
    exact iff_of_false (by simp; omega) fun ⟨_, hm, _⟩ => this (hm ▸ List.getElem_mem _)
  · obtain ⟨hr, hp, hl⟩ := pLastIdx?_eq_some_iff.mp h
    simp only [Option.elim_some]
    constructor
    · rintro rfl
      exact ⟨by omega, by simpa [Nat.sub_sub_self hr.le] using hp, fun j hj hrj =>
        hl j hj (by omega)⟩
    · rintro ⟨hdl, hm, hlast⟩
      rcases lt_trichotomy r (pref.length - d) with hlt | heq | hgt
      · exact absurd hm (hl _ _ hlt)
      · omega
      · exact absurd hp (hlast r hr hgt)

/-- Baker's `prev` encoding of a p-string `u : List (σ ⊕ α)` (`[Baker1996]`): position `i` holds
`pPrevToken (u.take i) u[i]`, so static symbols are preserved and each parameter is replaced by
`0` on its first occurrence or by the positive distance to its most recent prior occurrence. -/
@[expose] def pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) : List (σ ⊕ ℕ) :=
  u.mapIdx fun i x => pPrevToken (u.take i) x

@[simp]
theorem pPrevEncode_nil {σ α : Type*} [DecidableEq α] :
    pPrevEncode ([] : List (σ ⊕ α)) = [] :=
  rfl

@[simp]
theorem length_pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) :
    (pPrevEncode u).length = u.length :=
  List.length_mapIdx

theorem getElem_pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α))
    {i : ℕ} (hi : i < u.length) :
    (pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi) =
      pPrevToken (u.take i) (u[i]'hi) :=
  List.getElem_mapIdx ..

theorem pPrevEncode_append_singleton {σ α : Type*} [DecidableEq α]
    (u : List (σ ⊕ α)) (x : σ ⊕ α) :
    pPrevEncode (u ++ [x]) = pPrevEncode u ++ [pPrevToken u x] := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [length_pPrevEncode, List.length_append, List.length_singleton] at h₁
  rw [getElem_pPrevEncode _ (by simpa using h₁)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp h₁ with hi | rfl
  · rw [List.getElem_append_left (as := pPrevEncode u) (by simpa using hi),
      getElem_pPrevEncode u hi, List.getElem_append_left hi, List.take_append_of_le_length hi.le]
  · simp

@[simp]
theorem pPrevEncode_take {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) (k : ℕ) :
    pPrevEncode (u.take k) = (pPrevEncode u).take k := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [length_pPrevEncode, List.length_take] at h₁
  rw [getElem_pPrevEncode _ (by simpa using h₁), List.getElem_take, List.getElem_take,
    getElem_pPrevEncode u (by omega), List.take_take, Nat.min_eq_left (by omega)]

private theorem pLastIdx?_append {σ α : Type*} [DecidableEq α] (l₁ l₂ : List (σ ⊕ α)) (a : α) :
    pLastIdx? (l₁ ++ l₂) a = (pLastIdx? l₂ a).elim (pLastIdx? l₁ a) (some <| l₁.length + ·) := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [pLastIdx?]
  | append_singleton l₂ y ih =>
    simp only [pLastIdx?] at ih ⊢
    rw [← List.append_assoc, List.findLastMatchIdx?_append_singleton,
      List.findLastMatchIdx?_append_singleton, ih]
    split <;> simp

/-- Clipping the `prev` code after `l₁ ++ l₂` to the horizon `l₂.length` gives the code after
`l₂` alone. -/
private theorem pClipPrev_pPrevToken_append {σ α : Type*} [DecidableEq α]
    (l₁ l₂ : List (σ ⊕ α)) (x : σ ⊕ α) :
    pClipPrev (pPrevToken (l₁ ++ l₂) x) l₂.length = pPrevToken l₂ x := by
  rcases x with c | a
  · rfl
  simp only [pPrevToken, pClipPrev_inr, Sum.inr.injEq, pLastIdx?_append, List.length_append]
  rcases h₂ : pLastIdx? l₂ a with _ | j
  · rcases h₁ : pLastIdx? l₁ a with _ | j
    · simp
    · have := (pLastIdx?_eq_some_iff.mp h₁).1
      simp
      omega
  · have := (pLastIdx?_eq_some_iff.mp h₂).1
    simp only [Option.elim_some, show l₁.length + l₂.length - (l₁.length + j) = l₂.length - j by
      omega]
    simp

/-- **Substring horizon-clipping identity**: at offset `k` inside the suffix `t.drop s`, the
`prev` code equals `pClipPrev` of the global `prev` code at `s + k` (Baker's transform `f`,
`[Baker1996]`, Section 2, p. 30). -/
theorem getElem_pPrevEncode_drop {σ α : Type*} [DecidableEq α] (t : List (σ ⊕ α))
    {s k : ℕ} (hsk : s + k < t.length) :
    (pPrevEncode (t.drop s))[k]'(by rw [length_pPrevEncode, List.length_drop]; omega) =
      pClipPrev ((pPrevEncode t)[s + k]'(by rw [length_pPrevEncode]; exact hsk)) k := by
  rw [getElem_pPrevEncode _ (by simp; omega), getElem_pPrevEncode t hsk, List.getElem_drop,
    List.take_add]
  have h := pClipPrev_pPrevToken_append (t.take s) ((t.drop s).take k) (t[s + k]'hsk)
  rw [List.length_take_of_le (by simp; omega)] at h
  exact h.symm

/-- Clipping `pPrevToken t x` to horizon `j ≤ t.length` equals `pPrevToken` on the length-`j`
suffix `t.drop (t.length - j)`. -/
theorem pClipPrev_pPrevToken_eq_drop {σ α : Type*} [DecidableEq α]
    (t : List (σ ⊕ α)) (x : σ ⊕ α) {j : ℕ} (hj : j ≤ t.length) :
    pClipPrev (pPrevToken t x) j = pPrevToken (t.drop (t.length - j)) x := by
  have h := pClipPrev_pPrevToken_append (t.take (t.length - j)) (t.drop (t.length - j)) x
  rwa [List.take_append_drop, List.length_drop, Nat.sub_sub_self hj] at h

/-- Under `IsPMatch u v`, the next `prev` codes agree iff the next symbols extend the p-match. -/
private theorem pPrevToken_eq_iff {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) (x : σ ⊕ α) (y : σ ⊕ β) :
    pPrevToken u x = pPrevToken v y ↔ (∀ c, x = .inl c ↔ y = .inl c) ∧
      ∀ j (hj : j < u.length), u[j] = x ↔ v[j]'(h.1 ▸ hj) = y := by
  obtain ⟨hlen, H⟩ := isPMatch_iff_getElem.mp h
  rcases x with c | a <;> rcases y with c' | b
  · simp only [pPrevToken_inl, Sum.inl.injEq]
    exact ⟨by rintro rfl; exact ⟨fun _ => Iff.rfl, fun j hj => (H j hj).1 c⟩,
      fun ⟨hc, _⟩ => ((hc c).mp rfl).symm⟩
  · simp [pPrevToken]
  · simp [pPrevToken]
  simp only [pPrevToken, Sum.inr.injEq, reduceCtorEq, iff_self, implies_true, true_and]
  refine ⟨fun hd j hj => ?_, fun hp => by rw [pLastIdx?_eq_of_forall_iff hlen hp, hlen]⟩
  obtain hou | ⟨r, hou⟩ := Option.eq_none_or_eq_some (pLastIdx? u a)
  · have hov : pLastIdx? v b = none := by
      rcases hov : pLastIdx? v b with _ | r
      · rfl
      · have := (pLastIdx?_eq_some_iff.mp hov).1
        simp only [hou, hov, Option.elim_none, Option.elim_some] at hd
        omega
    exact iff_of_false (fun he => pLastIdx?_eq_none_iff.mp hou (he ▸ List.getElem_mem hj))
      fun he => pLastIdx?_eq_none_iff.mp hov (he ▸ List.getElem_mem _)
  obtain ⟨hr, pu, lu⟩ := pLastIdx?_eq_some_iff.mp hou
  obtain ⟨_, pv, lv⟩ : ∃ hr : r < v.length, v[r] = .inr b ∧
      ∀ j (hj : j < v.length), r < j → v[j] ≠ .inr b := by
    rw [← pLastIdx?_eq_some_iff]
    rcases hov : pLastIdx? v b with _ | r'
    · simp only [hou, hov, Option.elim_none, Option.elim_some] at hd
      omega
    · have := (pLastIdx?_eq_some_iff.mp hov).1
      simp only [hou, hov, Option.elim_some] at hd
      congr 1
      omega
  rcases lt_trichotomy j r with hjr | rfl | hrj
  · rw [← pu, ← pv]
    exact (H j hj).2 r hr
  · exact iff_of_true pu pv
  · exact iff_of_false (lu j hj hrj) (lv j _ hrj)

/-- **Baker's canonical `prev`-encoding theorem** (`[Baker1996]`, Section 2, p. 30):
two p-strings p-match if and only if their `prev` encodings are equal. -/
theorem pPrevEncode_eq_iff_isPMatch {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) :
    pPrevEncode u = pPrevEncode v ↔ IsPMatch u v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    rw [IsPMatch.nil_iff_nil, pPrevEncode_nil, eq_comm, ← List.length_eq_zero_iff,
      length_pPrevEncode, List.length_eq_zero_iff]
  | append_singleton u x ih =>
    rcases List.eq_nil_or_concat' v with rfl | ⟨v, y, rfl⟩
    · exact iff_of_false (fun he => by simpa using congrArg List.length he)
        fun h => by simpa using h.1
    by_cases hlen : u.length = v.length
    · rw [pPrevEncode_append_singleton, pPrevEncode_append_singleton,
        isPMatch_append_singleton_iff hlen]
      constructor
      · intro he
        obtain ⟨h₁, h₂⟩ := List.append_inj' he rfl
        have h := (ih v).mp h₁
        exact ⟨h, (pPrevToken_eq_iff h x y).mp (List.singleton_inj.mp h₂)⟩
      · rintro ⟨h, hxy⟩
        rw [(ih v).mpr h, (pPrevToken_eq_iff h x y).mpr hxy]
    · exact iff_of_false (fun he => hlen (by simpa using congrArg List.length he))
        fun h => hlen (by simpa using h.1)

instance {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) : Decidable (IsPMatch u v) :=
  decidable_of_iff _ (pPrevEncode_eq_iff_isPMatch u v)

/-! ## Pure-parameter ("isomorph") specialization -/

/-- Pure-parameter equivalence ("isomorphs"): `u : List α` and `v : List β` have the same length
and identical pairwise equality patterns (`u[i]? = u[j]? ↔ v[i]? = v[j]?`). -/
@[expose] def IsIsomorph {α β : Type*} (u : List α) (v : List β) : Prop :=
  u.length = v.length ∧ ∀ i j : ℕ, u[i]? = u[j]? ↔ v[i]? = v[j]?

theorem isPMatch_map_inr_iff {α β : Type*} (u : List α) (v : List β) :
    IsPMatch (u.map (.inr : α → Empty ⊕ α)) (v.map (.inr : β → Empty ⊕ β)) ↔ IsIsomorph u v := by
  unfold IsPMatch IsIsomorph
  have hinj_α : ∀ o₁ o₂ : Option α,
      o₁.map (.inr : α → Empty ⊕ α) = o₂.map .inr ↔ o₁ = o₂ := fun o₁ o₂ => by
    cases o₁ <;> cases o₂ <;> simp
  have hinj_β : ∀ o₁ o₂ : Option β,
      o₁.map (.inr : β → Empty ⊕ β) = o₂.map .inr ↔ o₁ = o₂ := fun o₁ o₂ => by
    cases o₁ <;> cases o₂ <;> simp
  simp only [List.length_map, List.getElem?_map, hinj_α, hinj_β]
  exact and_congr_right fun _ => ⟨And.right, fun h => ⟨fun _ c => c.elim, h⟩⟩

instance {α β : Type*} [DecidableEq α] [DecidableEq β] (u : List α) (v : List β) :
    Decidable (IsIsomorph u v) :=
  decidable_of_iff
    (IsPMatch (u.map (.inr : α → Empty ⊕ α)) (v.map (.inr : β → Empty ⊕ β)))
    (isPMatch_map_inr_iff u v)

namespace IsIsomorph

@[refl]
theorem refl {α : Type*} (u : List α) : IsIsomorph u u := ⟨rfl, fun _ _ => Iff.rfl⟩

@[symm]
theorem symm {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) : IsIsomorph v u :=
  ⟨h.1.symm, fun i j => (h.2 i j).symm⟩

theorem trans {α β γ : Type*} {u : List α} {v : List β} {w : List γ}
    (h₁ : IsIsomorph u v) (h₂ : IsIsomorph v w) : IsIsomorph u w :=
  ⟨h₁.1.trans h₂.1, fun i j => (h₁.2 i j).trans (h₂.2 i j)⟩

theorem take {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) (k : ℕ) :
    IsIsomorph (u.take k) (v.take k) := by
  rw [← isPMatch_map_inr_iff, List.map_take, List.map_take]
  exact ((isPMatch_map_inr_iff u v).mpr h).take k

theorem drop {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) (k : ℕ) :
    IsIsomorph (u.drop k) (v.drop k) := by
  rw [← isPMatch_map_inr_iff, List.map_drop, List.map_drop]
  exact ((isPMatch_map_inr_iff u v).mpr h).drop k

end IsIsomorph

/-- Two words over `α` are isomorphic iff some global permutation `π : Equiv.Perm α` maps `u`
to `v`. -/
theorem isIsomorph_iff_exists_perm {α : Type*} (u v : List α) :
    IsIsomorph u v ↔ ∃ π : Equiv.Perm α, u.map π = v := by
  rw [← isPMatch_map_inr_iff, isPMatch_iff_exists_perm]
  have hcomp (π : Equiv.Perm α) :
      (Sum.map (id : Empty → Empty) π ∘ (.inr : α → Empty ⊕ α)) =
        ((.inr : α → Empty ⊕ α) ∘ π) := rfl
  constructor
  · rintro ⟨π, hπ⟩
    rw [List.map_map, hcomp π, ← List.map_map] at hπ
    exact ⟨π, List.map_injective_iff.mpr Sum.inr_injective hπ⟩
  · rintro ⟨π, rfl⟩
    exact ⟨π, by rw [List.map_map, hcomp π, ← List.map_map]⟩

/-- Two words are isomorphic iff there is a bijection between their active letter sets mapping `u`
to `v`. -/
theorem isIsomorph_iff_exists_equiv {α β : Type*} (u : List α) (v : List β) :
    IsIsomorph u v ↔
      ∃ e : {a : α // a ∈ u} ≃ {b : β // b ∈ v},
        u.attach.map (fun x => (e x).val) = v := by
  rw [← isPMatch_map_inr_iff, isPMatch_iff_exists_equiv]
  let eu : {a : α // a ∈ u} ≃ {a : α // (.inr a : Empty ⊕ α) ∈ u.map .inr} :=
    Equiv.subtypeEquivRight fun _ => (List.mem_map_of_injective Sum.inr_injective).symm
  let ev : {b : β // b ∈ v} ≃ {b : β // (.inr b : Empty ⊕ β) ∈ v.map .inr} :=
    Equiv.subtypeEquivRight fun _ => (List.mem_map_of_injective Sum.inr_injective).symm
  have hmap (e : {a : α // a ∈ u} ≃ {b : β // b ∈ v}) :
      mapActiveParam (u.map (.inr : α → Empty ⊕ α))
        (fun x => (((eu.symm.trans e).trans ev) x).val) =
        (u.attach.map (fun x => (e x).val)).map (.inr : β → Empty ⊕ β) := by
    refine List.ext_getElem (by simp only [length_mapActiveParam, List.length_map,
      List.length_attach]) fun i hi1 _ => ?_
    have hi : i < u.length := by simpa only [length_mapActiveParam, List.length_map] using hi1
    have him : i < (u.map (.inr : α → Empty ⊕ α)).length := by
      simp only [List.length_map]; exact hi
    have hum_eq : (u.map (.inr : α → Empty ⊕ α))[i]'him = .inr (u[i]'hi) := List.getElem_map _
    have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
    have hatt : (u.attach[i]'hia).val = u[i]'hi :=
      congrArg Subtype.val (List.getElem_attach hia)
    rw [getElem_mapActiveParam_inr _ _ him hum_eq]
    simp only [List.getElem_map, Equiv.trans_apply, Sum.inr.injEq]
    exact congrArg (fun x => (e x).val) (Subtype.ext hatt.symm)
  constructor
  · rintro ⟨e, he⟩
    let e' : {a : α // a ∈ u} ≃ {b : β // b ∈ v} := (eu.trans e).trans ev.symm
    have heq : (eu.symm.trans e').trans ev = e := by
      ext x; simp [e']
    refine ⟨e', List.map_injective_iff.mpr (@Sum.inr_injective Empty β) ?_⟩
    rw [← hmap e', heq, he]
  · rintro ⟨e, he⟩
    exact ⟨(eu.symm.trans e).trans ev, by rw [hmap e, he]⟩

/-- Mapping `u` by any `f : α → β` injective on `u`'s letters produces an isomorph of `u`. -/
theorem isIsomorph_of_injOn_map {α β : Type*} (u : List α) {f : α → β}
    (hf : Set.InjOn f {a : α | a ∈ u}) :
    IsIsomorph u (u.map f) := by
  rw [← isPMatch_map_inr_iff]
  have hf' : Set.InjOn f {a : α | (.inr a : Empty ⊕ α) ∈ u.map .inr} := by
    intro a₁ ha₁ a₂ ha₂ hfeq
    exact hf ((List.mem_map_of_injective Sum.inr_injective).mp ha₁)
      ((List.mem_map_of_injective Sum.inr_injective).mp ha₂) hfeq
  have hcomp : (Sum.map (id : Empty → Empty) f ∘ (.inr : α → Empty ⊕ α)) =
      ((.inr : β → Empty ⊕ β) ∘ f) := rfl
  have hpm := isPMatch_of_injOn_map (u.map (.inr : α → Empty ⊕ α)) hf'
  rwa [List.map_map, hcomp, ← List.map_map] at hpm

/-- When `β` is nonempty, `IsIsomorph u v` yields a total `f : α → β` injective on `u`'s
letters with `u.map f = v`. -/
theorem exists_injOn_map_of_isIsomorph {α β : Type*} [Nonempty β]
    {u : List α} {v : List β} (h : IsIsomorph u v) :
    ∃ f : α → β, Set.InjOn f {a : α | a ∈ u} ∧ u.map f = v := by
  obtain ⟨f, hf, hmap⟩ := exists_injOn_map_of_isPMatch ((isPMatch_map_inr_iff u v).mpr h)
  have hcomp : (Sum.map (id : Empty → Empty) f ∘ (.inr : α → Empty ⊕ α)) =
      ((.inr : β → Empty ⊕ β) ∘ f) := rfl
  rw [List.map_map, hcomp, ← List.map_map] at hmap
  exact ⟨f, fun a₁ ha₁ a₂ ha₂ hfeq =>
    hf (List.mem_map_of_mem ha₁) (List.mem_map_of_mem ha₂) hfeq,
    List.map_injective_iff.mpr Sum.inr_injective hmap⟩

/-- Pure-parameter horizon clipping: `d` if `d ≤ k`, else `0`. -/
@[expose] def clipPrev (d k : ℕ) : ℕ :=
  if d ≤ k then d else 0

/-- Pure-parameter `prev` encoding (`List α → List ℕ`), replacing each first occurrence by `0`
and each subsequent occurrence by the distance to its most recent occurrence. -/
@[expose] def prevEncode {α : Type*} [DecidableEq α] (u : List α) : List ℕ :=
  (pPrevEncode (u.map (.inr : α → Empty ⊕ α))).map fun
    | .inl c => c.elim
    | .inr d => d

theorem pPrevEncode_map_inr {α : Type*} [DecidableEq α] (u : List α) :
    pPrevEncode (u.map (.inr : α → Empty ⊕ α)) =
      (prevEncode u).map (.inr : ℕ → Empty ⊕ ℕ) := by
  unfold prevEncode
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (pPrevEncode (u.map (.inr : α → Empty ⊕ α)))]
  refine List.map_congr_left fun x _ => ?_
  rcases x with c | d
  · exact c.elim
  · rfl

@[simp]
theorem length_prevEncode {α : Type*} [DecidableEq α] (u : List α) :
    (prevEncode u).length = u.length := by
  simp [prevEncode]

@[simp]
theorem prevEncode_take {α : Type*} [DecidableEq α] (u : List α) (k : ℕ) :
    prevEncode (u.take k) = (prevEncode u).take k := by
  simp [prevEncode, List.map_take]

/-- Pure-parameter `prev` invariant: `prevEncode u = prevEncode v ↔ IsIsomorph u v`. -/
theorem prevEncode_eq_iff_isIsomorph {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : List α) (v : List β) :
    prevEncode u = prevEncode v ↔ IsIsomorph u v := by
  rw [← isPMatch_map_inr_iff, ← pPrevEncode_eq_iff_isPMatch, pPrevEncode_map_inr,
    pPrevEncode_map_inr]
  exact ⟨congrArg (List.map (.inr : ℕ → Empty ⊕ ℕ)), fun h =>
    List.map_injective_iff.mpr Sum.inr_injective h⟩

/-- Pure-parameter substring clipping:
`(prevEncode (t.drop s))[k] = clipPrev (prevEncode t)[s + k] k`. -/
theorem getElem_prevEncode_drop {α : Type*} [DecidableEq α] (t : List α)
    {s k : ℕ} (hsk : s + k < t.length) :
    (prevEncode (t.drop s))[k]'(by rw [length_prevEncode, List.length_drop]; omega) =
      clipPrev ((prevEncode t)[s + k]'(by rw [length_prevEncode]; exact hsk)) k := by
  have hmap := getElem_pPrevEncode_drop (t.map (.inr : α → Empty ⊕ α))
    (s := s) (k := k) (by rw [List.length_map]; exact hsk)
  simp only [← List.map_drop, pPrevEncode_map_inr, List.getElem_map, pClipPrev_inr,
    Sum.inr.injEq] at hmap
  exact hmap

/-! ### Boundary sanity checks -/

-- Mixed static + parameter matching: static mismatch blocks an otherwise valid parameter renaming.
private example :
    ¬ IsPMatch ([.inr 'x', .inl 0, .inr 'x'] : List (ℕ ⊕ Char))
               ([.inr 1,   .inl 1, .inr 1]   : List (ℕ ⊕ ℕ)) := by
  decide

-- Window clipping: `'a'` at index 0 is outside `drop 1`, so its reappearance at index 2 (offset 1
-- inside `drop 1`) has global `prev` distance 2 > 1 and clips to 0.
private example :
    prevEncode ['a', 'b', 'a'] = [0, 0, 2] ∧
      prevEncode (['a', 'b', 'a'].drop 1) = [0, 0] ∧
      clipPrev 2 1 = 0 := by
  decide

end Cslib.Algorithms.Lean.ParameterizedMatching
