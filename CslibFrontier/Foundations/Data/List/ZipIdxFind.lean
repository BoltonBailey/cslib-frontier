/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Indexed first-match lookup via `List.zipIdx.find?`

Specification, existence, append-stability, and pointwise-agreement lemmas for locating the first
matching element and its index via `(l.zipIdx).find?`.

## Main results

* `Cslib.List.spec_of_find?_zipIdx_eq_some`: extracts the bounds, element equality, and predicate
  witness from `l.zipIdx.find? pred = some (a, k)`.
* `Cslib.List.exists_find?_zipIdx_of_any`: derives a `zipIdx.find?` witness from `l.any p = true`.
* `Cslib.List.find?_zipIdx_append_of_some`: appending a suffix preserves an existing `zipIdx.find?`
  match.
* `Cslib.List.find?_zipIdx_map_snd_eq`: equal-length lists agreeing pointwise on `p` produce the
  same first-match index.
* `Cslib.List.find?_zipIdx_map_snd_eq_of_prefix_agree`: a longer list agreeing on `p` across the
  prefix of `l` preserves any first-match index found in `l`.
-/

public section

namespace Cslib.List

/-- If `l.zipIdx.find? pred = some (a, k)`, then `k < l.length`, `l[k] = a`, and
`pred (a, k) = true`. -/
theorem spec_of_find?_zipIdx_eq_some {α : Type*} {l : List α} {pred : α × ℕ → Bool}
    {a : α} {k : ℕ} (hf : l.zipIdx.find? pred = some (a, k)) :
    ∃ hk : k < l.length, l[k] = a ∧ pred (a, k) = true := by
  have hget : l[k]? = some a :=
    List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
  obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp hget
  exact ⟨hk, heq, List.find?_some hf⟩

/-- If `l.any p = true`, then `l.zipIdx.find? (fun x => p x.1)` returns an element and its valid
index. -/
theorem exists_find?_zipIdx_of_any {α : Type*} (l : List α) (p : α → Bool)
    (hany : l.any p = true) :
    ∃ a i, l.zipIdx.find? (fun x => p x.1) = some (a, i) ∧ i < l.length ∧
      l[i]? = some a ∧ p a = true := by
  cases hf : l.zipIdx.find? (fun x => p x.1) with
  | none =>
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a, ha, hpa⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hmem : (l[i], i) ∈ l.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have := List.find?_eq_none.mp hf (l[i], i) hmem
    simp [hpa] at this
  | some x =>
    rcases x with ⟨a, i⟩
    obtain ⟨hi, hget, hpa⟩ := spec_of_find?_zipIdx_eq_some hf
    exact ⟨a, i, rfl, hi, by rw [List.getElem?_eq_getElem hi, hget], hpa⟩

/-- Appending a suffix preserves an existing `List.zipIdx.find?` match. -/
theorem find?_zipIdx_append_of_some {α : Type*} (l l' : List α) (pred : α × ℕ → Bool)
    {x : α × ℕ} (h : l.zipIdx.find? pred = some x) :
    (l ++ l').zipIdx.find? pred = some x := by
  have hz : (l ++ l').zipIdx = l.zipIdx ++ l'.zipIdx l.length := by
    simpa [Nat.zero_add] using List.zipIdx_append (xs := l) (ys := l') (k := 0)
  rw [hz, List.find?_append, h]
  rfl

/-- Two equal-length lists agreeing pointwise on predicate `p` yield the same first-match index in
`zipIdx.find?`. -/
theorem find?_zipIdx_map_snd_eq {α : Type*} {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (p : α → Bool) (hpoint : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p l₁[k] = p l₂[k]) :
    (l₁.zipIdx.find? fun x => p x.1).map Prod.snd =
      (l₂.zipIdx.find? fun x => p x.1).map Prod.snd := by
  have hgen : ∀ (n : ℕ) (xs ys : List α), xs.length = ys.length →
      (∀ k (h1 : k < xs.length) (h2 : k < ys.length), p xs[k] = p ys[k]) →
      ((xs.zipIdx n).find? fun x => p x.1).map Prod.snd =
        ((ys.zipIdx n).find? fun x => p x.1).map Prod.snd := by
    intro n xs
    induction xs generalizing n with
    | nil =>
      intro ys hly _
      cases ys <;> simp_all
    | cons x xs ih =>
      intro ys hly hpt
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        simp only [List.zipIdx_cons, List.find?_cons]
        have h0 := hpt 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        rw [h0]
        cases p y
        · exact ih (n + 1) ys (by simpa using hly) fun k hk1 hk2 =>
            hpt (k + 1) (by simpa using hk1) (by simpa using hk2)
        · rfl
  exact hgen 0 l₁ l₂ hlen hpoint

/-- If `l` matches `p` at first index `i` and `l'` extends `l` while agreeing on `p` at every
position `< l.length`, then `l'.zipIdx.find? (fun x => p x.1)` also hits index `i`. -/
theorem find?_zipIdx_map_snd_eq_of_prefix_agree {α : Type*} {l l' : List α} (p : α → Bool)
    (hpref : ∀ k (hk : k < l.length), ∃ hk' : k < l'.length, p l'[k] = p l[k])
    {a : α} {i : ℕ} (hf : l.zipIdx.find? (fun x => p x.1) = some (a, i)) :
    (l'.zipIdx.find? fun x => p x.1).map Prod.snd = some i := by
  have hle : l.length ≤ l'.length := by
    by_cases h0 : l.length = 0
    · omega
    · obtain ⟨hk', _⟩ := hpref (l.length - 1) (by omega)
      omega
  have htake : ((l'.take l.length).zipIdx.find? fun x => p x.1).map Prod.snd = some i := by
    have hEq := find?_zipIdx_map_snd_eq (l₁ := l'.take l.length) (l₂ := l)
      (by simp [Nat.min_eq_left hle]) p fun k _ hk2 => by
        obtain ⟨_, hp⟩ := hpref k hk2
        simp only [List.getElem_take, hp]
    rw [hEq, hf]
    rfl
  cases hft : (l'.take l.length).zipIdx.find? fun x => p x.1 with
  | none => simp [hft] at htake
  | some x =>
    have happ := find?_zipIdx_append_of_some (l'.take l.length) (l'.drop l.length) _ hft
    rw [List.take_append_drop] at happ
    rw [happ]
    simpa [hft] using htake

end Cslib.List
