/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Tactic.EncLen

/-!
# Tight streaming list-pass combinators in `ComputableInOWithOutput`

Single-pass streaming list operations built on
`Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_pair_list`. Unlike the general fold-based
combinators in `Complexity.BigO.Lists` (whose time is quadratic in the list length when an
accumulator grows with the list), these list-producing combinators stream emitted framed elements
directly to the output tape in time `O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)` (and
`ComputableInOWithOutput.streamAnyWith` composes `streamFilterWith` with `not' ∘ isEmpty'`,
materializing
the filtered list in workspace).

## Main definitions

* `Turing.MultiTapeTM.encStreamInput`: framed pair encoding of a state or parameter followed by a
  framed element list.
* `Turing.MultiTapeTM.streamEvens`: elements at even positions `0, 2, 4, …`.
* `Turing.MultiTapeTM.pairAdjacent`: combine consecutive disjoint pairs `(a, b)` of a list.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.streamFold`: single-pass streaming fold in
  `ComputableInOWithOutput`
  with affine-shift absorption on the state/element size bound.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamFold_const`: streaming fold from a fixed initial
  state.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamMap`: streaming `List.map`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamFilterWith`: streaming parameterized
  `List.filter`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamAnyWith`: streaming parameterized `List.any`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamEvens`: streaming `streamEvens`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamPairAdjacentWith`: streaming parameterized
  `pairAdjacent`.
-/

public section

namespace Turing.MultiTapeTM

/-- Framed pair encoding of a state or parameter (`encP`) paired with a framed list of elements
(`encList encA`): the framed state/parameter word appears first, followed by the framed element
words in list order. -/
abbrev encStreamInput {π α : Type*} (encP : π ↪ List Bool) (encA : α ↪ List Bool) :
    π × List α ↪ List Bool :=
  encProd encP (encList encA)

/-- Elements of a list at even indices `0, 2, 4, …`. -/
@[expose] def streamEvens {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: streamEvens rest

/-- Combine consecutive disjoint pairs `(a, b)` of a list via `f`, dropping any trailing unpaired
element. -/
@[expose] def pairAdjacent {α β : Type*} (f : α → α → β) : List α → List β
  | [] => []
  | [_] => []
  | a :: b :: rest => f a b :: pairAdjacent f rest

private theorem exists_encList_le_of_polyTime {α β γ : Type}
    {encArg : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encArg encB)
    {out : γ → List β} {len M : γ → ℕ} (k : ℕ)
    (hlen : ∀ x, (out x).length ≤ len x)
    (helem : ∀ x, ∀ b ∈ out x, ∃ a, b = f a ∧ (encArg a).length + 1 ≤ k * (M x + 1)) :
    ∃ d, (fun x => (encList encB (out x)).length) ≼ fun x => (len x + 1) * (M x + 1) ^ d := by
  obtain ⟨d, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c, hc⟩ := hdeg.inO.length_le
  refine ⟨d, 2 * (2 * c * (k + 1) ^ d) + 1, fun x => ?_⟩
  have h1 : 1 ≤ (k + 1) ^ d * (M x + 1) ^ d :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hlist := length_encList_le encB (out x)
    (b := 2 * c * (k + 1) ^ d * (M x + 1) ^ d) fun b hb => by
    obtain ⟨a, rfl, ha⟩ := helem x b hb
    have hpow : ((encArg a).length + 1) ^ d ≤ (k + 1) ^ d * (M x + 1) ^ d :=
      (Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))) d).trans_eq
        (Nat.mul_pow _ _ _)
    have := hc a
    nlinarith
  have hlen1 : 1 ≤ (M x + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc (encList encB (out x)).length
      ≤ len x * ((2 * (2 * c * (k + 1) ^ d) + 1) * (M x + 1) ^ d) :=
        hlist.trans (Nat.mul_le_mul (hlen x) (by nlinarith))
    _ ≤ (len x + 1) * ((2 * (2 * c * (k + 1) ^ d) + 1) * (M x + 1) ^ d) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (2 * (2 * c * (k + 1) ^ d) + 1) * ((len x + 1) * (M x + 1) ^ d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem pow_affine_le (k m d : ℕ) :
    (k * (m + 1) + 1) ^ d ≤ (k + 1) ^ d * (m + 1) ^ d := by
  calc (k * (m + 1) + 1) ^ d ≤ ((k + 1) * (m + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = (k + 1) ^ d * (m + 1) ^ d := Nat.mul_pow _ _ _

namespace ComputableInOWithOutput

/-- Single-pass streaming fold in `ComputableInOWithOutput` over a framed pair-encoded list
`(init x, elems x)` with polynomial-time `next`/`emit` callbacks, an affine-bounded per-round
state/element size bound `k * (lMax x + 1)`, and an output-length bound `B`. -/
theorem streamFold {α σ β γ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool}
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = encStreamInput encS encA (init x, elems x))
    {next : σ × α → σ} {emit : σ × α → List β} {g : γ → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    {lMax B : γ → ℕ} (k : ℕ)
    (hS : ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ k * (lMax x + 1))
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ k * (lMax x + 1))
    (hl : (fun x => (encList encB (g x)).length) ≼ B) :
    ∃ d, ComputableInOWithOutput g encIn (encList encB)
      (fun x => (encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d)
      (fun x => (lMax x + 1) ^ d + B x) := by
  obtain ⟨c, d, hf⟩ := ComputableInTimeAndSpace.streamFold_pair_list init elems hL hnext hemit hg
    (lMax := fun x => k * (lMax x + 1)) hS hA
  have hpow : (fun x => (k * (lMax x + 1) + 1) ^ d) ≼ fun x => (lMax x + 1) ^ d :=
    ⟨(k + 1) ^ d, fun x =>
      (pow_affine_le k (lMax x) d).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  refine ⟨d, (ComputableInO.of_bounds hf ?_ ?_).with_output_bound
    (hl.trans_le fun _ => Nat.le_add_left _ _)⟩
  · refine .const_mul c (.add (.add (.of_le fun _ => Nat.le_add_right _ _) ?_) (.const 1 _))
    exact (hpow.mul_left (fun x => (elems x).length + 1) fun _ =>
      Nat.one_le_pow _ _ (Nat.succ_pos _)).trans_le fun _ => Nat.le_add_left _ _
  · exact .const_mul c (.add (hpow.trans_le fun _ => Nat.le_add_right _ _) (.const 1 _))

/-- Single-pass streaming fold on `List α` starting from a fixed state `s₀ : σ`, absorbing the
constant `(encS s₀).length` and the affine factor `k` into the `ComputableInOWithOutput` constant.
-/
theorem streamFold_const {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    (s₀ : σ) {next : σ × α → σ} {emit : σ × α → List β} {g : List α → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ L, encList encB (g L) =
      streamEmit next (fun p => encList encB (emit p)) s₀ L)
    {lMax B : List α → ℕ} (k : ℕ)
    (hS : ∀ (L : List α) j, j ≤ L.length →
      (encS (streamState s₀ next L j)).length ≤ k * (lMax L + 1))
    (hA : ∀ (L : List α) j (hj : j < L.length),
      (encA L[j]).length ≤ k * (lMax L + 1))
    (hl : (fun L : List α => (encList encB (g L)).length) ≼ B) :
    ∃ d, ComputableInOWithOutput g (encList encA) (encList encB)
      (fun L => (encList encA L).length + (L.length + 1) * (lMax L + 1) ^ d)
      (fun L => (encList encA L).length + (lMax L + 1) ^ d + B L) := by
  let encIn : List α ↪ List Bool :=
    ⟨fun L => encStreamInput encS encA (s₀, L),
      fun _ _ h => (Prod.mk.inj ((encStreamInput encS encA).injective h)).2⟩
  obtain ⟨d, hsf⟩ := streamFold (encIn := encIn) (fun _ => s₀) id (fun _ => rfl)
    hnext hemit hg k hS hA hl
  have hwrap : ComputableInOWithOutput id (encList encA) encIn
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) :=
    (((ComputableInOWithOutput.constZero s₀).prod ComputableInOWithOutput.id').weaken (by bigO)
      (by bigO)).of_enc_eq
      fun _ => rfl
  refine ⟨d, (hsf.comp hwrap).mono (2 * (encS s₀).length + 3) (fun L => ?_) (fun L => ?_)⟩
  · change (encList encA L).length + ((encStreamInput encS encA (s₀, L)).length +
        (L.length + 1) * (lMax L + 1) ^ d) ≤ _
    have hm := Nat.mul_le_mul_right
      ((encList encA L).length + (L.length + 1) * (lMax L + 1) ^ d)
      (by omega : 2 ≤ 2 * (encS s₀).length + 3)
    enc_len [encStreamInput, Nat.mul_add, Nat.mul_one] at hm ⊢
  · dsimp only [id_eq]
    exact (by omega : _ ≤ _ + 1).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Streaming `List.map` in `ComputableInOWithOutput`: runs in time and space
`O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)`. -/
theorem streamMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ d, ComputableInOWithOutput (List.map f) (encList encA) (encList encB)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : Unit × α => q.1) (encProd encUnit encA) encUnit := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : Unit × α => [f q.2])
      (encProd encUnit encA) (encList encB) := by fun_prop
  have hg : ∀ L : List α, encList encB (L.map f) =
      streamEmit (fun q : Unit × α => q.1) (fun q => encList encB [f q.2]) () L := by
    intro L; induction L with | nil => rfl | cons a t ih => simp [streamEmit, encList_cons, ih]
  obtain ⟨d_out, hout⟩ := exists_encList_le_of_polyTime hf
    (out := List.map f) (len := List.length)
    (M := fun L => listMax (fun a => (encA a).length) L) 1
    (fun _ => by simp) fun L b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ⟨a, rfl, by have := le_listMax (f := fun a => (encA a).length) ha; omega⟩
  obtain ⟨d, hsf⟩ := streamFold_const (encA := encA) (encS := encUnit) (encB := encB) ()
    hnext hemit hg
    (lMax := fun L => listMax (fun a => (encA a).length) L) 1
    (fun _ _ _ => by simp [encUnit_apply])
    (fun L j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    hout
  refine ⟨max d d_out, hsf.mono 2 (fun L => ?_) (fun L => ?_)⟩
  · have hp := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1) (le_max_left d d_out))
    omega
  · have hp1 := (Nat.pow_le_pow_right (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1)
      (le_max_left d d_out)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < L.length + 1))
    have hp2 := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1) (le_max_right d d_out))
    omega

/-- Streaming parameterized `List.filter` in `ComputableInOWithOutput`: filters `L` by `p (par, ·)`
in
time `O(|encList L| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)` and space
`O(|encList L| + (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamFilterWith {π α : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {p : π × α → Bool} (hp : ComputableInPolyTime p (encProd encP encA) encBool) :
    ∃ d, ComputableInOWithOutput (fun q : π × List α => q.2.filter fun a => p (q.1, a))
      (encStreamInput encP encA) (encList encA)
      (fun q => (encList encA q.2).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encList encA q.2).length +
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : π × α => q.1) (encProd encP encA) encP := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : π × α => if p q then [q.2] else [])
      (encProd encP encA) (encList encA) := by fun_prop
  have hg : ∀ q : π × List α, encList encA (q.2.filter fun a => p (q.1, a)) =
      streamEmit (fun r : π × α => r.1)
        (fun r => encList encA (if p r then [r.2] else [])) q.1 q.2 := by
    rintro ⟨par, L⟩
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons, streamEmit]
      cases p (par, a) <;> simp [encList_cons, encList_nil, ih]
  obtain ⟨d, hsf⟩ := streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit hg
    (lMax := fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2)
    (B := fun q => (encList encA q.2).length) 1
    (fun q j _ => by simp only [streamState, List.foldl_fixed]; omega)
    (fun q j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    (BigOLe.of_le fun q => length_encList_sublist encA (List.filter_sublist))
  refine ⟨max d 1, hsf.mono 3 (fun q => ?_) (fun q => ?_)⟩
  · have hpow := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d 1))
    have hpar : (encP q.1).length ≤ (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d 1 :=
      ((by omega : (encP q.1).length ≤ _ + 1).trans
        (Nat.le_self_pow (by omega : max d 1 ≠ 0) _)).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
    enc_len
  · have hpow := Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d 1)
    omega

/-- Streaming parameterized `List.any` in `ComputableInOWithOutput`: tests whether any element of
`L`
satisfies `p (par, ·)` in time `O(|encList L| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)` and
space `O(|encList L| + (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamAnyWith {π α : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {p : π × α → Bool} (hp : ComputableInPolyTime p (encProd encP encA) encBool) :
    ∃ d, ComputableInOWithOutput (fun q : π × List α => q.2.any fun a => p (q.1, a))
      (encStreamInput encP encA) encBool
      (fun q => (encList encA q.2).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encList encA q.2).length +
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨d, hfilt⟩ := streamFilterWith hp
  refine
    ⟨d, ((ComputableInOWithOutput.not' (ComputableInOWithOutput.isEmpty' hfilt)).of_enc_eq fun q =>
      congrArg encBool ?_).mono 2 (fun q => ?_) (fun q => ?_)⟩
  · cases h : q.2.any fun a => p (q.1, a)
    · simp [List.filter_eq_nil_iff.2 fun a ha => by simpa using List.any_eq_false.1 h a ha]
    · obtain ⟨a, ha, hpa⟩ := List.any_eq_true.1 h
      have hne : (q.2.filter fun a => p (q.1, a)) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.2 ⟨ha, hpa⟩)
      simp [List.isEmpty_eq_false_iff.2 hne]
  · have := length_encList_sublist encA (List.filter_sublist (l := q.2) (p := fun a => p (q.1, a)))
    omega
  · have := length_encList_sublist encA (List.filter_sublist (l := q.2) (p := fun a => p (q.1, a)))
    omega

/-- Streaming `streamEvens` (keeping elements at even indices) in `ComputableInOWithOutput`: runs in
time
`O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)` and space
`O(|encList L| + (maxElemLen + 1) ^ d)`. -/
theorem streamEvens {α : Type} (encA : α ↪ List Bool) :
    ∃ d,
      ComputableInOWithOutput (Turing.MultiTapeTM.streamEvens (α := α)) (encList encA)
      (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : Bool × α => !q.1) (encProd encBool encA) encBool := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : Bool × α => if q.1 then [q.2] else [])
      (encProd encBool encA) (encList encA) := by fun_prop
  have hg : ∀ L : List α, encList encA (Turing.MultiTapeTM.streamEvens L) =
      streamEmit (fun q : Bool × α => !q.1)
        (fun q => encList encA (if q.1 then [q.2] else [])) true L := by
    intro L; induction L using Turing.MultiTapeTM.streamEvens.induct with
    | case1 => rfl
    | case2 _ => simp [Turing.MultiTapeTM.streamEvens, streamEmit, encList_cons, encList_nil]
    | case3 _ _ _ ih =>
      simp [Turing.MultiTapeTM.streamEvens, streamEmit, encList_cons, encList_nil, ih]
  have hsub : ∀ L : List α, (Turing.MultiTapeTM.streamEvens L).Sublist L := by
    intro L; induction L using Turing.MultiTapeTM.streamEvens.induct with
    | case1 => exact .slnil
    | case2 a => exact .cons_cons a .slnil
    | case3 a b _ ih => exact .cons_cons a (.cons b ih)
  obtain ⟨d, hsf⟩ := streamFold_const (encA := encA) (encS := encBool) (encB := encA) true
    hnext hemit hg
    (lMax := fun L => listMax (fun a => (encA a).length) L)
    (B := fun L => (encList encA L).length) 1
    (fun _ _ _ => by enc_len)
    (fun L j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    (BigOLe.of_le fun L => length_encList_sublist encA (hsub L))
  exact ⟨d, hsf.mono 2 (fun _ => by omega) (fun _ => by omega)⟩

private theorem pairAdjacent_streamEmit {π α β : Type*} (encB : β ↪ List Bool)
    (f : π → α → α → β) (p : π) :
    ∀ L : List α, encList encB (pairAdjacent (f p) L) =
      streamEmit (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
        (fun q => encList encB (q.1.2.elim [] fun a₀ => [f q.1.1 a₀ q.2])) (p, none) L
  | [] => rfl
  | [_] => by simp [pairAdjacent, streamEmit, encList_nil]
  | _ :: _ :: t => by
    simp [pairAdjacent, streamEmit, encList_cons, encList_nil, pairAdjacent_streamEmit encB f p t]

private theorem streamState_pairAdj_mem {π α : Type*} (p : π) (L : List α) (j : ℕ) :
    let st := streamState (p, (none : Option α))
      (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none)) L j
    st.1 = p ∧ (st.2 = none ∨ ∃ a ∈ L, st.2 = some a) := by
  have hfold : ∀ (xs : List α), (∀ a ∈ xs, a ∈ L) → ∀ s : Option α,
      (s = none ∨ ∃ a ∈ L, s = some a) →
      let st := xs.foldl (fun (st : π × Option α) (a : α) =>
        (st.1, st.2.elim (some a) fun _ => none)) (p, s)
      st.1 = p ∧ (st.2 = none ∨ ∃ a ∈ L, st.2 = some a) := by
    intro xs hsub s hs
    induction xs generalizing s with
    | nil => exact ⟨rfl, hs⟩
    | cons a t ih =>
      apply ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
      cases s
      · exact Or.inr ⟨a, hsub a List.mem_cons_self, rfl⟩
      · exact Or.inl rfl
  exact hfold (L.take j) (fun a ha => List.take_subset j L ha) none (Or.inl rfl)

private theorem pairAdjacent_mem_args {α β : Type*} {f : α → α → β} :
    ∀ L : List α, (pairAdjacent f L).length ≤ L.length ∧
      ∀ b ∈ pairAdjacent f L, ∃ a₀ ∈ L, ∃ a₁ ∈ L, b = f a₀ a₁
  | [] => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | [_] => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | a₀ :: a₁ :: t => by
    obtain ⟨hl, hm⟩ := pairAdjacent_mem_args (f := f) t
    refine ⟨by simp [pairAdjacent]; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a₀, by simp, a₁, by simp, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := hm b hb
      exact ⟨x, by simp [hx], y, by simp [hy], rfl⟩

/-- Streaming parameterized `pairAdjacent` in `ComputableInOWithOutput`: combines consecutive
disjoint pairs
`(a, b)` of `L` via `f par a b` in time and space
`O(|encStreamInput encP encA (par, L)| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamPairAdjacentWith {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π → α → α → β}
    (hf : ComputableInPolyTime (fun q : (π × α) × α => f q.1.1 q.1.2 q.2)
      (encProd (encProd encP encA) encA) encB) :
    ∃ d, ComputableInOWithOutput (fun q : π × List α => pairAdjacent (f q.1) q.2)
      (encStreamInput encP encA) (encList encB)
      (fun q => (encStreamInput encP encA q).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encStreamInput encP encA q).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  let encS := encProd encP (encSilentOption encA)
  let encWrap : π × List α ↪ List Bool :=
    ⟨fun q => encStreamInput encS encA ((q.1, none), q.2), fun _ _ h => by
      have h := (encStreamInput encS encA).injective h
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2⟩
  have hnext : ComputableInPolyTime
      (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
      (encProd encS encA) encS := by fun_prop
  have hemit : ComputableInPolyTime
      (fun q : (π × Option α) × α => q.1.2.elim [] fun a₀ => [f q.1.1 a₀ q.2])
      (encProd encS encA) (encList encB) :=
    ComputableInPolyTime.optionElimWithInput (by fun_prop) (by fun_prop)
      ((hf.comp (g := fun p : ((π × Option α) × α) × α => ((p.1.1.1, p.2), p.1.2))
        (by fun_prop)).cons' (by fun_prop))
  let M (q : π × List α) : ℕ := (encP q.1).length + listMax (fun a => (encA a).length) q.2
  obtain ⟨d_out, hout⟩ := exists_encList_le_of_polyTime hf
    (out := fun q : π × List α => pairAdjacent (f q.1) q.2) (len := fun q => q.2.length)
    (M := M) 6
    (fun q => (pairAdjacent_mem_args q.2).1) fun q b hb => by
      obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := (pairAdjacent_mem_args q.2).2 b hb
      have ha₀ := le_listMax (f := fun a => (encA a).length) h₀
      have ha₁ := le_listMax (f := fun a => (encA a).length) h₁
      exact ⟨((q.1, a₀), a₁), rfl, by dsimp only [M]; enc_len⟩
  obtain ⟨d, hsf⟩ := streamFold (encIn := encWrap) (fun q => (q.1, none)) Prod.snd (fun _ => rfl)
    hnext hemit (fun q => pairAdjacent_streamEmit encB f q.1 q.2)
    (lMax := M) (B := fun q => (q.2.length + 1) * (M q + 1) ^ d_out) 3
    (fun q j _ => by
      obtain ⟨h1, h2⟩ := streamState_pairAdj_mem q.1 q.2 j
      rcases h2 with h2 | ⟨a, ha, h2⟩
      · enc_len [encS, M, h1, h2]
      · have := le_listMax (f := fun a => (encA a).length) ha
        enc_len [encS, M, h1, h2])
    (fun q j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [M]; omega)
    hout
  have hwrap : ComputableInOWithOutput id (encStreamInput encP encA) encWrap
      (fun q => (encStreamInput encP encA q).length)
      (fun q => (encStreamInput encP encA q).length) :=
    (ComputableInOWithOutput.mono (by fun_prop : ComputableInOWithOutput
        (fun q : π × List α => ((q.1, (none : Option α)), q.2))
        (encStreamInput encP encA) (encStreamInput encS encA) _ _)
      3 (fun q => by dsimp only [encStreamInput, encS]; enc_len)
      (fun q => by dsimp only [encStreamInput, encS]; enc_len)).of_enc_eq fun _ => rfl
  refine ⟨max d d_out, (hsf.comp hwrap).mono 4 (fun q => ?_) (fun q => ?_)⟩
  · have hlen : (encWrap q).length ≤ 2 * (encStreamInput encP encA q).length + 3 := by
      change (encProd (encProd encP (encSilentOption encA)) (encList encA)
        ((q.1, none), q.2)).length ≤ _
      enc_len
    have hp := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ M q + 1) (le_max_left d d_out))
    dsimp only [M, id_eq] at hp ⊢; omega
  · have hp1 := (Nat.pow_le_pow_right (by omega : 1 ≤ M q + 1) (le_max_left d d_out)).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
    have hp2 := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ M q + 1) (le_max_right d d_out))
    dsimp only [M, id_eq] at hp1 hp2 ⊢; omega

end ComputableInOWithOutput

end Turing.MultiTapeTM
