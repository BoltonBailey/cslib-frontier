/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.LocalMap
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Basic
public import Mathlib.Tactic.GCongr.Core

/-!
# Tensors over a finite set of parties, restrictions and covers

A tensor over a finite set `I` of *parties* with entries in `K` (`Cslib.PartyTensor K I`) has,
for each party `p`, a finite index set `Index p` (the leg of `p`), and an entry for each choice
of one index per party. The order-three tensors of bilinear complexity (`Cslib.Tensor`) have
three parties and index types fixed in their type; here there may be any finite set of parties,
and the index sets are part of the tensor.

Following Strassen, `s` is a *restriction* of `t`, written `s ≤ t`, when `s` arises from `t`
by one linear map on each leg: `s x = ∑ y, (∏ p, L p (x p) (y p)) * t y`. Restriction is a preorder
(`PartyTensor.instPreorder`) and is compatible with the product, party by party
(`MulLeftMono`, `MulRightMono`), so `mul_le_mul'` and `gcongr` apply to it. `s` is *covered*
by a finite family `b` (`PartyTensor.CoveredBy`) when `s` is a sum of restrictions of the
members of `b`, one of each (a restriction may be `0`).

The constructions are the product `s * t` (Kronecker product, party by party) and its unit `1`,
the product `prod b` of a finite family, the powers `t ^ k`, the *push-forward* `push π t`,
which gives the leg `j` of a tensor over `J` to the party `π j`, the unit tensor `unit K J r`
of size `r` and the wire `wire K n p q` of dimension `n` between two parties.

## Main definitions

* `Cslib.PartyTensor`: tensors over a finite set of parties.
* `Cslib.PartyTensor.LocalMap.Computes`: the specification of a restriction program.
* `Cslib.PartyTensor.prod`, `Cslib.PartyTensor.push`, `Cslib.PartyTensor.unit`,
  `Cslib.PartyTensor.wire`: products of families, push-forwards, unit tensors and wires.
* `Cslib.PartyTensor.mapEntries`: changing coefficients along a map.
* `Cslib.PartyTensor.CoveredBy`: sums of restrictions.

## Main results

* `Cslib.PartyTensor.instPreorder`: restriction is a preorder, compatible with products
  (`Cslib.PartyTensor.prod_le_prod`) and push-forwards (`Cslib.PartyTensor.push_le_push`).
* `Cslib.PartyTensor.le_of_map`: a tensor whose entries are those of `t` at a leg-wise map of
  the indices, times leg-wise factors, is a restriction of `t`.
* `Cslib.PartyTensor.CoveredBy.bind`, `Cslib.PartyTensor.CoveredBy.of_le`,
  `Cslib.PartyTensor.CoveredBy.mono`, `Cslib.PartyTensor.CoveredBy.mul`,
  `Cslib.PartyTensor.CoveredBy.push`, `Cslib.PartyTensor.CoveredBy.mapEntries`:
  covers compose and are compatible with the operations.
* `Cslib.PartyTensor.push_coveredBy_iff`: a cover after regrouping legs splits into a cover
  before regrouping. Each regrouped term is a restriction of its supplier.
* `Cslib.PartyTensor.CoveredBy.exists_entry_ne_zero`: a cover of a tensor with a nonzero entry
  has a member with a nonzero entry.
* `Cslib.PartyTensor.exists_push_entry_ne_zero_iff`: a push-forward has a nonzero entry exactly
  when the tensor does.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  §A.1 of the paper; modules `Ov.Core.Tensor` and `Ov.Core.Basic`
-/

@[expose] public section

namespace Cslib

open Finset

/-- A tensor over the parties `I` with entries in `K`: for each party `p` a finite index set
`Index p`, and an entry for each choice of one index per party. The zero array is allowed. -/
structure PartyTensor (K : Type*) (I : Type) where
  /-- The index set of the leg of a party. -/
  Index : I → Type
  [fintype : ∀ p, Fintype (Index p)]
  [decEq : ∀ p, DecidableEq (Index p)]
  /-- The entry at a choice of one index per party. -/
  entry : (∀ p, Index p) → K

attribute [instance] PartyTensor.fintype PartyTensor.decEq

namespace PartyTensor

variable {K : Type*} {I J : Type}

/-! ### Constructions -/

/-- The push-forward: the leg `j` of a tensor over `J` is given to the party `π j`. A party may
get several legs, or none (then its index set has one element). -/
def push [DecidableEq I] [Fintype J] [DecidableEq J] (π : J → I) (t : PartyTensor K J) :
    PartyTensor K I where
  Index q := ∀ j : {j : J // π j = q}, t.Index j.val
  entry x := t.entry (fun j => x (π j) ⟨j, rfl⟩)

theorem push_entry [DecidableEq I] [Fintype J] [DecidableEq J] (π : J → I) (t : PartyTensor K J)
    (x : ∀ q, (push π t).Index q) : (push π t).entry x = t.entry (fun j => x (π j) ⟨j, rfl⟩) :=
  rfl

/-- A nonzero entry remains nonzero at the corresponding indices of the push-forward. -/
theorem push_entry_ne_zero [Zero K] [DecidableEq I] [Fintype J] [DecidableEq J]
    (π : J → I) {t : PartyTensor K J} {y : ∀ j, t.Index j} (hy : t.entry y ≠ 0) :
    (push π t).entry (fun _ j => y j.val) ≠ 0 :=
  hy

/-- The push-forward has a nonzero entry exactly when the tensor does. -/
theorem exists_push_entry_ne_zero_iff [Zero K] [DecidableEq I] [Fintype J] [DecidableEq J]
    (π : J → I) (t : PartyTensor K J) :
    (∃ x, (push π t).entry x ≠ 0) ↔ ∃ y, t.entry y ≠ 0 :=
  ⟨fun ⟨_, hx⟩ => ⟨_, hx⟩, fun ⟨_, hy⟩ => ⟨_, push_entry_ne_zero π hy⟩⟩

/-- The same legs with another array. -/
def withEntry (t : PartyTensor K I) (v : (∀ p, t.Index p) → K) : PartyTensor K I where
  Index := t.Index
  entry := v

@[simp] theorem withEntry_entry (t : PartyTensor K I) (v : (∀ p, t.Index p) → K) :
    (t.withEntry v).entry = v := rfl

/-- Apply a map to the coefficients, preserving every party's index set. -/
def mapEntries {L : Type*} (f : K → L) (t : PartyTensor K I) : PartyTensor L I where
  Index := t.Index
  entry x := f (t.entry x)

private theorem mapEntries_eq {L : Type*} (f : K → L) (t : PartyTensor K I)
    (v : (∀ i, t.Index i) → L) (h : ∀ x, f (t.entry x) = v x) :
    mapEntries f t = { Index := t.Index, entry := v } :=
  congrArg (fun e : (∀ i, t.Index i) → L =>
    ({ Index := t.Index, entry := e } : PartyTensor L I)) (funext h)

section Constructions

variable [CommSemiring K]

/-- The tensor `1`: all legs one-dimensional, the entry `1`. -/
instance : One (PartyTensor K I) := ⟨{ Index := fun _ => Unit, entry := fun _ => 1 }⟩

/-- The product (Kronecker product, party by party). -/
instance : Mul (PartyTensor K I) where
  mul s t :=
    { Index := fun p => s.Index p × t.Index p
      entry := fun x : ∀ p, s.Index p × t.Index p =>
        s.entry (fun p => (x p).1) * t.entry (fun p => (x p).2) }

/-- The product of a finite family. -/
def prod {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → PartyTensor K I) : PartyTensor K I where
  Index p := ∀ k, (b k).Index p
  entry x := ∏ k, (b k).entry (fun p => x p k)

/-- The `k`-th power, the product of `k` copies: its indices are `k`-tuples. -/
instance : Pow (PartyTensor K I) ℕ := ⟨fun t k => prod fun _ : Fin k => t⟩

/-- The unit tensor `⟨r⟩_J` of size `r`: the entry is `1` where all indices agree. -/
def unit (K : Type*) [CommSemiring K] (J : Type) [Fintype J] (r : ℕ) : PartyTensor K J where
  Index _ := Fin r
  entry x := if ∀ i j, x i = x j then 1 else 0

/-- The wire `⟨n⟩_pq` of dimension `n` between the parties `p` and `q`. -/
def wire (K : Type*) [CommSemiring K] {I : Type} [DecidableEq I] (n : ℕ) (p q : I) :
    PartyTensor K I :=
  push ![p, q] (unit K (Fin 2) n)

@[simp] theorem one_entry (x : ∀ p, (1 : PartyTensor K I).Index p) :
    (1 : PartyTensor K I).entry x = 1 := rfl

theorem mul_entry (s t : PartyTensor K I) (x : ∀ p, (s * t).Index p) :
    (s * t).entry x = s.entry (fun p => (x p).1) * t.entry (fun p => (x p).2) := rfl

theorem prod_entry {κ : Type} [Fintype κ] [DecidableEq κ] (b : κ → PartyTensor K I)
    (x : ∀ p, (prod b).Index p) : (prod b).entry x = ∏ k, (b k).entry (fun p => x p k) := rfl

theorem unit_entry [Fintype J] (r : ℕ) (x : J → Fin r) :
    (unit K J r).entry x = if ∀ i j, x i = x j then 1 else 0 := rfl

variable {L : Type*} [CommSemiring L]

@[simp] theorem mapEntries_one (φ : K →+* L) : mapEntries φ (1 : PartyTensor K I) = 1 :=
  mapEntries_eq φ 1 (fun _ => 1) fun _ => φ.map_one

@[simp] theorem mapEntries_mul (φ : K →+* L) (s t : PartyTensor K I) :
    mapEntries φ (s * t) = mapEntries φ s * mapEntries φ t :=
  mapEntries_eq φ (s * t) (mapEntries φ s * mapEntries φ t).entry
    fun x => φ.map_mul (s.entry fun p => (x p).1) (t.entry fun p => (x p).2)

@[simp] theorem mapEntries_prod {κ : Type} [Fintype κ] [DecidableEq κ] (φ : K →+* L)
    (b : κ → PartyTensor K I) :
    mapEntries φ (prod b) = prod (fun k => (b k).mapEntries φ) :=
  mapEntries_eq φ (prod b) (prod fun k => (b k).mapEntries φ).entry
    fun x => map_prod φ (fun k => (b k).entry (fun p => x p k)) Finset.univ

@[simp] theorem mapEntries_wire [DecidableEq I] (φ : K →+* L) (n : ℕ) (p q : I) :
    mapEntries φ (wire K n p q) = wire L n p q :=
  congrArg (push ![p, q]) <| mapEntries_eq φ (unit K (Fin 2) n) (unit L (Fin 2) n).entry
    fun (x : Fin 2 → Fin n) => by
      dsimp only [unit]
      split_ifs <;> simp [map_one, map_zero]

end Constructions

variable [CommSemiring K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ### Restrictions -/

/-- `s ≤ t` if a local program on input `t` computes `s`. -/
instance : LE (PartyTensor K I) :=
  ⟨fun s t => ∃ f : LocalMap K t.Index s.Index, f.Computes t.entry s.entry⟩

/-- If the entry of `s` at `x` is a product of leg-wise factors times the entry of `t` at
`g x`, where `g` acts leg by leg, then `s` is a restriction of `t`. -/
theorem le_of_map {s t : PartyTensor K I} (w : ∀ p, s.Index p → K) (g : ∀ p, s.Index p → t.Index p)
    (h : ∀ x, s.entry x = (∏ p, w p (x p)) * t.entry (fun p => g p (x p))) : s ≤ t :=
  ⟨.select w g, funext fun x => by rw [LocalMap.eval_select, h]⟩

/-- If the entry of `s` at `x` is the entry of `t` at `g x`, where `g` acts leg by leg, then `s`
is a restriction of `t`. -/
theorem le_of_entry_eq {s t : PartyTensor K I} (g : ∀ p, s.Index p → t.Index p)
    (h : ∀ x, s.entry x = t.entry (fun p => g p (x p))) : s ≤ t :=
  le_of_map (fun _ _ => 1) g (by simpa only [Finset.prod_const_one, one_mul] using h)

/-- Restriction is a preorder. -/
instance instPreorder : Preorder (PartyTensor K I) where
  le_refl t := ⟨.id K t.Index, LocalMap.eval_id t.entry⟩
  le_trans _ _ _ := by
    rintro ⟨g, hg⟩ ⟨f, hf⟩
    exact ⟨g.comp f, hf.comp hg⟩

/-- Independent implementations compute the product of their results. -/
theorem LocalMap.Computes.parallel {s t u v : PartyTensor K I}
    {f : LocalMap K s.Index u.Index} {g : LocalMap K t.Index v.Index}
    (hf : f.Computes s.entry u.entry) (hg : g.Computes t.entry v.entry) :
    (f.parallel g).Computes (s * t).entry (u * v).entry :=
  funext fun y => by
    rw [mul_entry, ← hf, ← hg]
    exact f.eval_parallel g s.entry t.entry y

private theorem mul_le_mul_aux {s t s' t' : PartyTensor K I} (h : s ≤ s') (h' : t ≤ t') :
    s * t ≤ s' * t' :=
  let ⟨f, hf⟩ := h
  let ⟨g, hg⟩ := h'
  ⟨f.parallel g, hf.parallel hg⟩

instance : MulLeftMono (PartyTensor K I) := ⟨fun _ _ _ h => mul_le_mul_aux le_rfl h⟩

instance : MulRightMono (PartyTensor K I) := ⟨fun _ _ _ h => mul_le_mul_aux h le_rfl⟩

/-- Products of families of restrictions are restrictions. -/
@[gcongr]
theorem prod_le_prod {κ : Type} [Fintype κ] [DecidableEq κ] {a b : κ → PartyTensor K I}
    (h : ∀ k, a k ≤ b k) : prod a ≤ prod b := by
  choose f hf using h
  exact ⟨.prod f, funext fun y => (LocalMap.eval_prod f (fun k => (b k).entry) y).trans
    (Finset.prod_congr rfl fun k _ => congrFun (hf k) _)⟩

/-- Restrictions stay restrictions when the legs are given to other parties. -/
@[gcongr]
theorem push_le_push (π : J → I) {s t : PartyTensor K J} (h : s ≤ t) : push π s ≤ push π t :=
  let ⟨f, hf⟩ := h
  ⟨f.push π, funext fun y => by
    rw [push_entry, ← hf]
    exact f.eval_push π t.entry y⟩

theorem monotone_push (π : J → I) : Monotone (push π : PartyTensor K J → PartyTensor K I) :=
  fun _ _ => push_le_push π

/-- `1` is a restriction of every tensor with a nonzero entry, if there is a party. -/
theorem one_le_of_entry_ne_zero {K : Type*} [Field K] [Nonempty I] {t : PartyTensor K I}
    {y : ∀ p, t.Index p} (h : t.entry y ≠ 0) : 1 ≤ t := by
  classical
  let p₀ : I := Classical.arbitrary I
  exact le_of_map (fun p _ => if p = p₀ then (t.entry y)⁻¹ else 1) (fun p _ => y p) fun _ => by
    simp [Finset.prod_ite_eq', h]

/-! ### Covers: sums of restrictions -/

/-- `s` is *covered* by the family `b`: it is a sum of restrictions of its members, one
restriction of each `b k` (which may be `0`). -/
def CoveredBy {κ : Type} [Fintype κ] (s : PartyTensor K I) (b : κ → PartyTensor K I) : Prop :=
  ∃ f : ∀ k, LocalMap K (b k).Index s.Index, ∀ x, s.entry x = ∑ k, (f k).eval (b k).entry x

/-- A cover survives a coefficient change by mapping each local restriction matrix. -/
theorem CoveredBy.mapEntries {L : Type*} [CommSemiring L] (φ : K →+* L)
    {κ : Type} [Fintype κ] {s : PartyTensor K I} {b : κ → PartyTensor K I}
    (h : s.CoveredBy b) :
    (s.mapEntries φ).CoveredBy (fun k => (b k).mapEntries φ) :=
  let ⟨A, hA⟩ := h
  ⟨fun k => (A k).map φ, fun x => (congrArg φ (hA x)).trans <| (map_sum φ _ _).trans <|
    Finset.sum_congr rfl fun k _ => ((A k).eval_map φ (b k).entry x).symm⟩

section Cover

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- `s` is covered by the `b k` if and only if its array is a sum of arrays, the `k`-th of which
is a restriction of `b k`. -/
theorem coveredBy_iff {s : PartyTensor K I} {b : κ → PartyTensor K I} :
    s.CoveredBy b ↔ ∃ v : κ → (∀ p, s.Index p) → K,
      (∀ x, s.entry x = ∑ k, v k x) ∧ ∀ k, s.withEntry (v k) ≤ b k :=
  ⟨fun ⟨L, hL⟩ => ⟨fun k => (L k).eval (b k).entry, hL, fun k => ⟨L k, rfl⟩⟩,
    fun ⟨v, hv, h⟩ => by
      choose L hL using h
      exact ⟨L, fun x => (hv x).trans (Finset.sum_congr rfl fun k _ => congrFun (hL k).symm x)⟩⟩

/-- If the array of `s` is the sum of the arrays `v k`, then `s` is covered by the tensors with
these arrays. -/
theorem CoveredBy.withEntry (s : PartyTensor K I) (v : κ → (∀ p, s.Index p) → K)
    (h : ∀ x, s.entry x = ∑ k, v k x) : s.CoveredBy fun k => s.withEntry (v k) :=
  coveredBy_iff.2 ⟨v, h, fun _ => le_rfl⟩

/-- A restriction is covered by a family with one member. -/
theorem CoveredBy.single {s t : PartyTensor K I} (h : s ≤ t) : s.CoveredBy fun _ : Unit => t :=
  let ⟨L, hL⟩ := h
  ⟨fun _ => L, fun x => by simpa using congrFun hL.symm x⟩

/-- A tensor whose array is `0` is covered by the empty family. -/
theorem CoveredBy.of_entry_eq_zero [IsEmpty κ] {s : PartyTensor K I} (h : ∀ x, s.entry x = 0)
    (b : κ → PartyTensor K I) : s.CoveredBy b :=
  ⟨fun k => isEmptyElim k, fun x => by simp [h]⟩

/-- A tensor covered by tensors whose arrays are `0` has array `0`. -/
theorem CoveredBy.entry_eq_zero {s : PartyTensor K I} {b : κ → PartyTensor K I}
    (h : s.CoveredBy b) (hb : ∀ k y, (b k).entry y = 0) (x : ∀ p, s.Index p) : s.entry x = 0 :=
  let ⟨L, hL⟩ := h
  (hL x).trans <| Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => by simp [hb k y]

/-- Some member of a cover of a tensor with a nonzero entry has a nonzero entry. -/
theorem CoveredBy.exists_entry_ne_zero {s : PartyTensor K I} {b : κ → PartyTensor K I}
    (h : s.CoveredBy b) {x : ∀ p, s.Index p} (hx : s.entry x ≠ 0) : ∃ k y, (b k).entry y ≠ 0 := by
  by_contra! hb
  exact hx (h.entry_eq_zero hb x)

/-- Covers compose: if `s` is covered by the `b k` and each `b k` by the `c k m`, then `s` is
covered by all the `c k m`. -/
theorem CoveredBy.bind {μ : κ → Type} [∀ k, Fintype (μ k)] {s : PartyTensor K I}
    {b : κ → PartyTensor K I} {c : ∀ k, μ k → PartyTensor K I} (h : s.CoveredBy b)
    (h' : ∀ k, (b k).CoveredBy (c k)) : s.CoveredBy fun x : Σ k, μ k => c x.1 x.2 := by
  obtain ⟨L, hL⟩ := h
  choose M hM using h'
  refine ⟨fun x => (L x.1).comp (M x.1 x.2), fun x => ?_⟩
  simp only [hL, Fintype.sum_sigma, fun k => show (b k).entry = _ from funext (hM k),
    LocalMap.eval_sum, LocalMap.eval_comp]

/-- A restriction of a covered tensor is covered by the same family. -/
theorem CoveredBy.of_le {s t : PartyTensor K I} {b : κ → PartyTensor K I} (h : s ≤ t)
    (h' : t.CoveredBy b) : s.CoveredBy b :=
  let ⟨L, hL⟩ := h
  let ⟨M, hM⟩ := h'
  ⟨fun k => L.comp (M k), fun x => by
    rw [← hL, show t.entry = _ from funext hM, LocalMap.eval_sum]
    simp only [LocalMap.eval_comp]⟩

/-- Each member of a cover may be replaced by a tensor of which it is a restriction. -/
theorem CoveredBy.mono {s : PartyTensor K I} {b c : κ → PartyTensor K I} (h : s.CoveredBy b)
    (h' : ∀ k, b k ≤ c k) : s.CoveredBy c :=
  let ⟨v, hv, h⟩ := coveredBy_iff.1 h
  coveredBy_iff.2 ⟨v, hv, fun k => (h k).trans (h' k)⟩

/-- The members of a cover may be renamed. -/
theorem CoveredBy.reindex {s : PartyTensor K I} {b : κ → PartyTensor K I} (h : s.CoveredBy b)
    (e : κ' ≃ κ) : s.CoveredBy fun k => b (e k) :=
  let ⟨L, hL⟩ := h
  ⟨fun k => L (e k), fun x => (hL x).trans (Fintype.sum_equiv e _ _ fun _ => rfl).symm⟩

/-- The product of two covered tensors is covered by the products of two members. -/
theorem CoveredBy.mul {s t : PartyTensor K I} {b : κ → PartyTensor K I} {c : κ' → PartyTensor K I}
    (h : s.CoveredBy b) (h' : t.CoveredBy c) :
    (s * t).CoveredBy fun k : κ × κ' => b k.1 * c k.2 :=
  let ⟨L, hL⟩ := h
  let ⟨M, hM⟩ := h'
  ⟨fun k => (L k.1).parallel (M k.2), fun x => by
    rw [mul_entry, hL, hM, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun k _ => ((L k.1).eval_parallel (M k.2) _ _ x).symm⟩

/-- A cover stays a cover when the legs are given to other parties. -/
theorem CoveredBy.push (π : J → I) {s : PartyTensor K J} {b : κ → PartyTensor K J}
    (h : s.CoveredBy b) : (push π s).CoveredBy fun k => PartyTensor.push π (b k) :=
  let ⟨L, hL⟩ := h
  ⟨fun k => (L k).push π, fun x => (hL _).trans <|
    Finset.sum_congr rfl fun k _ => ((L k).eval_push π (b k).entry x).symm⟩

/-- A cover of a push-forward splits into a cover on the original parties whose terms,
pushed forward separately, are restrictions of the corresponding suppliers. The placement
may merge parties or leave some fibers empty.

The forward direction isolates the step before applying a retraction in
[AnthropicVPVNP2026], module `Paper.Extension`, proof of `prop_extend_cover`, lines 48–62.
Here we reuse the same local maps and also give the converse. -/
theorem push_coveredBy_iff {π : J → I} {s : PartyTensor K J} {b : κ → PartyTensor K I} :
    (push π s).CoveredBy b ↔
      ∃ c : κ → PartyTensor K J, s.CoveredBy c ∧ ∀ k, push π (c k) ≤ b k :=
  ⟨fun ⟨L, hL⟩ =>
    let e := Equiv.piCongrFiberwise (f := π) fun _ => Equiv.refl _
    let v k := (L k).eval (b k).entry
    ⟨fun k => s.withEntry (v k ∘ e), CoveredBy.withEntry s _ (fun x => hL (e x)),
      fun k => ⟨L k, funext fun y => congrArg (v k) (e.apply_symm_apply y).symm⟩⟩,
    fun ⟨_, hc, hr⟩ => (hc.push π).mono hr⟩

end Cover

end PartyTensor

end Cslib
