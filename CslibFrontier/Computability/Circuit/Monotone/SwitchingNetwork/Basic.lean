/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Computability.Languages.Slice

import Cslib.Foundations.Relation.RelatesInSteps
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Monotone switching networks and directed `s-t` connectivity

This module defines bounded-step reachability (`reachIn`), undirected and directed monotone
switching networks (`MonotoneSwitchingEdge`, `MonotoneSwitchingNetwork`), their computable
evaluations (`evalUndir`, `evalDir`), `toDir`, `const`, the classes `MonotoneL` (`mL`) and
`MonotoneNL` (`mNL`) with `MonotoneL_subset_MonotoneNL`, and adjacency-matrix directed `s-t`
connectivity (`dirStConnectivity`, `dirDistStConnectivity`) together with its explicit `O(n)`
directed network (`dirStConnSwitchingNetwork`) and `dirStConnBitsLang_mem_MonotoneNL`.

## Main definitions

* `Cslib.Circuits.Monotone.reachIn`: bounded-step reachability along a relation.
* `Cslib.Circuits.Monotone.MonotoneSwitchingEdge`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork`: undirected and directed monotone switching
  networks over `n` Boolean inputs, with `evalUndir`, `evalDir`, `UndirComputes`, `DirComputes`,
  `toDir`, and `const`.
* `Cslib.Circuits.Monotone.MonotoneL`, `Cslib.Circuits.Monotone.MonotoneNL`: non-uniform
  polynomial-vertex undirected and directed monotone switching network classes (`mL` and `mNL`).
* `Cslib.Circuits.Monotone.dirAdj`, `Cslib.Circuits.Monotone.dirStConnectivity`,
  `Cslib.Circuits.Monotone.dirDistStConnectivity`,
  `Cslib.Circuits.Monotone.dirStConnSwitchingNetwork`, `Cslib.Circuits.Monotone.dirStConnBitsLang`:
  directed `s-t` connectivity, its `O(n)` directed switching network, and slice language.

## Main results

* `Cslib.Circuits.Monotone.reachIn_fin_iff_reflTransGen`,
  `Cslib.Circuits.Monotone.exists_injective_reachIn_of_reflTransGen`.
* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_eq_true`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalDir_eq_true`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.monotone_evalUndir`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.monotone_evalDir`.
* `Cslib.Circuits.Monotone.MonotoneL_subset_MonotoneNL`,
  `Cslib.Circuits.Monotone.computes_dirStConnSwitchingNetwork`,
  `Cslib.Circuits.Monotone.dirStConnBitsLang_mem_MonotoneNL`.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib

/-! ### Bounded-step reachability -/

/-- Bounded-step reachability along a relation `R`: `reachIn R k u v` holds iff `u` reaches `v`
in at most `k` steps along `R` (allowing staying put at each step). -/
@[expose] def reachIn {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, reachIn R k u w ∧ (w = v ∨ R w v)

instance instDecidableReachIn {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] : ∀ (k : ℕ) (u v : V), Decidable (reachIn R k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, _, _ =>
    letI : DecidableRel (reachIn R k) := instDecidableReachIn R k
    Fintype.decidableExistsFintype

@[local simp]
private theorem reachIn_zero {V : Type*} {R : V → V → Prop} {u v : V} :
    reachIn R 0 u v ↔ u = v := Iff.rfl

/-- Bounded-step reachability is monotone in the step bound. -/
theorem reachIn_mono {V : Type*} {R : V → V → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u v : V} (h : reachIn R k₁ u v) : reachIn R k₂ u v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ⟨v, ih, Or.inl rfl⟩

/-- Bounded-step reachability is reflexive for every step bound. -/
@[simp] theorem reachIn_refl {V : Type*} {R : V → V → Prop} (k : ℕ) (u : V) : reachIn R k u u :=
  reachIn_mono (Nat.zero_le k) rfl

private theorem reachIn_monotone_rel {V : Type*} {R₁ R₂ : V → V → Prop}
    (hR : ∀ u v, R₁ u v → R₂ u v) {k : ℕ} {u v : V} (h : reachIn R₁ k u v) :
    reachIn R₂ k u v := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨w, hw, rfl | hstep⟩
    · exact ⟨w, ih hw, Or.inl rfl⟩
    · exact ⟨w, ih hw, Or.inr (hR w v hstep)⟩

/-- Bounded-step reachability implies reflexive-transitive reachability. -/
theorem reachIn_imp_reflTransGen {V : Type*} {R : V → V → Prop} {k : ℕ} {u v : V}
    (h : reachIn R k u v) : Relation.ReflTransGen R u v := by
  induction k generalizing v with
  | zero => exact h ▸ .refl
  | succ k ih =>
    rcases h with ⟨w, hw, rfl | hstep⟩
    · exact ih hw
    · exact (ih hw).tail hstep

/-- Bounded-step reachability splits additively across step bounds. -/
theorem reachIn_add {V : Type*} {R : V → V → Prop} {a b : ℕ} {u v : V} :
    reachIn R (a + b) u v ↔ ∃ w, reachIn R a u w ∧ reachIn R b w v := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    refine ⟨fun ⟨z, hz, hzv⟩ => ?_, fun ⟨w, huw, z, hwz, hzv⟩ => ⟨z, ih.2 ⟨w, huw, hwz⟩, hzv⟩⟩
    obtain ⟨w, huw, hwz⟩ := ih.1 hz
    exact ⟨w, huw, z, hwz, hzv⟩

private theorem reflTransGen_mono_iff {α : Type*} {r₁ r₂ : α → α → Prop}
    (h : ∀ u v, r₁ u v ↔ r₂ u v) {u v : α} :
    Relation.ReflTransGen r₁ u v ↔ Relation.ReflTransGen r₂ u v :=
  ⟨Relation.ReflTransGen.mono (fun _ _ hh => (h _ _).1 hh) _ _,
   Relation.ReflTransGen.mono (fun _ _ hh => (h _ _).2 hh) _ _⟩

private theorem relatesInSteps_imp_reachIn {V : Type*} {R : V → V → Prop} {k : ℕ} {u v : V}
    (h : Relation.RelatesInSteps R u v k) : reachIn R k u v := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hstep ih => exact ⟨_, ih, Or.inr hstep⟩

/-- Every reflexive-transitive walk contains a simple (vertex-injective) finite path. -/
theorem exists_injective_reachIn_of_reflTransGen {V : Type*} {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ (M : ℕ) (fp : Fin (M + 1) → V), Function.Injective fp ∧
      fp 0 = u ∧ fp (Fin.last M) = v ∧
      (∀ q : Fin M, R (fp q.castSucc) (fp q.succ)) ∧ reachIn R M u v := by
  obtain ⟨n₀, hn₀⟩ := h.relatesInSteps
  obtain ⟨chain₀, hc₀, -⟩ := hn₀.exists_isChainFromTo
  obtain ⟨chain, hc, hnod⟩ := hc₀.exists_nodup
  obtain ⟨M, hlen⟩ : ∃ M, chain.length = M + 1 :=
    ⟨chain.length - 1, (Nat.sub_add_cancel hc.length_pos).symm⟩
  exact ⟨M, fun i => chain[i.val]'(by omega),
    (List.nodup_iff_injective_getElem.1 hnod).comp (Fin.cast_injective hlen.symm),
    hc.getElem_zero, by simpa [hlen] using hc.getElem_length_sub_one,
    fun q => hc.isChain.getElem q.val (by omega),
    relatesInSteps_imp_reachIn (hc.relatesInSteps hlen)⟩

/-- On `Fin m`, `m`-step reachability coincides with reflexive-transitive reachability. -/
@[scoped grind =]
theorem reachIn_fin_iff_reflTransGen {m : ℕ} {R : Fin m → Fin m → Prop} {u v : Fin m} :
    reachIn R m u v ↔ Relation.ReflTransGen R u v := by
  refine ⟨reachIn_imp_reflTransGen, fun h => ?_⟩
  obtain ⟨M, fp, hinj, -, -, -, hrm⟩ := exists_injective_reachIn_of_reflTransGen h
  have hcard := Fintype.card_le_of_injective fp hinj
  simp only [Fintype.card_fin] at hcard
  exact reachIn_mono (by omega) hrm

/-! ### Undirected and directed monotone switching networks -/

/-- A contact or rectifier edge in a monotone switching network on `size` vertices and `n`
Boolean inputs: `none` is an always-active rectifier, and `some i` queries input `x i = true`. -/
structure MonotoneSwitchingEdge (size n : ℕ) where
  /-- Source endpoint. -/
  src : Fin size
  /-- Destination endpoint. -/
  dst : Fin size
  /-- `none` for a constant `true` rectifier, `some i` for a positive contact on input `i`. -/
  label : Option (Fin n)
  deriving DecidableEq

/-- Whether `e` is switched on by input `x`. -/
@[expose] def MonotoneSwitchingEdge.active {size n : ℕ}
    (e : MonotoneSwitchingEdge size n) (x : BitString n) : Bool :=
  e.label.all (fun i => x i)

/-- Activation of a literal edge simplifies directly to `Option.all` on its label. -/
@[simp] theorem MonotoneSwitchingEdge.active_mk {size n : ℕ} (u v : Fin size) (l : Option (Fin n))
    (x : BitString n) :
    (MonotoneSwitchingEdge.mk u v l).active x = l.all (fun i => x i) := rfl

/-- Edge activation is monotone in the Boolean input vector. -/
theorem MonotoneSwitchingEdge.active_mono {size n : ℕ} (e : MonotoneSwitchingEdge size n)
    {x y : BitString n} (hxy : x ≤ y) : e.active x ≤ e.active y := by
  cases h : e.label with
  | none => simp [active, h]
  | some i => simpa [active, h] using hxy i

/-- Lifting an edge into the left or right component of a disjoint sum of vertices. -/
@[expose] def MonotoneSwitchingEdge.mapFin {s₁ s₂ n : ℕ} (f : Fin s₁ → Fin s₂)
    (e : MonotoneSwitchingEdge s₁ n) : MonotoneSwitchingEdge s₂ n :=
  ⟨f e.src, f e.dst, e.label⟩

/-- Relabeling endpoints with `mapFin` preserves edge activation. -/
@[simp] theorem MonotoneSwitchingEdge.active_mapFin {s₁ s₂ n : ℕ} (f : Fin s₁ → Fin s₂)
    (e : MonotoneSwitchingEdge s₁ n) (x : BitString n) :
    (e.mapFin f).active x = e.active x := rfl

/-- A monotone switching network over `n` Boolean variables, with `size` vertices
(`Fin size`), distinguished `start` and `target` vertices, and labeled contact/rectifier
`edges`. Its vertex count `size` matches the undirected multigraph vertex-count size measure of
[Potechin2017] (arXiv:0911.0664v7, Definition 1.3 and Definition 1.6, preprint pp. 39:3--39:4),
extended with always-active (`none`) rectifier edges. -/
structure MonotoneSwitchingNetwork (n : ℕ) where
  /-- Number of vertices `|V'|`. -/
  size : ℕ
  /-- Distinguished start vertex `s'`. -/
  start : Fin size
  /-- Distinguished target vertex `t'`. -/
  target : Fin size
  /-- Labeled edges (`none` = free rectifier, `some i` = positive contact `x i`). -/
  edges : List (MonotoneSwitchingEdge size n)

namespace MonotoneSwitchingNetwork

variable {n : ℕ}

/-- Undirected adjacency on `N` under input `x`. -/
@[expose] def undirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n)
    (u v : Fin N.size) : Prop :=
  ∃ e ∈ N.edges, ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)) ∧ e.active x = true

/-- Directed adjacency on `N` under input `x`. -/
@[expose] def dirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n)
    (u v : Fin N.size) : Prop :=
  ∃ e ∈ N.edges, e.src = u ∧ e.dst = v ∧ e.active x = true

instance (N : MonotoneSwitchingNetwork n) (x : BitString n) : DecidableRel (N.undirAdj x) :=
  fun _ _ => List.decidableBEx _ _

instance (N : MonotoneSwitchingNetwork n) (x : BitString n) : DecidableRel (N.dirAdj x) :=
  fun _ _ => List.decidableBEx _ _

/-- Undirected switching-network adjacency is symmetric. -/
theorem undirAdj_symm (N : MonotoneSwitchingNetwork n) (x : BitString n) {u v : Fin N.size}
    (h : N.undirAdj x u v) : N.undirAdj x v u :=
  let ⟨e, he, huv, ha⟩ := h
  ⟨e, he, huv.symm, ha⟩

/-- Directed adjacency implies undirected adjacency on the same network and input. -/
theorem dirAdj_imp_undirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n) {u v : Fin N.size}
    (h : N.dirAdj x u v) : N.undirAdj x u v :=
  let ⟨e, he, hs, hd, ha⟩ := h
  ⟨e, he, Or.inl ⟨hs, hd⟩, ha⟩

/-- Computable undirected evaluation: `true` iff `N.start` reaches `N.target` in `N.undirAdj x`. -/
@[expose] def evalUndir (N : MonotoneSwitchingNetwork n) (x : BitString n) : Bool :=
  decide (reachIn (N.undirAdj x) N.size N.start N.target)

/-- Computable directed evaluation: `true` iff `N.start` reaches `N.target` in `N.dirAdj x`. -/
@[expose] def evalDir (N : MonotoneSwitchingNetwork n) (x : BitString n) : Bool :=
  decide (reachIn (N.dirAdj x) N.size N.start N.target)

/-- `evalUndir` evaluates to `true` iff `N.target` is reachable from `N.start` in `N.undirAdj x`. -/
theorem evalUndir_eq_true (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.evalUndir x = true ↔ Relation.ReflTransGen (N.undirAdj x) N.start N.target := by
  rw [evalUndir, decide_eq_true_iff]
  grind

/-- `evalDir` evaluates to `true` iff `N.target` is reachable from `N.start` in `N.dirAdj x`. -/
theorem evalDir_eq_true (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.evalDir x = true ↔ Relation.ReflTransGen (N.dirAdj x) N.start N.target := by
  rw [evalDir, decide_eq_true_iff]
  grind

/-- Undirected switching-network evaluation is monotone in the Boolean input vector. -/
theorem monotone_evalUndir (N : MonotoneSwitchingNetwork n) : Monotone N.evalUndir := by
  intro x y hxy
  rw [Bool.le_iff_imp, evalUndir_eq_true, evalUndir_eq_true]
  exact Relation.ReflTransGen.mono (fun _ _ ⟨e, he, huv, ha⟩ =>
    ⟨e, he, huv, Bool.eq_true_of_true_le (ha ▸ e.active_mono hxy)⟩) _ _

/-- Directed switching-network evaluation is monotone in the Boolean input vector. -/
theorem monotone_evalDir (N : MonotoneSwitchingNetwork n) : Monotone N.evalDir := by
  intro x y hxy
  rw [Bool.le_iff_imp, evalDir_eq_true, evalDir_eq_true]
  exact Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hs, hd, ha⟩ =>
    ⟨e, he, hs, hd, Bool.eq_true_of_true_le (ha ▸ e.active_mono hxy)⟩) _ _

/-- `N` computes `f` as an undirected monotone switching network. -/
@[expose] def UndirComputes (N : MonotoneSwitchingNetwork n) (f : BooleanFunction n) : Prop :=
  ∀ x, N.evalUndir x = f x

/-- `N` computes `f` as a directed monotone switching network. -/
@[expose] def DirComputes (N : MonotoneSwitchingNetwork n) (f : BooleanFunction n) : Prop :=
  ∀ x, N.evalDir x = f x

/-- Doubling every edge in both directions turns an undirected network into an equivalent directed
network of the exact same vertex count `size`. -/
@[expose] def toDir (N : MonotoneSwitchingNetwork n) : MonotoneSwitchingNetwork n where
  size := N.size
  start := N.start
  target := N.target
  edges := N.edges.flatMap fun e => [e, ⟨e.dst, e.src, e.label⟩]

/-- Directed adjacency in `N.toDir` coincides with undirected adjacency in `N`. -/
theorem toDir_dirAdj_iff (N : MonotoneSwitchingNetwork n) (x : BitString n) (u v : Fin N.size) :
    N.toDir.dirAdj x u v ↔ N.undirAdj x u v := by
  dsimp only [dirAdj, undirAdj, toDir]
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, ⟨e₀, he₀, rfl | rfl⟩, rfl, rfl, ha⟩
    · exact ⟨e, he₀, Or.inl ⟨rfl, rfl⟩, ha⟩
    · exact ⟨e₀, he₀, Or.inr ⟨rfl, rfl⟩, ha⟩
  · rintro ⟨e₀, he₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩
    · exact ⟨e₀, ⟨e₀, he₀, Or.inl rfl⟩, rfl, rfl, ha⟩
    · exact ⟨⟨e₀.dst, e₀.src, e₀.label⟩, ⟨e₀, he₀, Or.inr rfl⟩, rfl, rfl, ha⟩

/-- Directed evaluation of `N.toDir` equals undirected evaluation of `N`. -/
@[simp] theorem evalDir_toDir (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.toDir.evalDir x = N.evalUndir x := by
  rw [Bool.eq_iff_iff, evalDir_eq_true, evalUndir_eq_true]
  exact reflTransGen_mono_iff (toDir_dirAdj_iff N x)

/-- Two-vertex constant switching network (`true` = free rectifier edge, `false` = no edges). -/
@[expose] def const (n : ℕ) (b : Bool) : MonotoneSwitchingNetwork n where
  size := 2
  start := 0
  target := 1
  edges := if b then [⟨0, 1, none⟩] else []

/-- The constant network `const n b` has vertex count `2`. -/
@[simp] theorem size_const (n : ℕ) (b : Bool) : (const n b).size = 2 := rfl

/-- Undirected evaluation of the constant network `const n b` returns `b`. -/
@[simp] theorem evalUndir_const (n : ℕ) (b : Bool) (x : BitString n) :
    (const n b).evalUndir x = b := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true]
  cases b with
  | false =>
    refine ⟨fun h => ?_, Bool.noConfusion⟩
    rcases h.cases_head with h01 | ⟨_, ⟨_, he, _⟩, _⟩
    · exact absurd h01 (by simp [const])
    · exact absurd he List.not_mem_nil
  | true =>
    exact ⟨fun _ => rfl, fun _ => Relation.ReflTransGen.single
      ⟨⟨(const n true).start, (const n true).target, none⟩, List.Mem.head _,
        Or.inl ⟨rfl, rfl⟩, rfl⟩⟩

end MonotoneSwitchingNetwork

@[local simp]
private theorem evalDir_const {n : ℕ} (b : Bool) (x : BitString n) :
    (MonotoneSwitchingNetwork.const n b).evalDir x = b := by
  rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true]
  cases b with
  | false =>
    refine ⟨fun h => ?_, Bool.noConfusion⟩
    have hfalse := (MonotoneSwitchingNetwork.evalUndir_eq_true (.const n false) x).2
      (Relation.ReflTransGen.mono (fun _ _ => MonotoneSwitchingNetwork.dirAdj_imp_undirAdj _ x)
        _ _ h)
    simp at hfalse
  | true =>
    exact ⟨fun _ => rfl, fun _ => Relation.ReflTransGen.single
      ⟨⟨(MonotoneSwitchingNetwork.const n true).start,
        (MonotoneSwitchingNetwork.const n true).target, none⟩, List.Mem.head _, rfl, rfl, rfl⟩⟩

/-! ### Non-uniform monotone switching-network classes `mL` and `mNL` -/

/-- **Non-uniform `mL` (`mSL`)**: languages over `Bool` decided at each input length `n` by
undirected monotone switching networks of polynomially bounded vertex count. -/
@[expose] def MonotoneL : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ N : MonotoneSwitchingNetwork n, N.UndirComputes (L.slice n) ∧ N.size ≤ s n}

/-- **Non-uniform `mNL`**: languages over `Bool` decided at each input length `n` by directed
monotone switching networks of polynomially bounded vertex count. -/
@[expose] def MonotoneNL : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ N : MonotoneSwitchingNetwork n, N.DirComputes (L.slice n) ∧ N.size ≤ s n}

/-- Every `MonotoneL` language lies in `MonotoneNL` (`mL ⊆ mNL`). -/
theorem MonotoneL_subset_MonotoneNL : MonotoneL ⊆ MonotoneNL := by
  rintro L ⟨s, hs, hN⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨N, hNc, hNs⟩ := hN n
  exact ⟨N.toDir, fun x => (N.evalDir_toDir x).trans (hNc x), hNs⟩

/-! ### Directed `s-t` connectivity and its `O(n)` directed switching network -/

/-- Directed adjacency encoded by an `n × n` adjacency-matrix bitstring `x : BitString (n * n)`. -/
@[expose] def dirAdj {n : ℕ} (x : BitString (n * n)) (u v : Fin n) : Prop :=
  x (finProdFinEquiv (u, v)) = true

/-- Directed `s-t` connectivity on `n` vertices (`0` to `n - 1`) over `n × n` adjacency-matrix
inputs (`false` when `n = 0`). -/
@[expose] def dirStConnectivity (n : ℕ) : BooleanFunction (n * n) :=
  fun x => if hn : 0 < n then
    letI : DecidableRel (dirAdj x) :=
      fun u v => inferInstanceAs (Decidable (x (finProdFinEquiv (u, v)) = true))
    decide (reachIn (dirAdj x) n ⟨0, hn⟩ ⟨n - 1, by omega⟩)
  else false

/-- `dirStConnectivity n x = true` iff vertex `0` reaches vertex `n - 1` in `dirAdj x`. -/
theorem dirStConnectivity_eq_true {n : ℕ} (hn : 0 < n) (x : BitString (n * n)) :
    dirStConnectivity n x = true ↔
      Relation.ReflTransGen (dirAdj x) ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
  simp only [dirStConnectivity, hn, ↓reduceDIte, decide_eq_true_eq]
  grind

@[local simp]
private theorem dirStConnectivity_zero (x : BitString (0 * 0)) :
    dirStConnectivity 0 x = false := rfl

/-- **`k`-step directed `s-t` connectivity**: `true` iff vertex `0` reaches vertex `n - 1` along
`dirAdj x` in at most `k` steps (`false` when `n = 0`). -/
@[expose] def dirDistStConnectivity (n k : ℕ) : BooleanFunction (n * n) :=
  fun x => if hn : 0 < n then
    letI : DecidableRel (dirAdj x) :=
      fun u v => inferInstanceAs (Decidable (x (finProdFinEquiv (u, v)) = true))
    decide (reachIn (dirAdj x) k ⟨0, hn⟩ ⟨n - 1, by omega⟩)
  else false

/-- For `0 < n`, `dirDistStConnectivity n k x = true` iff vertex `0` reaches `n - 1` in at most `k`
directed steps. -/
theorem dirDistStConnectivity_eq_true {n k : ℕ} (hn : 0 < n) (x : BitString (n * n)) :
    dirDistStConnectivity n k x = true ↔ reachIn (dirAdj x) k ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
  simp [dirDistStConnectivity, hn]

/-- Bounded-distance directed `s-t` connectivity is monotone in the adjacency-matrix bits. -/
theorem monotone_dirDistStConnectivity (n k : ℕ) : Monotone (dirDistStConnectivity n k) := by
  intro x y hxy
  by_cases hn : 0 < n
  · rw [Bool.le_iff_imp, dirDistStConnectivity_eq_true hn, dirDistStConnectivity_eq_true hn]
    exact reachIn_monotone_rel fun u v huv =>
      Bool.eq_true_of_true_le (huv ▸ hxy (finProdFinEquiv (u, v)))
  · simp [dirDistStConnectivity, hn]

/-- `k`-step directed `s-t` connectivity implies unrestricted directed `s-t` connectivity. -/
theorem dirDistStConnectivity_imp_dirStConnectivity {n k : ℕ} {x : BitString (n * n)}
    (h : dirDistStConnectivity n k x = true) : dirStConnectivity n x = true := by
  by_cases hn : 0 < n
  · exact (dirStConnectivity_eq_true hn x).2
      (reachIn_imp_reflTransGen ((dirDistStConnectivity_eq_true hn x).1 h))
  · simp [dirDistStConnectivity, hn] at h

/-- On `N` vertices, `N`-step directed `s-t` connectivity coincides with unrestricted directed `s-t`
connectivity. -/
theorem dirDistStConnectivity_self (N : ℕ) :
    dirDistStConnectivity N N = dirStConnectivity N := by
  funext x
  rw [Bool.eq_iff_iff]
  by_cases hn : 0 < N
  · rw [dirDistStConnectivity_eq_true hn, dirStConnectivity_eq_true hn]
    grind
  · obtain rfl : N = 0 := by omega
    simp [dirDistStConnectivity]

/-- **Explicit `O(n)`-vertex directed monotone switching network for `dirStConnectivity n`**:
the complete `n`-vertex directed graph with contact `(u, v)` on each arc `(u, v)`. -/
@[expose] def dirStConnSwitchingNetwork (n : ℕ) : MonotoneSwitchingNetwork (n * n) :=
  if hn : 0 < n then
    { size := n
      start := ⟨0, hn⟩
      target := ⟨n - 1, by omega⟩
      edges := (List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v => ⟨u, v, some (finProdFinEquiv (u, v))⟩ }
  else
    MonotoneSwitchingNetwork.const (n * n) false

/-- `dirStConnSwitchingNetwork n` has at most `n + 2` vertices. -/
theorem size_dirStConnSwitchingNetwork_le (n : ℕ) :
    (dirStConnSwitchingNetwork n).size ≤ n + 2 := by
  unfold dirStConnSwitchingNetwork
  split_ifs
  · dsimp only
    omega
  · simp

/-- `dirStConnSwitchingNetwork n` computes `dirStConnectivity n` as a directed switching network. -/
theorem computes_dirStConnSwitchingNetwork (n : ℕ) :
    (dirStConnSwitchingNetwork n).DirComputes (dirStConnectivity n) := by
  intro x
  by_cases hn : 0 < n
  · simp only [dirStConnSwitchingNetwork, hn, ↓reduceDIte]
    rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true, dirStConnectivity_eq_true hn]
    refine reflTransGen_mono_iff fun u v => ?_
    simp only [MonotoneSwitchingNetwork.dirAdj, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and]
    exact ⟨fun ⟨_, ⟨_, _, rfl⟩, rfl, rfl, ha⟩ => by simpa [dirAdj] using ha,
      fun h => ⟨⟨u, v, some (finProdFinEquiv (u, v))⟩, ⟨u, v, rfl⟩, rfl, rfl,
        by simpa [dirAdj] using h⟩⟩
  · obtain rfl : n = 0 := by omega
    simp [dirStConnSwitchingNetwork]

private theorem dirStConnectivity_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : BitString (m₁ * m₁)) :
    dirStConnectivity m₂ (x ∘ Fin.cast (congrArg (fun k => k * k) h.symm)) =
      dirStConnectivity m₁ x := by
  subst h
  rfl

/-- Bit-level directed `s-t` connectivity language: on square input lengths `len = m * m` (`m > 0`),
decides `dirStConnectivity m`; returns `false` on all other input lengths. -/
@[expose] noncomputable def dirStConnBitsLang : Language Bool :=
  Language.ofSlices fun len =>
    if h : 0 < Nat.sqrt len ∧ Nat.sqrt len * Nat.sqrt len = len then
      fun x => dirStConnectivity (Nat.sqrt len) (x ∘ Fin.cast h.2)
    else
      fun _ => false

/-- On every square input length `m * m`, including zero, the slice is `dirStConnectivity m`. -/
theorem slice_dirStConnBitsLang_sq {m : ℕ} :
    dirStConnBitsLang.slice (m * m) = dirStConnectivity m := by
  rw [dirStConnBitsLang, Language.slice_ofSlices]
  by_cases hm : 0 < m
  · have hs : Nat.sqrt (m * m) = m := Nat.sqrt_eq m
    have hcond : 0 < Nat.sqrt (m * m) ∧ Nat.sqrt (m * m) * Nat.sqrt (m * m) = m * m := by
      simp [hs, hm]
    simp only [hcond]
    funext x
    exact dirStConnectivity_congr hs.symm x
  · obtain rfl : m = 0 := by omega
    funext x
    simp

private def relabelInputs {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂)
    (N : MonotoneSwitchingNetwork n₁) : MonotoneSwitchingNetwork n₂ where
  size := N.size
  start := N.start
  target := N.target
  edges := N.edges.map fun e => ⟨e.src, e.dst, e.label.map f⟩

private theorem evalDir_relabelInputs {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂)
    (N : MonotoneSwitchingNetwork n₁) (x : BitString n₂) :
    (relabelInputs f N).evalDir x = N.evalDir (x ∘ f) := by
  have hact (e₀ : MonotoneSwitchingEdge N.size n₁) :
      (⟨e₀.src, e₀.dst, e₀.label.map f⟩ : MonotoneSwitchingEdge N.size n₂).active x =
        e₀.active (x ∘ f) := by
    cases hlab : e₀.label <;> simp [MonotoneSwitchingEdge.active, hlab]
  rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true,
    MonotoneSwitchingNetwork.evalDir_eq_true]
  refine reflTransGen_mono_iff fun u v => ?_
  dsimp only [MonotoneSwitchingNetwork.dirAdj, relabelInputs]
  simp only [List.mem_map]
  exact ⟨fun ⟨_, ⟨e₀, he₀, rfl⟩, hs, hd, ha⟩ =>
      ⟨e₀, he₀, hs, hd, by simpa only [hact] using ha⟩,
    fun ⟨e₀, he₀, hs, hd, ha⟩ =>
      ⟨⟨e₀.src, e₀.dst, e₀.label.map f⟩, ⟨e₀, he₀, rfl⟩, hs, hd, by simpa only [hact] using ha⟩⟩

/-- **`dirStConnBitsLang ∈ MonotoneNL`**: directed `s-t` connectivity has polynomial-size (`O(n)`)
directed monotone switching networks. -/
theorem dirStConnBitsLang_mem_MonotoneNL : dirStConnBitsLang ∈ MonotoneNL := by
  refine ⟨fun len => len + 2, by fun_prop, fun len => ?_⟩
  by_cases h : 0 < Nat.sqrt len ∧ Nat.sqrt len * Nat.sqrt len = len
  · refine ⟨relabelInputs (Fin.cast h.2) (dirStConnSwitchingNetwork (Nat.sqrt len)),
      fun x => ?_, ?_⟩
    · rw [evalDir_relabelInputs, computes_dirStConnSwitchingNetwork]
      simp [dirStConnBitsLang, Language.slice_ofSlices, h]
    · have := size_dirStConnSwitchingNetwork_le (Nat.sqrt len)
      have := Nat.sqrt_le_self len
      change (dirStConnSwitchingNetwork (Nat.sqrt len)).size ≤ len + 2
      omega
  · refine ⟨MonotoneSwitchingNetwork.const len false, fun x => ?_, by simp⟩
    simp [dirStConnBitsLang, Language.slice_ofSlices, h]

end Cslib.Circuits.Monotone
