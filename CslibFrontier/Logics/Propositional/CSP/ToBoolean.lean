/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Logics.Propositional.CSP
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Finite-domain constraint satisfaction problems and Boolean reduction

This module formalizes the canonical reduction from finite-domain constraint satisfaction
problems (CSPs) over domain size `q` to Boolean CSPs. The finite-domain encoding is a standard
extension (ruling out non-domain bit patterns with validity constraints) that builds on the
Boolean subexponential counting framework of [OpenAI2026ETH], Corollary C.2 / Theorem 1.1.

Each domain variable in a domain of size `q` is encoded by `b = max 1 (Nat.clog 2 q)` Boolean
variables. Unused bit patterns in `[q, 2^b)` are ruled out by domain-validity constraints of
scope length `b` for each declared variable `v < N`. Original constraints of arity `r` are
translated to Boolean constraints of scope length `r * b`. When every constraint has arity at
most `k`, the compiled Boolean CSP has constraint scope lengths bounded by `max 1 k * b`, and
the number of satisfying assignments on declared variables is exactly preserved.

## Main definitions

* `Cslib.Logic.PL.CSP.bitWidth`: the number of bits `b = max 1 (Nat.clog 2 q)` for domain `q`.
* `Cslib.Logic.PL.CSP.bitScope`: the list of `b` Boolean variables representing domain variable `v`.
* `Cslib.Logic.PL.CSP.decodeChunks`: extract decoded natural numbers from chunked bit lists.
* `Cslib.Logic.PL.CSP.toFin`: clamped conversion of natural numbers into `Fin q`.
* `Cslib.Logic.PL.CSP.semBoolean`: the Boolean semantics evaluating domain-validity (`none`)
  and original relation (`some R`) constraints.
* `Cslib.Logic.PL.CSP.toBoolean`: compilation of a finite-domain CSP on declared
  variables `0, …, N - 1` into an equivalent Boolean CSP.

## Main results

* `Cslib.Logic.PL.CSP.all_length_le_toBoolean`: constraint scope length bound
  `max 1 k * bitWidth q`.
* `Cslib.Logic.PL.CSP.vars_toBoolean_subset`, `Cslib.Logic.PL.CSP.numVars_toBoolean_le`: all
  variables bounded by `N * bitWidth q`.
* `Cslib.Logic.PL.CSP.validDeclaredCSP_toBoolean`: validity of compiled Boolean CSP on declared
  variables.
* `Cslib.Logic.PL.CSP.modelCountOn_toBoolean`, `Cslib.Logic.PL.CSP.satisfiable_toBoolean`: exact
  equality of declared-variable model counts and satisfiability equivalence between the
  finite-domain CSP and its Boolean compilation.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix C.2, Corollary C.2.
-/

@[expose] public section

namespace Cslib.Logic.PL

open Cslib.BitString

variable {Rel : Type*}

/-! ### Binary encoding and conversions -/

/-- The number of bits needed to encode a domain of size `q`. Always at least 1. -/
def CSP.bitWidth (q : ℕ) : ℕ := max 1 (Nat.clog 2 q)

/-- `bitWidth q` is always at least 1. -/
theorem CSP.one_le_bitWidth (q : ℕ) : 1 ≤ CSP.bitWidth q :=
  le_max_left 1 (Nat.clog 2 q)

/-- `q` is at most `2 ^ bitWidth q`. -/
theorem CSP.le_two_pow_bitWidth (q : ℕ) : q ≤ 2 ^ CSP.bitWidth q :=
  (Nat.le_pow_clog one_lt_two q).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))

/-- The `b` Boolean variables representing domain variable `v`. -/
def CSP.bitScope (b : ℕ) (v : ℕ) : List ℕ :=
  (List.range b).map (fun j => v * b + j)

@[simp]
theorem CSP.bitScope_length (b v : ℕ) : (CSP.bitScope b v).length = b := by
  simp [CSP.bitScope]

theorem CSP.mem_bitScope_iff (b v x : ℕ) :
    x ∈ CSP.bitScope b v ↔ ∃ j < b, x = v * b + j := by
  simp only [CSP.bitScope, List.mem_map, List.mem_range, eq_comm]

theorem CSP.bitScope_subset_range {b v N : ℕ} (hv : v < N) :
    ∀ x ∈ CSP.bitScope b v, x < N * b := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (CSP.mem_bitScope_iff b v x).mp hx
  exact (Nat.add_lt_add_left hj _).trans_le (Nat.succ_mul v b ▸ Nat.mul_le_mul_right b hv)

/-- Decode a list of bits into `r` natural numbers by taking successive chunks of width `b`. -/
def CSP.decodeChunks (b : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | r + 1, bs => lsbValue (bs.take b) :: CSP.decodeChunks b r (bs.drop b)

@[simp]
theorem CSP.decodeChunks_zero (b : ℕ) (bs : List Bool) : CSP.decodeChunks b 0 bs = [] := rfl

@[simp]
theorem CSP.decodeChunks_length (b : ℕ) (r : ℕ) (bs : List Bool) :
    (CSP.decodeChunks b r bs).length = r := by
  induction r generalizing bs with
  | zero => rfl
  | succ r ih => simp [CSP.decodeChunks, ih]

theorem CSP.decodeChunks_flatMap (b : ℕ) {α : Type*} (vs : List α) (f : α → List Bool)
    (hf : ∀ v ∈ vs, (f v).length = b) :
    CSP.decodeChunks b vs.length (vs.flatMap f) = vs.map (lsbValue ∘ f) := by
  match vs with
  | [] => rfl
  | v :: vs =>
    have hfv : (f v).length = b := hf v List.mem_cons_self
    simp [CSP.decodeChunks, List.take_left' hfv, List.drop_left' hfv,
      decodeChunks_flatMap b vs f fun w hw => hf w (List.mem_cons_of_mem _ hw)]

/-- Clamped conversion from natural numbers into `Fin q`. -/
def CSP.toFin (q : ℕ) (hq : 0 < q) (x : ℕ) : Fin q :=
  if h : x < q then ⟨x, h⟩ else ⟨0, hq⟩

@[simp]
theorem CSP.toFin_val_of_lt {q : ℕ} (hq : 0 < q) {x : ℕ} (h : x < q) :
    (CSP.toFin q hq x).val = x := by
  simp [CSP.toFin, h]

@[simp]
theorem CSP.toFin_of_val {q : ℕ} (hq : 0 < q) (x : Fin q) :
    CSP.toFin q hq x.val = x := by
  simp [CSP.toFin, x.is_lt]

/-! ### Boolean reduction for finite-domain CSP -/

/-- Boolean semantics for compiled finite-domain constraints:
* `none`: domain-validity constraint asserting length `b` and `lsbValue bs < q`.
* `some R`: relation constraint decoding `bs` into $r$ chunks of length `b` and evaluating `sem R`.
-/
def CSP.semBoolean (q : ℕ) (sem : Rel → List (Fin q) → Bool) :
    Option Rel → List Bool → Bool
  | none, bs => decide (bs.length = CSP.bitWidth q ∧ lsbValue bs < q)
  | some R, bs =>
    let b := CSP.bitWidth q
    if hq : 0 < q then
      let r := bs.length / b
      let vals := CSP.decodeChunks b r bs
      (bs.length % b == 0) && vals.all (decide <| · < q) && sem R (vals.map (CSP.toFin q hq))
    else false

/-- Compile a finite-domain CSP on declared variables `0, …, N - 1` into an equivalent Boolean CSP.
Emits a domain-validity constraint `⟨none, bitScope b v⟩` for every `v < N`, and translates each
constraint `⟨R, vs⟩` to `⟨some R, vs.flatMap (bitScope b)⟩`. -/
def CSP.toBoolean (q : ℕ) (N : ℕ) (F : CSP Rel ℕ) : CSP (Option Rel) ℕ :=
  let b := CSP.bitWidth q
  (List.range N).map (fun v => ⟨none, CSP.bitScope b v⟩) ++
  F.map (fun c => ⟨some c.rel, c.scope.flatMap (CSP.bitScope b)⟩)

/-- The constraint scope length of every clause in the compiled Boolean CSP is bounded by
`max 1 k * bitWidth q`. -/
theorem CSP.all_length_le_toBoolean {k q N : ℕ} {F : CSP Rel ℕ}
    (hF : ∀ c ∈ F, c.scope.length ≤ k) :
    ∀ c ∈ F.toBoolean q N, c.scope.length ≤ max 1 k * CSP.bitWidth q := by
  intro c hc
  simp only [CSP.toBoolean, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, _, rfl⟩ | ⟨c₀, hc₀, rfl⟩
  · simpa using Nat.mul_le_mul_right (CSP.bitWidth q) (le_max_left 1 k)
  · rw [List.length_flatMap_of_forall_length_eq fun v _ => CSP.bitScope_length _ v]
    exact Nat.mul_le_mul_right _ ((hF c₀ hc₀).trans (le_max_right 1 k))

/-- All variables in the compiled Boolean CSP are strictly bounded by `N * bitWidth q`. -/
theorem CSP.vars_toBoolean_subset {q N : ℕ} {F : CSP Rel ℕ}
    (hvars : ∀ v ∈ F.vars, v < N) :
    ∀ x ∈ (F.toBoolean q N).vars, x < N * CSP.bitWidth q := by
  intro x hx
  simp only [CSP.vars, CSP.toBoolean, List.flatMap_append, List.mem_append,
    List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, ⟨v, hv, rfl⟩, hxc⟩ | ⟨_, ⟨c₀, hc₀, rfl⟩, hxc⟩
  · exact CSP.bitScope_subset_range (List.mem_range.mp hv) x hxc
  · obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hxc
    exact CSP.bitScope_subset_range (hvars v (List.mem_flatMap.mpr ⟨c₀, hc₀, hv⟩)) x hxv

/-- The compiled Boolean CSP satisfies `validDeclaredCSP` with width `max 1 k * bitWidth q`
and variable bound `N * bitWidth q`. -/
theorem CSP.validDeclaredCSP_toBoolean {k q N : ℕ} {F : CSP Rel ℕ}
    (hw : ∀ c ∈ F, c.scope.length ≤ k) (hvars : ∀ v ∈ F.vars, v < N) :
    CSP.validDeclaredCSP (max 1 k * CSP.bitWidth q) (N * CSP.bitWidth q)
      (F.toBoolean q N) = true :=
  CSP.validDeclaredCSP_eq_true_iff.mpr ⟨CSP.all_length_le_toBoolean hw, fun v hv =>
    Finset.mem_range.mpr (CSP.vars_toBoolean_subset hvars v (List.mem_toFinset.mp hv))⟩

/-! ### Model count equivalence -/

/-- Encode an assignment `τ : Finset.range N → Fin q` into a Boolean assignment on
`Finset.range (N * bitWidth q)`. -/
private def encodeAssign (q N : ℕ) (τ : Finset.range N → Fin q) :
    Finset.range (N * CSP.bitWidth q) → Bool := fun ⟨x, hx⟩ =>
  let b := CSP.bitWidth q
  have hv : x / b < N :=
    (Nat.div_lt_iff_lt_mul (CSP.one_le_bitWidth q)).mpr (Finset.mem_range.mp hx)
  (τ ⟨x / b, Finset.mem_range.mpr hv⟩).val.testBit (x % b)

/-- Decode a Boolean assignment on `Finset.range (N * bitWidth q)` into an assignment
`Finset.range N → Fin q`. -/
private def decodeAssign (q N : ℕ) (hq : 0 < q) (σ : Finset.range (N * CSP.bitWidth q) → Bool) :
    Finset.range N → Fin q := fun ⟨v, _⟩ =>
  let b := CSP.bitWidth q
  CSP.toFin q hq (lsbValue ((CSP.bitScope b v).map fun x =>
    if h : x ∈ Finset.range (N * b) then σ ⟨x, h⟩ else false))

private theorem map_extend_encodeAssign_bitScope (q N : ℕ) (τ : Finset.range N → Fin q)
    {v : ℕ} (hv : v < N) :
    (CSP.bitScope (CSP.bitWidth q) v).map (fun x =>
      if h : x ∈ Finset.range (N * CSP.bitWidth q) then encodeAssign q N τ ⟨x, h⟩ else false) =
    lowBits (CSP.bitWidth q) (τ ⟨v, Finset.mem_range.mpr hv⟩).val := by
  simp only [CSP.bitScope, lowBits, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have hlt : v * CSP.bitWidth q + j < N * CSP.bitWidth q :=
    CSP.bitScope_subset_range hv _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  simp only [Function.comp_apply, Finset.mem_range.mpr hlt, ↓reduceDIte, encodeAssign,
    Nat.mul_add_div_of_lt v hj', Nat.mul_add_mod_of_lt hj']

private theorem decodeAssign_encodeAssign (q N : ℕ) (hq : 0 < q)
    (τ : Finset.range N → Fin q) :
    decodeAssign q N hq (encodeAssign q N τ) = τ := by
  funext ⟨v, hv⟩
  simp only [decodeAssign, map_extend_encodeAssign_bitScope q N τ (Finset.mem_range.mp hv),
    lsbValue_lowBits ((τ ⟨v, hv⟩).is_lt.trans_le (CSP.le_two_pow_bitWidth q)), CSP.toFin_of_val]

private theorem eval_some_constraint_encodeAssign (q N : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (τ : Finset.range N → Fin q)
    (c : Constraint Rel ℕ) (hscope : ∀ v ∈ c.scope, v < N) :
    Constraint.eval (CSP.semBoolean q sem)
      (fun x => if h : x ∈ Finset.range (N * CSP.bitWidth q) then
        encodeAssign q N τ ⟨x, h⟩ else false)
      ⟨some c.rel, c.scope.flatMap (CSP.bitScope (CSP.bitWidth q))⟩ =
    Constraint.eval sem
      (fun v => if h : v ∈ Finset.range N then τ ⟨v, h⟩ else ⟨0, hq⟩) c := by
  let b := CSP.bitWidth q
  let σ_ext x := if h : x ∈ Finset.range (N * b) then encodeAssign q N τ ⟨x, h⟩ else false
  let τ_ext v := if h : v ∈ Finset.range N then τ ⟨v, h⟩ else ⟨0, hq⟩
  have hbs_len : ((c.scope.flatMap (CSP.bitScope b)).map σ_ext).length = c.scope.length * b := by
    rw [List.length_map, List.length_flatMap_of_forall_length_eq fun v _ => CSP.bitScope_length b v]
  have hdec : CSP.decodeChunks b (((c.scope.flatMap (CSP.bitScope b)).map σ_ext).length / b)
      ((c.scope.flatMap (CSP.bitScope b)).map σ_ext) = (c.scope.map τ_ext).map Fin.val := by
    rw [hbs_len, Nat.mul_div_cancel _ (CSP.one_le_bitWidth q), List.map_flatMap,
      CSP.decodeChunks_flatMap b c.scope _ (fun v _ => by simp), List.map_map]
    refine List.map_congr_left fun v hv => ?_
    dsimp only [Function.comp_apply, σ_ext, τ_ext]
    rw [map_extend_encodeAssign_bitScope q N τ (hscope v hv)]
    simp [Finset.mem_range.mpr (hscope v hv),
      lsbValue_lowBits ((τ _).is_lt.trans_le (CSP.le_two_pow_bitWidth q))]
  simp only [Constraint.eval, CSP.semBoolean, hq, ↓reduceDIte]
  rw [show (c.scope.flatMap (CSP.bitScope b)).map σ_ext =
    (c.scope.flatMap (CSP.bitScope b)).map σ_ext from rfl, hdec, hbs_len]
  simp [b, τ_ext, List.map_map, Function.comp_def]

private theorem eval_toBoolean_encodeAssign (q N : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel ℕ) (hvars : ∀ v ∈ F.vars, v < N)
    (τ : Finset.range N → Fin q) :
    (F.toBoolean q N).eval (CSP.semBoolean q sem)
      (fun x => if h : x ∈ Finset.range (N * CSP.bitWidth q) then
        encodeAssign q N τ ⟨x, h⟩ else false) =
    F.eval sem (fun v => if h : v ∈ Finset.range N then τ ⟨v, h⟩ else ⟨0, hq⟩) := by
  rw [Bool.eq_iff_iff]
  simp only [CSP.toBoolean, CSP.eval, List.all_append, Bool.and_eq_true, List.all_map,
    List.all_eq_true, List.mem_range, Function.comp_def]
  refine (and_iff_right_of_imp fun _ v hv => ?_).trans (forall₂_congr fun c hc => by
    rw [eval_some_constraint_encodeAssign q N hq sem τ c
      fun v hv => hvars v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)])
  dsimp only [Constraint.eval, CSP.semBoolean]
  rw [map_extend_encodeAssign_bitScope q N τ hv]
  simp [lsbValue_lowBits ((τ ⟨v, Finset.mem_range.mpr hv⟩).is_lt.trans_le
    (CSP.le_two_pow_bitWidth q))]

private theorem encodeAssign_decodeAssign_of_eval (q N : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel ℕ)
    (σ : Finset.range (N * CSP.bitWidth q) → Bool)
    (h_eval : (F.toBoolean q N).eval (CSP.semBoolean q sem)
      (fun x => if h : x ∈ Finset.range (N * CSP.bitWidth q) then σ ⟨x, h⟩ else false) = true) :
    encodeAssign q N (decodeAssign q N hq σ) = σ := by
  funext ⟨x, hx⟩
  have hb := CSP.one_le_bitWidth q
  have hv : x / CSP.bitWidth q < N := (Nat.div_lt_iff_lt_mul hb).mpr (Finset.mem_range.mp hx)
  have hc := List.all_eq_true.mp h_eval ⟨none, CSP.bitScope (CSP.bitWidth q) (x / CSP.bitWidth q)⟩
    (List.mem_append_left _ (List.mem_map.mpr ⟨x / CSP.bitWidth q, List.mem_range.mpr hv, rfl⟩))
  simp only [Constraint.eval, CSP.semBoolean, decide_eq_true_eq] at hc
  dsimp only [encodeAssign, decodeAssign]
  rw [CSP.toFin_val_of_lt hq hc.2, testBit_lsbValue]
  simp [CSP.bitScope, List.getElem?_range (Nat.mod_lt x hb), Nat.div_add_mod' x,
    Finset.mem_range.mp hx]

/-- **Count-preserving bijection for finite-domain CSP to Boolean CSP.**
The declared-variable model count of a finite-domain CSP on `0, …, N - 1` equals the
declared-variable model count of its compiled Boolean CSP on `0, …, N * bitWidth q - 1`. -/
theorem CSP.modelCountOn_toBoolean (q : ℕ) [Inhabited (Fin q)] (N : ℕ)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel ℕ) (hvars : ∀ v ∈ F.vars, v < N) :
    (F.toBoolean q N).modelCountOn (CSP.semBoolean q sem)
      (Finset.range (N * CSP.bitWidth q)) =
    F.modelCountOn sem (Finset.range N) := by
  have hq : 0 < q := (default : Fin q).pos
  rw [CSP.modelCountOn_eq_of_coverage sem F
    (fun _ hv => Finset.mem_range.mpr (hvars _ (List.mem_toFinset.mp hv))) _ (fun _ => ⟨0, hq⟩)]
  refine (Finset.card_bij (fun τ _ => encodeAssign q N τ) (fun τ hτ => ?_)
    (fun _ _ _ _ h => by
      simpa only [decodeAssign_encodeAssign] using congrArg (decodeAssign q N hq) h)
    (fun σ hσ => ?_)).symm
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      show (default : Bool) = false from rfl,
      eval_toBoolean_encodeAssign q N hq sem F hvars] using hτ
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hinv := encodeAssign_decodeAssign_of_eval q N hq sem F σ hσ
    exact ⟨decodeAssign q N hq σ, by
      rwa [← eval_toBoolean_encodeAssign q N hq sem F hvars, hinv], hinv⟩

/-- The number of distinct occurring variables in `F.toBoolean q N` is at most
`N * CSP.bitWidth q`. -/
theorem CSP.numVars_toBoolean_le {q N : ℕ} {F : CSP Rel ℕ}
    (hvars : ∀ v ∈ F.vars, v < N) :
    (F.toBoolean q N).numVars ≤ N * CSP.bitWidth q := by
  simpa only [CSP.numVars, Finset.card_range] using Finset.card_le_card fun x hx =>
    Finset.mem_range.mpr (CSP.vars_toBoolean_subset hvars x (List.mem_toFinset.mp hx))

private theorem modelCountOn_range_pos_iff {D Rel' : Type*} [Fintype D] [Inhabited D]
    {sem' : Rel' → List D → Bool} {G : CSP Rel' ℕ} {M : ℕ}
    (hG : ∀ v ∈ G.vars, v < M) :
    0 < G.modelCountOn sem' (Finset.range M) ↔ G.Satisfiable sem' := by
  rw [CSP.modelCountOn, Finset.card_pos, Finset.filter_nonempty_iff]
  exact ⟨fun ⟨_, _, hσ⟩ => ⟨_, hσ⟩, fun ⟨σ, hσ⟩ => ⟨fun v => σ v.val, Finset.mem_univ _,
    (CSP.eval_congr fun v hv => by simp [Finset.mem_range.mpr (hG v hv)]).trans hσ⟩⟩

/-- `F.toBoolean q N` is satisfiable under `CSP.semBoolean q sem` if and only if `F` is
satisfiable under `sem`, whenever all occurring variables of `F` are `< N`. -/
@[simp]
theorem CSP.satisfiable_toBoolean (q : ℕ) [Inhabited (Fin q)] (N : ℕ)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel ℕ) (hvars : ∀ v ∈ F.vars, v < N) :
    (F.toBoolean q N).Satisfiable (CSP.semBoolean q sem) ↔ F.Satisfiable sem := by
  rw [← modelCountOn_range_pos_iff (CSP.vars_toBoolean_subset hvars),
    CSP.modelCountOn_toBoolean q N sem F hvars,
    modelCountOn_range_pos_iff hvars]

end Cslib.Logic.PL
