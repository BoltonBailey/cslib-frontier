/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Core
public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Restriction
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.Ring

/-!
# The switching lemma for generalized DNFs over `𝔽_p`

This module proves Håstad's switching lemma over the alphabet `ZMod p` for generalized `w`-DNFs
whose literals are arbitrary nonempty unary constraints `xᵢ ∈ Sᵢ` (`Sᵢ ⊆ ZMod p`), via a `p`-ary
Razborov encoding [Hastad1986], [Razborov1995]. In particular, this handles generalized `AND`/`OR`
clauses `xᵢ ≠ aᵢ` (`Sᵢ = univ.erase aᵢ`) as well as point literals `xᵢ = aᵢ` (`Sᵢ = {aᵢ}`).

Given a `w`-DNF `F` over `(ZMod p)^n` and a base restriction `ρ₀` with `m` free variables, for
any `s ≤ ℓ` at most `#(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w)^s` extensions of `ρ₀` leaving `ℓ`
variables free fail to reduce `F` to a `p`-ary decision tree of depth `< s`
(`fpDNF_card_switching_le`), hence at most a `2^(-s)` fraction fail whenever
`(4 * p^2 * w + 1) * ℓ ≤ m` (`fpDNF_card_not_shallow_le`).

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpLit`: unary `𝔽_p` literal `(i, S)`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTerm`: conjunction of unary `𝔽_p` literals.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpDNF`: disjunction of `𝔽_p` terms.
* `Cslib.Circuits.Boolean.FpFourierSwitching.ShallowFp`: a Boolean function on `(ZMod p)^n` has a
  `p`-ary decision tree of depth `< s` under a restriction `ρ`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.canonTree`: canonical `p`-ary decision tree of a DNF.
* `Cslib.Circuits.Boolean.FpFourierSwitching.canonPathLen`: path length traced in `canonTree`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpEncode`,
  `Cslib.Circuits.Boolean.FpFourierSwitching.fpDecode`: `p`-ary Razborov encoding and decoding.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.eval_canonTree`: semantic correctness of `canonTree`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.exists_canonPathLen_ge_of_depth`: depth-to-path-length
  witness linking `canonTree` and `canonPathLen`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpEncode_spec`: joint specification (extension,
  free-coordinate drop, code length, literal-index bound, and invertibility) of `fpEncode` /
  `fpDecode`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDecode_fpEncode`: invertibility of the encoding.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDNF_card_switching_le`: counting switching lemma
  over `𝔽_p`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDNF_card_not_shallow_le`: `2^(-s)` failure-fraction
  switching lemma over `𝔽_p`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset

variable {p n : ℕ}

/-- A unary `𝔽_p` literal `(i, S)` asserting `x i ∈ S`. -/
abbrev FpLit (p n : ℕ) := Fin n × Finset (ZMod p)

/-- A conjunction of unary `𝔽_p` literals. -/
abbrev FpTerm (p n : ℕ) := List (FpLit p n)

/-- A disjunction of `𝔽_p` terms (generalized DNF over `𝔽_p`). -/
abbrev FpDNF (p n : ℕ) := List (FpTerm p n)

/-- Evaluate an `𝔽_p` term on `x`. -/
@[expose] def FpTerm.eval (t : FpTerm p n) (x : Fin n → ZMod p) : Bool :=
  t.all fun l => decide (x l.1 ∈ l.2)

/-- Evaluate an `𝔽_p` DNF on `x`. -/
@[expose] def FpDNF.eval (F : FpDNF p n) (x : Fin n → ZMod p) : Bool :=
  F.any fun t => t.eval x

/-- A term is width-`w` well-formed if it has at most `w` literals, distinct coordinates, and
nonempty allowed sets. -/
@[expose] def FpTerm.WellFormed (w : ℕ) (t : FpTerm p n) : Prop :=
  t.length ≤ w ∧ (t.map Prod.fst).Nodup ∧ ∀ l ∈ t, l.2.Nonempty

/-- A DNF is width-`w` well-formed if every term is width-`w` well-formed. -/
@[expose] def FpDNF.WellFormed (w : ℕ) (F : FpDNF p n) : Prop :=
  ∀ t ∈ F, t.WellFormed w

/-- A term is falsified by `ρ` if `ρ` fixes some literal coordinate outside its allowed set. -/
@[expose] def FpTerm.FalsifiedBy (t : FpTerm p n) (ρ : FpRestrict p n) : Prop :=
  ∃ l ∈ t, ∃ a, ρ l.1 = some a ∧ a ∉ l.2

instance (t : FpTerm p n) (ρ : FpRestrict p n) : Decidable (t.FalsifiedBy ρ) := by
  unfold FpTerm.FalsifiedBy
  haveI (l : FpLit p n) : Decidable (∃ a, ρ l.1 = some a ∧ a ∉ l.2) :=
    match ρ l.1 with
    | none => isFalse (by rintro ⟨_, ⟨⟩, _⟩)
    | some a =>
      if hm : a ∈ l.2 then
        isFalse (by rintro ⟨b, hb, hnb⟩; exact hnb (Option.some.inj hb ▸ hm))
      else
        isTrue ⟨a, rfl, hm⟩
  exact inferInstance

/-- The literals of `t` whose coordinates are left free (`none`) by `ρ`. -/
@[expose] def FpTerm.freeLits (t : FpTerm p n) (ρ : FpRestrict p n) : List (FpLit p n) :=
  t.filter fun l => (ρ l.1).isNone

/-- The first term in `F` not falsified by `ρ`. -/
@[expose] def FpDNF.firstLive (F : FpDNF p n) (ρ : FpRestrict p n) : Option (FpTerm p n) :=
  F.find? fun t => !decide (t.FalsifiedBy ρ)

/-- A Boolean function `f` on `(ZMod p)^n` is `s`-shallow under restriction `ρ` if its `{0, 1}`
indicator on `ρ.fill ·` is computed by a `p`-ary decision tree of depth `< s`. -/
@[expose] def ShallowFp [NeZero p] (s : ℕ) (ρ : FpRestrict p n)
    (f : (Fin n → ZMod p) → Bool) : Prop :=
  ∃ t : FpTree p n, (∀ x, t.eval x = if f (fill ρ x) then 1 else 0) ∧ t.depth < s

/-! ### List updates on `p`-ary restrictions -/

/-- Fix each coordinate `v ∈ vs` in `ρ` to `some (x v)` from left to right. -/
@[expose] def setList : List (Fin n) → (Fin n → ZMod p) → FpRestrict p n → FpRestrict p n
  | [], _, ρ => ρ
  | v :: vs, x, ρ => setList vs x (Function.update ρ v (some (x v)))

/-- Canonical element of a nonempty subset `S ⊆ ZMod p` (or `0` if empty). -/
@[expose] noncomputable def satVal (S : Finset (ZMod p)) : ZMod p :=
  if h : S.Nonempty then h.choose else 0

/-- Fix each literal coordinate `l.1` in `ls` to `some (satVal l.2)`. -/
@[expose] noncomputable def setSat : List (FpLit p n) → FpRestrict p n → FpRestrict p n
  | [], ρ => ρ
  | l :: ls, ρ => setSat ls (Function.update ρ l.1 (some (satVal l.2)))

/-- Unfix (`none`) every coordinate `v ∈ vs` in `ρ`. -/
@[expose] def eraseList : List (Fin n) → FpRestrict p n → FpRestrict p n
  | [], ρ => ρ
  | v :: vs, ρ => eraseList vs (Function.update ρ v none)

private lemma satVal_mem {S : Finset (ZMod p)} (hS : S.Nonempty) : satVal S ∈ S := by
  rw [satVal, dite_eq_left hS]
  exact hS.choose_spec

private lemma setList_apply (vs : List (Fin n)) (x : Fin n → ZMod p) (ρ : FpRestrict p n)
    (v : Fin n) : setList vs x ρ v = if v ∈ vs then some (x v) else ρ v := by
  induction vs generalizing ρ with
  | nil => simp [setList]
  | cons u us ih =>
    rw [setList, ih]
    grind [Function.update_apply]

private lemma eraseList_apply (vs : List (Fin n)) (ρ : FpRestrict p n) (v : Fin n) :
    eraseList vs ρ v = if v ∈ vs then none else ρ v := by
  induction vs generalizing ρ with
  | nil => simp [eraseList]
  | cons u us ih =>
    rw [eraseList, ih]
    grind [Function.update_apply]

private lemma setList_congr {vs : List (Fin n)} {x y : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hxy : ∀ v ∈ vs, x v = y v) : setList vs x ρ = setList vs y ρ :=
  funext fun _ => by grind [setList_apply]

private lemma setSat_apply_of_notMem {ls : List (FpLit p n)} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∉ ls.map Prod.fst) : setSat ls ρ v = ρ v := by
  induction ls generalizing ρ with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    rw [setSat, ih hv.2, Function.update_of_ne hv.1]

private lemma setSat_apply_of_mem {ls : List (FpLit p n)} {ρ : FpRestrict p n}
    (hnd : (ls.map Prod.fst).Nodup) {l : FpLit p n} (hl : l ∈ ls) :
    setSat ls ρ l.1 = some (satVal l.2) := by
  induction ls generalizing ρ with
  | nil => cases hl
  | cons l₀ rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hl with rfl | hmem
    · rw [setSat, setSat_apply_of_notMem hnd.1, Function.update_self]
    · exact ih hnd.2 hmem

private lemma freeCoords_setList {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n} :
    freeCoords (setList vs x ρ) = freeCoords ρ \ vs.toFinset := by
  ext i
  grind [freeCoords, List.mem_toFinset, setList_apply]

private lemma extends_setSat {ls : List (FpLit p n)} {x : Fin n → ZMod p}
    {ρ θ : FpRestrict p n} (hfree : ∀ l ∈ ls, ρ l.1 = none)
    (hθ : Extends θ (setList (ls.map Prod.fst) x ρ)) : Extends (setSat ls θ) ρ := fun i a ha => by
  have hni : i ∉ ls.map Prod.fst := fun hm =>
    let ⟨l, hl, he⟩ := List.mem_map.1 hm
    by grind
  rw [setSat_apply_of_notMem hni]
  exact hθ i a (by simp only [setList_apply, hni, ↓reduceIte, ha])

/-! ### Canonical `p`-ary decision tree and path length -/

/-- Query every variable in `vs` sequentially, passing the extended restriction to `cont`. -/
@[expose] def queryList :
    List (Fin n) → FpRestrict p n → (FpRestrict p n → FpTree p n) → FpTree p n
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont => FpTree.branch v fun a => queryList vs (Function.update ρ v (some a)) cont

private lemma eval_queryList (vs : List (Fin n)) (ρ : FpRestrict p n)
    (cont : FpRestrict p n → FpTree p n) (x : Fin n → ZMod p) :
    (queryList vs ρ cont).eval x = (cont (setList vs x ρ)).eval x := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih => exact ih _

private lemma exists_setList_depth_ge [NeZero p] {vs : List (Fin n)}
    (ρ : FpRestrict p n) (cont : FpRestrict p n → FpTree p n) {s : ℕ}
    (hs : s ≤ (queryList vs ρ cont).depth) :
    ∃ x : Fin n → ZMod p, s ≤ vs.length + (cont (setList vs x ρ)).depth := by
  induction vs generalizing ρ s with
  | nil => exact ⟨0, by simpa [queryList, setList] using hs⟩
  | cons v vs ih =>
    simp only [queryList, FpTree.depth, List.length_cons] at hs ⊢
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact ⟨0, Nat.zero_le _⟩
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup univ (univ_nonempty (α := ZMod p))
        (fun a : ZMod p => (queryList vs (Function.update ρ v (some a)) cont).depth)
      obtain ⟨x, hx⟩ := ih (Function.update ρ v (some a)) (by omega : s - 1 ≤ _)
      refine ⟨if v ∈ vs then x else Function.update x v a, ?_⟩
      rw [show setList (v :: vs) (if v ∈ vs then x else Function.update x v a) ρ =
          setList vs x (Function.update ρ v (some a)) from funext fun i => by
        by_cases hv : v ∈ vs <;>
          simp only [hv, ↓reduceIte, setList_apply, List.mem_cons, Function.update_apply] <;> grind]
      omega

/-- Any Boolean function on `(ZMod p)^n` is `s`-shallow under any restriction `ρ` with strictly
fewer than `s` free coordinates (by querying all free coordinates). -/
theorem shallowFp_of_card_freeCoords_lt [NeZero p] {s : ℕ} {ρ : FpRestrict p n}
    (hlt : #(freeCoords ρ) < s) (f : (Fin n → ZMod p) → Bool) : ShallowFp s ρ f := by
  let vs := (freeCoords ρ).toList
  have hdep : ∀ (ws : List (Fin n)) (r : FpRestrict p n),
      (queryList ws r fun ρ' => .leaf (if f (fill ρ' 0) then 1 else 0)).depth ≤ ws.length := by
    intro ws
    induction ws with
    | nil => exact fun _ => Nat.zero_le _
    | cons u us ih =>
      intro r
      simp only [queryList, FpTree.depth, List.length_cons]
      have := Finset.sup_le (s := (univ : Finset (ZMod p))) fun a _ =>
        ih (Function.update r u (some a))
      omega
  exact ⟨queryList vs ρ fun ρ' => .leaf (if f (fill ρ' 0) then 1 else 0), fun x => by
    rw [eval_queryList, FpTree.eval, show fill (setList vs x ρ) 0 = fill ρ x from funext fun i => by
      simp only [fill, setList_apply, vs, Finset.mem_toList, freeCoords, mem_filter, mem_univ,
        true_and]
      cases ρ i <;> simp],
    (hdep vs ρ).trans_lt (Finset.length_toList (freeCoords ρ) ▸ hlt)⟩

/-- Canonical `p`-ary decision tree of `F : FpDNF p n` under `ρ` with recursion `fuel`. -/
@[expose] def canonTree (F : FpDNF p n) : ℕ → FpRestrict p n → FpTree p n
  | 0, _ => .leaf 0
  | fuel + 1, ρ =>
    match F.firstLive ρ with
    | none => .leaf 0
    | some t =>
      match t.freeLits ρ with
      | [] => .leaf 1
      | l :: rest =>
        queryList ((l :: rest).map Prod.fst) ρ fun ρ' => canonTree F fuel ρ'

/-- Path length traced by `x` in `canonTree F fuel ρ`. -/
@[expose] def canonPathLen (F : FpDNF p n) : ℕ → FpRestrict p n → (Fin n → ZMod p) → ℕ
  | 0, _, _ => 0
  | fuel + 1, ρ, x =>
    match F.firstLive ρ with
    | none => 0
    | some t =>
      match t.freeLits ρ with
      | [] => 0
      | l :: rest =>
        (l :: rest).length +
          canonPathLen F fuel (setList ((l :: rest).map Prod.fst) x ρ) x

/-- One-stage lower bound on `canonPathLen` from the first live term's free literals. -/
theorem le_canonPathLen_of_firstLive {F : FpDNF p n} {fuel : ℕ} {ρ : FpRestrict p n}
    {t : FpTerm p n} (hfl : F.firstLive ρ = some t) (x : Fin n → ZMod p) :
    (t.freeLits ρ).length ≤ canonPathLen F (fuel + 1) ρ x := by
  simp only [canonPathLen, hfl]
  cases t.freeLits ρ <;> simp

/-- For any DNF `F` and recursion fuel strictly exceeding `#(freeCoords ρ)`,
`canonTree F fuel ρ` evaluates to the `{0, 1}` indicator of `F.eval (fill ρ ·)`. -/
theorem eval_canonTree (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n), #(freeCoords ρ) < fuel →
      ∀ x, (canonTree F fuel ρ).eval x = if F.eval (fill ρ x) then 1 else 0
  | 0, _, hlt, _ => by omega
  | fuel + 1, ρ, hlt, x => by
    simp only [canonTree]
    cases hfl : F.firstLive ρ with
    | none =>
      have hEv : F.eval (fill ρ x) = false := List.any_eq_false.2 fun t ht => by
        obtain ⟨l, hl, a, hρ, hna⟩ : t.FalsifiedBy ρ := by simpa using List.find?_eq_none.1 hfl t ht
        rw [Bool.not_eq_true, FpTerm.eval, List.all_eq_false]
        exact ⟨l, hl, by simp [fill, hρ, hna]⟩
      simp [FpTree.eval, hEv]
    | some t =>
      dsimp only
      have hnf : ¬ t.FalsifiedBy ρ := by simpa using List.find?_some hfl
      cases hls : t.freeLits ρ with
      | nil =>
        simp [FpTree.eval, show F.eval (fill ρ x) = true from
          List.any_eq_true.2 ⟨t, List.mem_of_find?_eq_some hfl, List.all_eq_true.2 fun l hl => by
            cases hρ : ρ l.1 with
            | none => exact nomatch (hls ▸ List.mem_filter.2 ⟨hl, by simp [hρ]⟩ : l ∈ [])
            | some a =>
              by_contra hna
              exact hnf ⟨l, hl, a, hρ, by simpa [fill, hρ] using hna⟩⟩]
      | cons l rest =>
        dsimp only
        rw [eval_queryList]
        have hfree : ∀ v ∈ (l :: rest).map Prod.fst, ρ v = none := fun v hv =>
          let ⟨l', hl', he⟩ := List.mem_map.1 hv
          he ▸ Option.isNone_iff_eq_none.1
            (List.mem_filter.1 (show l' ∈ t.freeLits ρ from hls ▸ hl')).2
        have hss : freeCoords (setList ((l :: rest).map Prod.fst) x ρ) ⊂ freeCoords ρ :=
          freeCoords_setList ▸ (Finset.ssubset_iff_of_subset sdiff_subset).2
            ⟨l.1, mem_filter.2 ⟨mem_univ _, hfree l.1 (by simp)⟩, by simp⟩
        rw [eval_canonTree F fuel _ (Nat.lt_of_lt_of_le (Finset.card_lt_card hss)
          (Nat.lt_succ_iff.1 hlt)) x,
          show fill (setList ((l :: rest).map Prod.fst) x ρ) x = fill ρ x from funext fun i => by
            by_cases hi : i ∈ (l :: rest).map Prod.fst
            · simp only [fill, setList_apply, hi, ↓reduceIte, hfree i hi, Option.getD_some,
                Option.getD_none]
            · simp only [fill, setList_apply, hi, ↓reduceIte]]

/-- `canonPathLen F fuel ρ x` depends only on the values of `x` on `freeCoords ρ`. -/
theorem canonPathLen_congr (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n) {x y : Fin n → ZMod p},
      (∀ i ∈ freeCoords ρ, x i = y i) →
      canonPathLen F fuel ρ x = canonPathLen F fuel ρ y
  | 0, _, _, _, _ => rfl
  | fuel + 1, ρ, x, y, hxy => by
    simp only [canonPathLen]
    cases hfl : F.firstLive ρ with
    | none => rfl
    | some t =>
      dsimp only
      cases hls : t.freeLits ρ with
      | nil => rfl
      | cons l rest =>
        dsimp only
        rw [setList_congr fun v hv => hxy v (mem_filter.2 ⟨mem_univ v,
          let ⟨l', hl', he⟩ := List.mem_map.1 hv
          he ▸ Option.isNone_iff_eq_none.1
            (List.mem_filter.1 (show l' ∈ t.freeLits ρ from hls ▸ hl')).2⟩)]
        exact congrArg _ (canonPathLen_congr F fuel _ fun i hi =>
          hxy i (sdiff_subset (freeCoords_setList ▸ hi)))

/-- For any DNF `F`, if `canonTree F fuel ρ` has depth at least `s`, then some input `x` traces a
canonical path of length at least `s` in `canonPathLen F fuel ρ`. -/
theorem exists_canonPathLen_ge_of_depth [NeZero p] (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n) {s : ℕ},
      s ≤ (canonTree F fuel ρ).depth → ∃ x : Fin n → ZMod p, s ≤ canonPathLen F fuel ρ x
  | 0, _, _, hs => ⟨0, by simpa [canonTree, FpTree.depth, canonPathLen] using hs⟩
  | fuel + 1, ρ, s, hs => by
    simp only [canonTree] at hs
    cases hfl : F.firstLive ρ with
    | none => exact ⟨0, by simpa [canonPathLen, FpTree.depth, hfl] using hs⟩
    | some t =>
      simp only [hfl] at hs
      cases hls : t.freeLits ρ with
      | nil => exact ⟨0, by simpa [canonPathLen, FpTree.depth, hfl, hls] using hs⟩
      | cons l rest =>
        simp only [hls] at hs
        let vs := (l :: rest).map Prod.fst
        obtain ⟨x₁, hx₁⟩ := exists_setList_depth_ge (vs := vs) ρ (canonTree F fuel) hs
        obtain ⟨x₂, hx₂⟩ := exists_canonPathLen_ge_of_depth F fuel (setList vs x₁ ρ)
          (by omega : s - vs.length ≤ _)
        refine ⟨vs.toFinset.piecewise x₁ x₂, ?_⟩
        simp only [canonPathLen, hfl, hls]
        rw [show (l :: rest).map Prod.fst = vs from rfl,
          setList_congr (y := x₁) fun v hv =>
            Finset.piecewise_eq_of_mem _ _ _ (List.mem_toFinset.2 hv),
          canonPathLen_congr F fuel _ (y := x₂) fun i hi =>
            Finset.piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 (freeCoords_setList ▸ hi)).2]
        have : vs.length = (l :: rest).length := List.length_map Prod.fst
        omega

/-! ### `p`-ary Razborov encoding and decoding -/

/-- Encode one stage of free literals `step` of term `t` under input `x`. -/
@[expose] def encodeStage (t : FpTerm p n) (x : Fin n → ZMod p) :
    List (FpLit p n) → List (ℕ × ZMod p × Bool)
  | [] => []
  | [l] => [((t.map Prod.fst).idxOf l.1, x l.1, true)]
  | l :: l' :: rest =>
    ((t.map Prod.fst).idxOf l.1, x l.1, false) :: encodeStage t x (l' :: rest)

/-- Decode one stage of tokens for term `t` starting from restriction `θ`. -/
@[expose] def decodeStage (t : FpTerm p n) :
    FpRestrict p n → List (ℕ × ZMod p × Bool) →
    FpRestrict p n × List (Fin n) × List (ℕ × ZMod p × Bool)
  | θ, [] => (θ, [], [])
  | θ, (idx, val, isEnd) :: rest =>
    match (t.map Prod.fst)[idx]? with
    | none => (θ, [], rest)
    | some v =>
      let θ' := Function.update θ v (some val)
      if isEnd then (θ', [v], rest)
      else
        let (θ'', vs, rem) := decodeStage t θ' rest
        (θ'', v :: vs, rem)

private lemma encodeStage_length (t : FpTerm p n) (x : Fin n → ZMod p) (step : List (FpLit p n)) :
    (encodeStage t x step).length = step.length := by
  induction step with
  | nil => rfl
  | cons l rest ih =>
    cases rest <;> simp [encodeStage, ih]

private lemma encodeStage_idx_lt {w : ℕ} {t : FpTerm p n} (ht : t.WellFormed w)
    (x : Fin n → ZMod p) {step : List (FpLit p n)} (hsub : ∀ l ∈ step, l ∈ t) :
    ∀ e ∈ encodeStage t x step, e.1 < w := by
  induction step with
  | nil => exact fun _ h => nomatch h
  | cons l rest ih =>
    have hlt : (t.map Prod.fst).idxOf l.1 < w :=
      (List.idxOf_lt_length_iff.2 (List.mem_map.2 ⟨l, hsub l List.mem_cons_self, rfl⟩)).trans_le
        (by simpa using ht.1)
    cases rest with
    | nil => exact fun e he => List.mem_singleton.1 he ▸ hlt
    | cons l' rest' =>
      exact fun e he => (List.mem_cons.1 he).elim (· ▸ hlt)
        (ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) e)

private lemma decodeStage_length_lt (t : FpTerm p n) (θ : FpRestrict p n)
    (c : ℕ × ZMod p × Bool) (cs : List (ℕ × ZMod p × Bool)) :
    (decodeStage t θ (c :: cs)).2.2.length < (c :: cs).length := by
  induction cs generalizing θ c with
  | nil =>
    rcases c with ⟨idx, val, isEnd⟩
    simp only [decodeStage]
    cases (t.map Prod.fst)[idx]? <;> cases isEnd <;> simp
  | cons c' cs' ih =>
    rcases c with ⟨idx, val, isEnd⟩
    simp only [decodeStage]
    cases h : (t.map Prod.fst)[idx]? <;> cases isEnd <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.lt_succ_self]
    exact (ih _ c').trans (Nat.lt_succ_self _)

private lemma decodeStage_encodeStage {t : FpTerm p n}
    (x : Fin n → ZMod p) (θ : FpRestrict p n) {step : List (FpLit p n)}
    (hne : step ≠ []) (hsub : ∀ l ∈ step, l ∈ t) (rest : List (ℕ × ZMod p × Bool)) :
    decodeStage t θ (encodeStage t x step ++ rest) =
      (setList (step.map Prod.fst) x θ, step.map Prod.fst, rest) := by
  induction step generalizing θ with
  | nil => exact absurd rfl hne
  | cons l tail ih =>
    have hlt : (t.map Prod.fst).idxOf l.1 < (t.map Prod.fst).length :=
      List.idxOf_lt_length_iff.2 (List.mem_map.2 ⟨l, hsub l List.mem_cons_self, rfl⟩)
    have hidx : (t.map Prod.fst)[(t.map Prod.fst).idxOf l.1]? = some l.1 := by
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    cases tail with
    | nil => simp [encodeStage, decodeStage, hidx, setList]
    | cons l' tail' =>
      simp only [encodeStage, List.cons_append, decodeStage, hidx, Bool.false_eq_true, ite_false,
        List.map_cons]
      rw [ih _ (List.cons_ne_nil _ _) (fun u hu => hsub u (List.mem_cons_of_mem _ hu))]
      rfl

/-- `p`-ary Razborov encoder: extends `ρ` along up to `rem` queried coordinates of `canonTree`
on `x`, emitting one code token per fixed coordinate (length `rem` whenever
`rem ≤ canonPathLen F fuel ρ x`). -/
@[expose] noncomputable def fpEncode (F : FpDNF p n) (x : Fin n → ZMod p) :
    ℕ → FpRestrict p n → FpRestrict p n × List (ℕ × ZMod p × Bool)
  | 0, ρ => (ρ, [])
  | rem + 1, ρ =>
    match F.firstLive ρ with
    | none => (ρ, [])
    | some t =>
      match t.freeLits ρ with
      | [] => (ρ, [])
      | l :: rest =>
        let step := (l :: rest).take (rem + 1)
        let ρ' := setList (step.map Prod.fst) x ρ
        let r := fpEncode F x (rem + 1 - step.length) ρ'
        (setSat step r.1, encodeStage t x step ++ r.2)
termination_by rem => rem
decreasing_by
  simp only [List.length_take, List.length_cons]
  omega

/-- `p`-ary Razborov decoder: replays the encoded stages and erases the queried coordinates to
recover `ρ`. -/
@[expose] def fpDecode (F : FpDNF p n) :
    FpRestrict p n → List (ℕ × ZMod p × Bool) → FpRestrict p n
  | θ, [] => θ
  | θ, c :: cs =>
    match F.firstLive θ with
    | none => θ
    | some t =>
      match _h : decodeStage t θ (c :: cs) with
      | (θ', vs, rem) => eraseList vs (fpDecode F θ' rem)
termination_by _ cs => cs.length
decreasing_by
  have hlt := decodeStage_length_lt t θ c cs
  rw [_h] at hlt
  exact hlt

private lemma fpEncode_step_spec {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) {m : ℕ} {ρ : FpRestrict p n} {t : FpTerm p n} {l : FpLit p n}
    {rest : List (FpLit p n)} (hfl : F.firstLive ρ = some t) (hls : t.freeLits ρ = l :: rest)
    (hih : let step := (l :: rest).take (m + 1)
      let ρ' := setList (step.map Prod.fst) x ρ
      let r := fpEncode F x (m + 1 - step.length) ρ'
      Extends r.1 ρ' ∧ #(freeCoords r.1) + (m + 1 - step.length) = #(freeCoords ρ') ∧
        r.2.length = m + 1 - step.length ∧ (∀ e ∈ r.2, e.1 < w) ∧ fpDecode F r.1 r.2 = ρ') :
    let r := fpEncode F x (m + 1) ρ
    Extends r.1 ρ ∧ #(freeCoords r.1) + (m + 1) = #(freeCoords ρ) ∧
      r.2.length = m + 1 ∧ (∀ e ∈ r.2, e.1 < w) ∧ fpDecode F r.1 r.2 = ρ := by
  dsimp only at hih
  rcases hih with ⟨hExt', hCard', hLen', hIdx', hDec'⟩
  set step := (l :: rest).take (m + 1)
  set ρ' := setList (step.map Prod.fst) x ρ
  set r := fpEncode F x (m + 1 - step.length) ρ'
  have hwt := hF t (List.mem_of_find?_eq_some hfl)
  have hstep_sub : step.Sublist (t.freeLits ρ) := hls ▸ List.take_sublist _ _
  have hstep_mem : ∀ {u}, u ∈ step → u ∈ t ∧ ρ u.1 = none := fun hu =>
    let ⟨h1, h2⟩ := List.mem_filter.1 (hstep_sub.subset hu)
    ⟨h1, Option.isNone_iff_eq_none.1 h2⟩
  have hnd_step : (step.map Prod.fst).Nodup :=
    hwt.2.1.sublist ((hstep_sub.trans List.filter_sublist).map Prod.fst)
  have hstep_ne : step ≠ [] := by simp [step]
  have hExt : Extends (setSat step r.1) ρ := extends_setSat (fun _ hu => (hstep_mem hu).2) hExt'
  have hni : ∀ u ∈ t, u ∉ step → u.1 ∉ step.map Prod.fst := fun u hu hnu hm =>
    let ⟨u', hu', heq⟩ := List.mem_map.1 hm
    hnu (List.inj_on_of_nodup_map hwt.2.1 hu (hstep_mem hu').1 heq.symm ▸ hu')
  have hfl_θ : F.firstLive (setSat step r.1) = some t := by
    obtain ⟨ht_live, as, bs, hFeq, has⟩ := List.find?_eq_some_iff_append.1 hfl
    have hnf : ¬ t.FalsifiedBy ρ := by simpa using ht_live
    have hnf_θ : ¬ t.FalsifiedBy (setSat step r.1) := by
      rintro ⟨u, hu, a, ha, hna⟩
      by_cases hus : u ∈ step
      · exact hna ((Option.some.inj (setSat_apply_of_mem hnd_step hus ▸ ha)) ▸
          satVal_mem (hwt.2.2 u hu))
      · rw [setSat_apply_of_notMem (hni u hu hus)] at ha
        cases hρ : ρ u.1 with
        | none =>
          have hzero : m + 1 - step.length = 0 := by
            by_contra hne
            have hEq : step = l :: rest := List.take_of_length_le (by
              simp only [step, List.length_take] at hne
              omega)
            exact hus (hEq ▸ hls ▸ List.mem_filter.2 ⟨hu, by simp [hρ]⟩)
          simp only [r, hzero, fpEncode, ρ', setList_apply, hni u hu hus, ↓reduceIte, hρ] at ha
          cases ha
        | some b =>
          have hθb := setSat_apply_of_notMem (hni u hu hus) ▸ hExt u.1 b hρ
          exact hnf ⟨u, hu, a, by grind, hna⟩
    exact List.find?_eq_some_iff_append.2 ⟨by simp [hnf_θ], as, bs, hFeq, fun t' ht' =>
      let ⟨u, hu, a, hρ, hna⟩ : t'.FalsifiedBy ρ := by simpa using has t' ht'
      by simp [show t'.FalsifiedBy (setSat step r.1) from ⟨u, hu, a, hExt u.1 a hρ, hna⟩]⟩
  have hfix_r1 : ∀ u ∈ step, r.1 u.1 = some (x u.1) := fun u hu =>
    hExt' u.1 (x u.1) (by simp [ρ', setList_apply, List.mem_map.2 ⟨u, hu, rfl⟩])
  have hcard_ρ' : #(freeCoords ρ') + step.length = #(freeCoords ρ) := by
    have hsub : (step.map Prod.fst).toFinset ⊆ freeCoords ρ := fun v hv =>
      let ⟨u, hu, he⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      mem_filter.2 ⟨mem_univ _, he ▸ (hstep_mem hu).2⟩
    rw [freeCoords_setList, card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hnd_step,
      List.length_map]
    exact Nat.sub_add_cancel
      (by simpa [List.toFinset_card_of_nodup hnd_step] using card_le_card hsub)
  have hcard_θ : freeCoords (setSat step r.1) = freeCoords r.1 := by
    ext i
    simp only [freeCoords, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ step.map Prod.fst
    · exact let ⟨u, hu, he⟩ := List.mem_map.1 hi
        he ▸ by simp [setSat_apply_of_mem hnd_step hu, hfix_r1 u hu]
    · rw [setSat_apply_of_notMem hi]
  have hstep_le : step.length ≤ m + 1 := List.length_take_le _ _
  rw [show fpEncode F x (m + 1) ρ = (setSat step r.1, encodeStage t x step ++ r.2) by
    conv_lhs => unfold fpEncode
    simp only [hfl, hls]
    rfl]
  refine ⟨hExt, hcard_θ.symm ▸ by omega,
    by simpa only [List.length_append, encodeStage_length, hLen'] using
      Nat.add_sub_cancel' hstep_le,
    fun e he => (List.mem_append.1 he).elim
      (encodeStage_idx_lt hwt x (fun _ hu => (hstep_mem hu).1) e) (hIdx' e), ?_⟩
  cases hc : encodeStage t x step with
  | nil =>
    exact absurd (List.eq_nil_of_length_eq_zero
      (encodeStage_length t x step ▸ congrArg List.length hc))
      hstep_ne
  | cons c₀ cs₀ =>
    rw [List.cons_append]
    conv_lhs => unfold fpDecode
    rw [hfl_θ]
    dsimp only
    simp only [← List.cons_append, ← hc,
      decodeStage_encodeStage x (setSat step r.1) hstep_ne (fun _ hu => (hstep_mem hu).1) r.2]
    rw [show setList (step.map Prod.fst) x (setSat step r.1) = r.1 from funext fun i => by
      by_cases hi : i ∈ step.map Prod.fst
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi
        simp [setList_apply, hi, hfix_r1 u hu]
      · simp [setList_apply, hi, setSat_apply_of_notMem hi], hDec']
    exact funext fun i => by
      by_cases hi : i ∈ step.map Prod.fst
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi
        simp [eraseList_apply, hi, (hstep_mem hu).2]
      · simp [eraseList_apply, ρ', setList_apply, hi]

/-- Joint specification and invertibility of `fpEncode` / `fpDecode`: whenever
`rem ≤ canonPathLen F fuel ρ x`, `r := fpEncode F x rem ρ` extends `ρ`, fixes exactly `rem`
additional free coordinates, emits a length-`rem` code whose literal indices are `< w`, and
decodes back to `ρ` under `fpDecode F`. -/
theorem fpEncode_spec {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) :
    ∀ (rem fuel : ℕ) (ρ : FpRestrict p n), rem ≤ canonPathLen F fuel ρ x →
      let r := fpEncode F x rem ρ
      Extends r.1 ρ ∧
      #(freeCoords r.1) + rem = #(freeCoords ρ) ∧
      r.2.length = rem ∧
      (∀ e ∈ r.2, e.1 < w) ∧
      fpDecode F r.1 r.2 = ρ := fun rem =>
  Nat.strongRecOn rem fun rem ih fuel ρ hle => by
    cases rem with
    | zero =>
      unfold fpEncode
      dsimp only
      refine ⟨Extends.refl ρ, Nat.add_zero _, rfl, (fun _ h => nomatch h), ?_⟩
      unfold fpDecode
      rfl
    | succ m =>
      cases fuel with
      | zero => simp [canonPathLen] at hle
      | succ fuel' =>
        simp only [canonPathLen] at hle
        cases hfl : F.firstLive ρ with
        | none => simp [hfl] at hle
        | some t =>
          simp only [hfl] at hle
          cases hls : t.freeLits ρ with
          | nil => simp [hls] at hle
          | cons l rest =>
            simp only [hls] at hle
            let step := (l :: rest).take (m + 1)
            have hpos : 0 < step.length := by simp [step]
            refine fpEncode_step_spec hF x hfl hls (ih (m + 1 - step.length) (by omega) fuel' _ ?_)
            by_cases hcase : m + 1 ≤ (l :: rest).length
            · have : step.length = m + 1 := List.length_take_of_le hcase
              omega
            · have htake : List.take (m + 1) (l :: rest) = l :: rest :=
                List.take_of_length_le (by omega)
              have : step.length = (l :: rest).length := by simp [step, htake]
              rw [htake]
              omega

/-- Invertibility of `fpEncode` via `fpDecode` whenever `s ≤ canonPathLen F fuel ρ x` for a
well-formed DNF `F`. -/
theorem fpDecode_fpEncode {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) {s fuel : ℕ} {ρ : FpRestrict p n} (hle : s ≤ canonPathLen F fuel ρ x) :
    let r := fpEncode F x s ρ
    fpDecode F r.1 r.2 = ρ :=
  (fpEncode_spec hF x s fuel ρ hle).2.2.2.2

/-- **Counting switching lemma over `𝔽_p`**: for a width-`w` generalized DNF `F` over `(ZMod p)^n`
and `s ≤ ℓ`, at most `#(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w)^s` extensions of `ρ₀` with `ℓ` free
coordinates fail to make `F` `s`-shallow. -/
theorem fpDNF_card_switching_le [NeZero p] {w s ℓ : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (ρ₀ : FpRestrict p n) (hsℓ : s ≤ ℓ)
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ F.eval] :
    #((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval) ≤
      #(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w) ^ s := by
  let bad := (withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval
  have hlong (ρ : FpRestrict p n) (hρ : ρ ∈ bad) :
      ∃ x : Fin n → ZMod p, s ≤ canonPathLen F (ℓ + 1) ρ x := by
    have hmem := mem_filter.1 hρ
    have hfc : #(freeCoords ρ) = ℓ := (mem_withFreeExt_iff.1 hmem.1).2
    refine exists_canonPathLen_ge_of_depth F (ℓ + 1) ρ ?_
    by_contra! hlt
    exact hmem.2 ⟨canonTree F (ℓ + 1) ρ, eval_canonTree F (ℓ + 1) ρ (by omega), hlt⟩
  have hspec (ρ : {ρ : FpRestrict p n // ρ ∈ bad}) :=
    fpEncode_spec hF (hlong ρ.val ρ.property).choose s (ℓ + 1) ρ.val
      (hlong ρ.val ρ.property).choose_spec
  let enc (ρ : {ρ : FpRestrict p n // ρ ∈ bad}) :
      FpRestrict p n × (Fin s → Fin w × ZMod p × Bool) :=
    let r := fpEncode F (hlong ρ.val ρ.property).choose s ρ.val
    (r.1, fun j =>
      let e := r.2[j.val]'((hspec ρ).2.2.1.symm ▸ j.isLt)
      (⟨e.1, (hspec ρ).2.2.2.1 e (List.getElem_mem _)⟩, e.2))
  refine (card_attach (s := bad) ▸ Finset.card_le_card_of_injOn (t := withFreeExt ρ₀ (ℓ - s) ×ˢ
      (univ : Finset (Fin s → Fin w × ZMod p × Bool))) enc
    (fun ρ _ => by
      have hρ₀ := mem_withFreeExt_iff.1 (mem_filter.1 ρ.property).1
      refine mem_product.2 ⟨mem_withFreeExt_iff.2 ⟨(hspec ρ).1.trans hρ₀.1, ?_⟩, mem_univ _⟩
      have := (hspec ρ).2.1
      change #(freeCoords (fpEncode F _ s ρ.val).1) = ℓ - s
      omega)
    fun ρ₁ _ ρ₂ _ heq => Subtype.ext <| by
      rw [← (hspec ρ₁).2.2.2.2, ← (hspec ρ₂).2.2.2.2, congrArg Prod.fst heq,
        List.ext_getElem ((hspec ρ₁).2.2.1.trans (hspec ρ₂).2.2.1.symm) fun k hk₁ _ => by
          have hj := congrFun (congrArg Prod.snd heq) ⟨k, (hspec ρ₁).2.2.1 ▸ hk₁⟩
          dsimp only [enc] at hj
          exact Prod.ext (congrArg (fun q => q.1.val) hj) (congrArg (fun q => q.2) hj)]).trans_eq ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, Fintype.card_bool]
  ring

/-- **Failure-fraction switching lemma over `𝔽_p`**: for a width-`w` generalized DNF `F` and base
restriction `ρ₀` with `m` free coordinates, at most a `2^(-s)` fraction of extensions of `ρ₀`
leaving `ℓ` variables free fail to make `F` `s`-shallow whenever `(4 * p^2 * w + 1) * ℓ ≤ m`. -/
theorem fpDNF_card_not_shallow_le [NeZero p] {w s ℓ : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (ρ₀ : FpRestrict p n) (hℓ : (4 * p ^ 2 * w + 1) * ℓ ≤ #(freeCoords ρ₀))
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ F.eval] :
    2 ^ s * #((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval) ≤ #(withFreeExt ρ₀ ℓ) := by
  set m := #(freeCoords ρ₀)
  rcases lt_or_ge ℓ s with hlt | hsℓ
  · rw [filter_eq_empty_iff.2 fun ρ hρ hns =>
      hns (shallowFp_of_card_freeCoords_lt ((mem_withFreeExt_iff.1 hρ).2.symm ▸ hlt) F.eval),
      card_empty, mul_zero]
    exact Nat.zero_le _
  · have hℓm : ℓ ≤ m := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓ
    have hsw := fpDNF_card_switching_le hF ρ₀ hsℓ
    rw [card_withFreeExt] at hsw ⊢
    refine (Nat.mul_le_mul_left _ hsw).trans <|
      (show 2 ^ s * (m.choose (ℓ - s) * p ^ (m - (ℓ - s)) * (2 * p * w) ^ s) =
        (4 * p ^ 2 * w) ^ s * m.choose (ℓ - s) * p ^ (m - ℓ) by
        rw [show m - (ℓ - s) = (m - ℓ) + s by omega, pow_add,
          show (4 * p ^ 2 * w) ^ s = 2 ^ s * p ^ s * (2 * p * w) ^ s by
            rw [← mul_pow, ← mul_pow, show 2 * p * (2 * p * w) = 4 * p ^ 2 * w by ring]]
        ring).trans_le (Nat.mul_le_mul_right _ (Nat.pow_mul_choose_sub_le_choose_of_mul_le hsℓ hℓ))

end Cslib.Circuits.Boolean.FpFourierSwitching
