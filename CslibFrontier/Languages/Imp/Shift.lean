/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Imp.Semantics
import Mathlib.Computability.Primrec.List

/-!
# Variable Shifting and Cantor Pairing Macros in IMP

This module defines variable-index shifting (`shiftStmt`) with state framing (`State.dropVars`,
`State.splice`), proves semantic correctness and primitive recursiveness of shifting, and
constructs `IMP` statement macros for Cantor pairing (`stmtPair`) and unpairing (`stmtUnpair`).

## Main definitions

* `Cslib.Languages.Imp.State.dropVars`, `State.splice`: state framing operations.
* `Cslib.Languages.Imp.shiftStmt`: variable shifting of statements by `k`.
* `Cslib.Languages.Imp.stmtPair`, `stmtUnpair`: `IMP` Cantor pairing and unpairing macros.

## Main results

* `Cslib.Languages.Imp.evalStmt_shiftStmt_iff`: operational correctness and framing of
  `shiftStmt`.
* `Cslib.Languages.Imp.primrec_shiftStmt`: primitive recursiveness of `shiftStmt`.
* `Cslib.Languages.Imp.evalStmt_stmtPair`, `evalStmt_stmtUnpair`: correctness of the
  Cantor pairing and unpairing macros.
-/

public section

namespace Cslib.Languages.Imp

/-! ### Variable shifting and state framing -/

/-- Drop the first `k` variables from a state (`(σ.dropVars k).get v = σ.get (v + k)`). -/
def State.dropVars (σ : State) (k : ℕ) : State :=
  ⟨σ.vals.drop k, by
    intro hlast
    cases h : σ.vals.drop k with
    | nil => simp [h] at hlast
    | cons y ys =>
      have hlen : k < σ.vals.length := by
        by_contra hle
        have : σ.vals.drop k = [] := List.drop_eq_nil_of_le (not_lt.1 hle)
        simp [this] at h
      have hlast_eq : (σ.vals.drop k).getLast? = σ.vals.getLast? := by
        rw [List.getLast?_drop]
        have : ¬σ.vals.length ≤ k := not_le.2 hlen
        simp [this]
      exact σ.no_trailing_zero (hlast_eq.symm.trans hlast)⟩

/-- Reading variable `v` in `σ.dropVars k` reads variable `v + k` in `σ`. -/
@[simp]
theorem State.get_dropVars (σ : State) (k v : ℕ) : (σ.dropVars k).get v = σ.get (v + k) := by
  simp [State.dropVars, State.get, List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]

/-- Splice two states at index `k`: variables `< k` come from `σ`, variables `≥ k` from `τ`. -/
def State.splice (k : ℕ) (σ τ : State) : State :=
  let n := k + τ.vals.length
  let l := (List.range n).map fun v ↦ if v < k then σ.get v else τ.get (v - k)
  State.ofList l

/-- Reading a variable `< k` in `State.splice k σ τ` returns `σ.get v`. -/
theorem State.get_splice_lt {k v : ℕ} (h : v < k) (σ τ : State) :
    (State.splice k σ τ).get v = σ.get v := by
  rw [State.splice, State.get_ofList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp [h]

/-- Reading a variable `≥ k` in `State.splice k σ τ` returns `τ.get (v - k)`. -/
theorem State.get_splice_ge {k v : ℕ} (h : k ≤ v) (σ τ : State) :
    (State.splice k σ τ).get v = τ.get (v - k) := by
  rw [State.splice, State.get_ofList]
  by_cases hlt : v < k + τ.vals.length
  · have hnot : ¬v < k := not_lt.2 h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp [hnot]
  · have hge : τ.vals.length ≤ v - k := by omega
    have hnone1 : (List.range (k + τ.vals.length))[v]? = none :=
      List.getElem?_eq_none (by simp only [List.length_range]; omega)
    have hnone2 : τ.vals[v - k]? = none := List.getElem?_eq_none hge
    simp [State.get, List.getD_eq_getElem?_getD, hnone1, hnone2]

/-- Dropping `k` variables from `State.splice k σ τ` recovers `τ`. -/
@[simp]
theorem State.dropVars_splice (k : ℕ) (σ τ : State) :
    (State.splice k σ τ).dropVars k = τ := by
  apply State.ext_get
  intro v
  rw [State.get_dropVars, State.get_splice_ge (by omega)]
  simp

/-- Splicing `σ` with `σ.dropVars k` recovers `σ`. -/
@[simp]
theorem State.splice_dropVars (k : ℕ) (σ : State) :
    State.splice k σ (σ.dropVars k) = σ := by
  apply State.ext_get
  intro v
  by_cases h : v < k
  · exact State.get_splice_lt h σ _
  · rw [State.get_splice_ge (not_lt.1 h), State.get_dropVars]
    congr 1; omega

private theorem splice_splice (k : ℕ) (σ τ π : State) :
    State.splice k (State.splice k σ τ) π = State.splice k σ π := by
  apply State.ext_get
  intro v
  by_cases hv : v < k
  · rw [State.get_splice_lt hv, State.get_splice_lt hv, State.get_splice_lt hv]
  · rw [State.get_splice_ge (not_lt.1 hv), State.get_splice_ge (not_lt.1 hv)]

private def shiftAExp (k : ℕ) : AExp → AExp
  | .zero => .zero
  | .one => .one
  | .var v => .var (v + k)
  | .add e₁ e₂ => .add (shiftAExp k e₁) (shiftAExp k e₂)
  | .sub e₁ e₂ => .sub (shiftAExp k e₁) (shiftAExp k e₂)
  | .mul e₁ e₂ => .mul (shiftAExp k e₁) (shiftAExp k e₂)
  | .div e₁ e₂ => .div (shiftAExp k e₁) (shiftAExp k e₂)

private def shiftBExp (k : ℕ) : BExp → BExp
  | .tt => .tt
  | .ff => .ff
  | .not b => .not (shiftBExp k b)
  | .and b₁ b₂ => .and (shiftBExp k b₁) (shiftBExp k b₂)
  | .lt e₁ e₂ => .lt (shiftAExp k e₁) (shiftAExp k e₂)
  | .eq e₁ e₂ => .eq (shiftAExp k e₁) (shiftAExp k e₂)

/-- Shift all variable indices in a statement by `k`. -/
def shiftStmt (k : ℕ) : Stmt → Stmt
  | .assign v e => .assign (v + k) (shiftAExp k e)
  | .seq s₁ s₂ => .seq (shiftStmt k s₁) (shiftStmt k s₂)
  | .ifThen b s => .ifThen (shiftBExp k b) (shiftStmt k s)
  | .whileDo b s => .whileDo (shiftBExp k b) (shiftStmt k s)

@[simp]
private theorem evalAExp_shiftAExp (k : ℕ) (σ : State) (e : AExp) :
    evalAExp σ (shiftAExp k e) = evalAExp (σ.dropVars k) e := by
  induction e with
  | zero | one => rfl
  | var _ => simp [shiftAExp, evalAExp]
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ =>
    simp [shiftAExp, evalAExp, ih₁, ih₂]

@[simp]
private theorem evalBExp_shiftBExp (k : ℕ) (σ : State) (b : BExp) :
    evalBExp σ (shiftBExp k b) = evalBExp (σ.dropVars k) b := by
  induction b with
  | tt | ff => rfl
  | not _ ih => simp [shiftBExp, evalBExp, ih]
  | and _ _ ih₁ ih₂ => simp [shiftBExp, evalBExp, ih₁, ih₂]
  | lt _ _ | eq _ _ => simp [shiftBExp, evalBExp]

private theorem set_dropVars (k : ℕ) (σ : State) (v : ℕ) (z : ℤ) :
    (σ.set (v + k) z).dropVars k = (σ.dropVars k).set v z := by
  apply State.ext_get
  intro w
  by_cases h : w = v
  · subst h; simp
  · have h' : w + k ≠ v + k := by omega
    simp [State.get_set_ne _ h, State.get_set_ne _ h']

private theorem splice_set (k : ℕ) (σ τ : State) (v : ℕ) (z : ℤ) :
    State.splice k σ (τ.set v z) = (State.splice k σ τ).set (v + k) z := by
  apply State.ext_get
  intro w
  by_cases hlt : w < k
  · have hne : w ≠ v + k := by omega
    rw [State.get_splice_lt hlt, State.get_set_ne _ hne, State.get_splice_lt hlt]
  · have hge : k ≤ w := not_lt.1 hlt
    rw [State.get_splice_ge hge]
    by_cases hw : w = v + k
    · subst hw; simp
    · have hw' : w - k ≠ v := by omega
      rw [State.get_set_ne _ hw', State.get_set_ne _ hw, State.get_splice_ge hge]

/-- Soundness of variable shifting: executing `shiftStmt k s` preserves every variable `< k`
and executes `s` on the shifted state `dropVars k`. -/
theorem evalStmt_shiftStmt_iff (k : ℕ) {s : Stmt} {σ π : State} :
    EvalStmt (shiftStmt k s) σ π ↔
      EvalStmt s (σ.dropVars k) (π.dropVars k) ∧ ∀ v < k, π.get v = σ.get v := by
  constructor
  · intro h
    generalize hs : shiftStmt k s = s' at h
    induction h generalizing s with
    | assign v e σ =>
      cases s with
      | assign v₀ e₀ =>
        cases hs
        refine ⟨?_, fun w hw ↦ State.get_set_ne σ (by omega) _⟩
        rw [evalAExp_shiftAExp, set_dropVars]
        exact EvalStmt.assign v₀ e₀ (σ.dropVars k)
      | _ => cases hs
    | seq _ _ ih₁ ih₂ =>
      cases s with
      | seq s₁ s₂ =>
        cases hs
        obtain ⟨a₁, p₁⟩ := ih₁ rfl
        obtain ⟨a₂, p₂⟩ := ih₂ rfl
        exact ⟨EvalStmt.seq a₁ a₂, fun w hw ↦ (p₂ w hw).trans (p₁ w hw)⟩
      | _ => cases hs
    | ifTrue hb _ ih =>
      cases s with
      | ifThen b₀ s₀ =>
        cases hs
        obtain ⟨a₁, p₁⟩ := ih rfl
        rw [evalBExp_shiftBExp] at hb
        exact ⟨EvalStmt.ifTrue hb a₁, p₁⟩
      | _ => cases hs
    | ifFalse hb =>
      cases s with
      | ifThen b₀ s₀ =>
        cases hs
        rw [evalBExp_shiftBExp] at hb
        exact ⟨EvalStmt.ifFalse hb, fun _ _ ↦ rfl⟩
      | _ => cases hs
    | whileFalse hb =>
      cases s with
      | whileDo b₀ s₀ =>
        cases hs
        rw [evalBExp_shiftBExp] at hb
        exact ⟨EvalStmt.whileFalse hb, fun _ _ ↦ rfl⟩
      | _ => cases hs
    | whileTrue hb _ _ ih₁ ih₂ =>
      cases s with
      | whileDo b₀ s₀ =>
        cases hs
        obtain ⟨a₁, p₁⟩ := ih₁ rfl
        obtain ⟨a₂, p₂⟩ := ih₂ (s := .whileDo b₀ s₀) rfl
        rw [evalBExp_shiftBExp] at hb
        exact ⟨EvalStmt.whileTrue hb a₁ a₂, fun w hw ↦ (p₂ w hw).trans (p₁ w hw)⟩
      | _ => cases hs
  · rintro ⟨hs, hpres⟩
    have hπ : π = State.splice k σ (π.dropVars k) := by
      apply State.ext_get
      intro v
      by_cases hv : v < k
      · rw [State.get_splice_lt hv, hpres v hv]
      · rw [State.get_splice_ge (not_lt.1 hv), State.get_dropVars]
        congr 1; omega
    rw [hπ]
    suffices ∀ {s₀ : Stmt} {τ₁ τ₂ : State}, EvalStmt s₀ τ₁ τ₂ →
        ∀ σ₀ : State, σ₀.dropVars k = τ₁ → EvalStmt (shiftStmt k s₀) σ₀ (State.splice k σ₀ τ₂) from
      this hs σ rfl
    intro s₀ τ₁ τ₂ hev
    induction hev with
    | assign v e τ =>
      intro σ₀ hσ₀
      have hset : State.splice k σ₀ (τ.set v (evalAExp τ e)) =
          σ₀.set (v + k) (evalAExp σ₀ (shiftAExp k e)) := by
        rw [← hσ₀, splice_set, State.splice_dropVars, evalAExp_shiftAExp]
      rw [hset]
      exact EvalStmt.assign (v + k) (shiftAExp k e) σ₀
    | @seq s₁ s₂ σ₁ τ π₁ _ _ ih₁ ih₂ =>
      intro σ₀ hσ₀
      have h2 := ih₂ (State.splice k σ₀ τ) (State.dropVars_splice k σ₀ τ)
      rw [splice_splice] at h2
      exact EvalStmt.seq (ih₁ σ₀ hσ₀) h2
    | @ifTrue b₀ _ _ _ hb _ ih =>
      intro σ₀ hσ₀
      exact EvalStmt.ifTrue (by rw [evalBExp_shiftBExp, hσ₀]; exact hb) (ih σ₀ hσ₀)
    | @ifFalse b₀ _ _ hb =>
      intro σ₀ hσ₀
      rw [← hσ₀, State.splice_dropVars]
      exact EvalStmt.ifFalse (by rw [evalBExp_shiftBExp, hσ₀]; exact hb)
    | @whileFalse b₀ _ _ hb =>
      intro σ₀ hσ₀
      rw [← hσ₀, State.splice_dropVars]
      exact EvalStmt.whileFalse (by rw [evalBExp_shiftBExp, hσ₀]; exact hb)
    | @whileTrue b₀ s₁ σ₁ τ π₁ hb _ _ ih₁ ih₂ =>
      intro σ₀ hσ₀
      have h2 := ih₂ (State.splice k σ₀ τ) (State.dropVars_splice k σ₀ τ)
      rw [splice_splice] at h2
      exact EvalStmt.whileTrue (by rw [evalBExp_shiftBExp, hσ₀]; exact hb) (ih₁ σ₀ hσ₀) h2

private theorem primrec_shiftAExp : Primrec₂ shiftAExp := by
  have hnat : Primrec₂ fun (k n : ℕ) ↦ shiftAExp k (decodeAExp n) := by
    let g : ℕ → List AExp → Option AExp := fun k prev ↦
      let len := prev.length
      let q := (len - 2) / 5
      let r := (len - 2) % 5
      let v1 := prev.getD q.unpair.1 .zero
      let v2 := prev.getD q.unpair.2 .zero
      some <|
        if len = 0 then .zero
        else if len = 1 then .one
        else if r = 0 then .var (q + k)
        else if r = 1 then .add v1 v2
        else if r = 2 then .sub v1 v2
        else if r = 3 then .mul v1 v2
        else .div v1 v2
    have hg : Primrec₂ g := by
      have hlen := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List AExp))
      have hm := Primrec.nat_sub.comp hlen (Primrec.const 2)
      have hq := Primrec.nat_div.comp hm (Primrec.const 5)
      have hr := Primrec.nat_mod.comp hm (Primrec.const 5)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hq)
      have hv1 := (Primrec.list_getD AExp.zero).comp Primrec.snd hq1
      have hv2 := (Primrec.list_getD AExp.zero).comp Primrec.snd hq2
      exact Primrec.option_some.comp <|
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const AExp.zero) <|
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const AExp.one) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
          (primrec_aexp_var.comp (Primrec.nat_add.comp hq Primrec.fst)) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_aexp_add.comp hv1 hv2) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_aexp_sub.comp hv1 hv2) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_aexp_mul.comp hv1 hv2)
          (primrec_aexp_div.comp hv1 hv2)
    refine Primrec.nat_strong_rec _ hg fun k n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    match n with
    | 0 | 1 => simp [decodeAExp, shiftAExp]
    | m + 2 =>
      have hq : m / 5 < m + 2 := by omega
      have h1 : (m / 5).unpair.1 < m + 2 := lt_of_le_of_lt (m / 5).unpair_left_le hq
      have h2 : (m / 5).unpair.2 < m + 2 := lt_of_le_of_lt (m / 5).unpair_right_le hq
      simp only [decodeAExp, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range h1, List.getElem?_range h2, Option.map_some, Option.getD_some]
      have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
      generalize m % 5 = r at hlt
      match r with
      | 0 | 1 | 2 | 3 | 4 => simp [shiftAExp]
      | _ + 5 => omega
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨k, e⟩ ↦ by
    change shiftAExp k (decodeAExp (encodeAExp e)) = shiftAExp k e
    rw [decodeAExp_encodeAExp]

private theorem primrec_shiftBExp : Primrec₂ shiftBExp := by
  have hnat : Primrec₂ fun (k n : ℕ) ↦ shiftBExp k (decodeBExp n) := by
    let g : ℕ → List BExp → Option BExp := fun k prev ↦
      let len := prev.length
      let q := (len - 2) / 4
      let r := (len - 2) % 4
      let bq := prev.getD q .ff
      let b1 := prev.getD q.unpair.1 .ff
      let b2 := prev.getD q.unpair.2 .ff
      let a1 := shiftAExp k (decodeAExp q.unpair.1)
      let a2 := shiftAExp k (decodeAExp q.unpair.2)
      some <|
        if len = 0 then .tt
        else if len = 1 then .ff
        else if r = 0 then .not bq
        else if r = 1 then .and b1 b2
        else if r = 2 then .lt a1 a2
        else .eq a1 a2
    have hg : Primrec₂ g := by
      have hlen := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List BExp))
      have hm := Primrec.nat_sub.comp hlen (Primrec.const 2)
      have hq := Primrec.nat_div.comp hm (Primrec.const 4)
      have hr := Primrec.nat_mod.comp hm (Primrec.const 4)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hq)
      have hbq := (Primrec.list_getD BExp.ff).comp Primrec.snd hq
      have hb1 := (Primrec.list_getD BExp.ff).comp Primrec.snd hq1
      have hb2 := (Primrec.list_getD BExp.ff).comp Primrec.snd hq2
      have ha1 := primrec_shiftAExp.comp Primrec.fst ((Primrec.ofNat (α := AExp)).comp hq1)
      have ha2 := primrec_shiftAExp.comp Primrec.fst ((Primrec.ofNat (α := AExp)).comp hq2)
      exact Primrec.option_some.comp <|
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const BExp.tt) <|
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const BExp.ff) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_bexp_not.comp hbq) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_bexp_and.comp hb1 hb2) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_bexp_lt.comp ha1 ha2)
          (primrec_bexp_eq.comp ha1 ha2)
    refine Primrec.nat_strong_rec _ hg fun k n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    match n with
    | 0 | 1 => simp [decodeBExp, shiftBExp]
    | m + 2 =>
      have hq : m / 4 < m + 2 := by omega
      have h1 : (m / 4).unpair.1 < m + 2 := lt_of_le_of_lt (m / 4).unpair_left_le hq
      have h2 : (m / 4).unpair.2 < m + 2 := lt_of_le_of_lt (m / 4).unpair_right_le hq
      simp only [decodeBExp, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hq, List.getElem?_range h1, List.getElem?_range h2, Option.map_some,
        Option.getD_some]
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      generalize m % 4 = r at hlt
      match r with
      | 0 | 1 | 2 | 3 => simp [shiftBExp]
      | _ + 4 => omega
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨k, b⟩ ↦ by
    change shiftBExp k (decodeBExp (encodeBExp b)) = shiftBExp k b
    rw [decodeBExp_encodeBExp]

/-- Primitive recursiveness of `shiftStmt`. -/
theorem primrec_shiftStmt : Primrec₂ shiftStmt := by
  have hnat : Primrec₂ fun (k n : ℕ) ↦ shiftStmt k (decodeStmt n) := by
    let g : ℕ → List Stmt → Option Stmt := fun k prev ↦
      let q := prev.length / 4
      let r := prev.length % 4
      let s1 := prev.getD q.unpair.1 Stmt.noop
      let s2 := prev.getD q.unpair.2 Stmt.noop
      let b1 := shiftBExp k (decodeBExp q.unpair.1)
      some <|
        if r = 0 then .assign (q.unpair.1 + k) (shiftAExp k (decodeAExp q.unpair.2))
        else if r = 1 then .seq s1 s2
        else if r = 2 then .ifThen b1 s2
        else .whileDo b1 s2
    have hg : Primrec₂ g := by
      have hlen := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List Stmt))
      have hq := Primrec.nat_div.comp hlen (Primrec.const 4)
      have hr := Primrec.nat_mod.comp hlen (Primrec.const 4)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hq)
      have hs1 := (Primrec.list_getD Stmt.noop).comp Primrec.snd hq1
      have hs2 := (Primrec.list_getD Stmt.noop).comp Primrec.snd hq2
      have ha2 := primrec_shiftAExp.comp Primrec.fst ((Primrec.ofNat (α := AExp)).comp hq2)
      have hb1 := primrec_shiftBExp.comp Primrec.fst ((Primrec.ofNat (α := BExp)).comp hq1)
      exact Primrec.option_some.comp <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
          (primrec_stmt_assign.comp (Primrec.nat_add.comp hq1 Primrec.fst) ha2) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stmt_seq.comp hs1 hs2) <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stmt_ifThen.comp hb1 hs2)
          (primrec_stmt_whileDo.comp hb1 hs2)
    refine Primrec.nat_strong_rec _ hg fun k n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    symm
    conv_lhs => rw [decodeStmt]
    split
    · next h0 => simp [h0, shiftStmt]
    · next h1 =>
      have hq : n / 4 < n := by omega
      have hlt1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (n / 4).unpair_left_le hq
      have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
      simp [h1, shiftStmt, List.getD_eq_getElem?_getD, List.getElem?_range hlt1,
        List.getElem?_range hlt2]
    · next h2 =>
      have hq : n / 4 < n := by omega
      have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
      simp [h2, shiftStmt, List.getD_eq_getElem?_getD, List.getElem?_range hlt2]
    · next r h3 =>
      have h3' : n % 4 = 3 := by omega
      have hq : n / 4 < n := by omega
      have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
      simp [h3', shiftStmt, List.getD_eq_getElem?_getD, List.getElem?_range hlt2]
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨k, s⟩ ↦ by
    change shiftStmt k (decodeStmt (encodeStmt s)) = shiftStmt k s
    rw [decodeStmt_encodeStmt]

/-! ### IMP gadgets for Cantor pairing and unpairing -/

/-- `IMP` statement computing `outVar := Nat.pair aVar bVar`
(for distinct `outVar ≠ aVar, bVar`). -/
def stmtPair (aVar bVar outVar : ℕ) : Stmt :=
  .seq
    (.assign outVar (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)))
    (.ifThen (.lt (.var aVar) (.var bVar))
      (.assign outVar (.add (.mul (.var bVar) (.var bVar)) (.var aVar))))

/-- Correctness of `stmtPair`. -/
theorem evalStmt_stmtPair {aVar bVar outVar : ℕ} (ha : outVar ≠ aVar) (hb : outVar ≠ bVar)
    {σ : State} {a b : ℕ} (hσa : σ.get aVar = a) (hσb : σ.get bVar = b) :
    EvalStmt (stmtPair aVar bVar outVar) σ (σ.set outVar (Nat.pair a b : ℤ)) := by
  have h1 : EvalStmt
      (.assign outVar (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)))
      σ (σ.set outVar ((a * a + a + b : ℕ) : ℤ)) := by
    have he : evalAExp σ (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)) =
        ((a * a + a + b : ℕ) : ℤ) := by
      simp [evalAExp, hσa, hσb]
    rw [← he]
    exact EvalStmt.assign _ _ σ
  set τ := σ.set outVar ((a * a + a + b : ℕ) : ℤ)
  have hτa : τ.get aVar = a := by rw [State.get_set_ne σ ha.symm, hσa]
  have hτb : τ.get bVar = b := by rw [State.get_set_ne σ hb.symm, hσb]
  by_cases hlt : a < b
  · have hb_true : evalBExp τ (.lt (.var aVar) (.var bVar)) = true := by
      simp [evalBExp, evalAExp, hτa, hτb, hlt]
    have h2 : EvalStmt (.assign outVar (.add (.mul (.var bVar) (.var bVar)) (.var aVar)))
        τ (σ.set outVar (Nat.pair a b : ℤ)) := by
      have he : evalAExp τ (.add (.mul (.var bVar) (.var bVar)) (.var aVar)) =
          (Nat.pair a b : ℤ) := by
        simp [evalAExp, hτa, hτb, Nat.pair, hlt]
      rw [← State.set_set_same σ outVar ((a * a + a + b : ℕ) : ℤ), ← he]
      exact EvalStmt.assign _ _ τ
    exact EvalStmt.seq h1 (EvalStmt.ifTrue hb_true h2)
  · have hb_false : evalBExp τ (.lt (.var aVar) (.var bVar)) = false := by
      simp [evalBExp, evalAExp, hτa, hτb, hlt]
    have hEq : τ = σ.set outVar (Nat.pair a b : ℤ) := by
      simp [τ, Nat.pair, hlt]
    rw [← hEq]
    exact EvalStmt.seq h1 (EvalStmt.ifFalse hb_false)

/-- `IMP` statement computing `(lVar, rVar) := Nat.unpair inVar` using scratch `sVar`. -/
def stmtUnpair (inVar lVar rVar sVar : ℕ) : Stmt :=
  let rem := AExp.sub (.var inVar) (.mul (.var sVar) (.var sVar))
  .seq (.assign sVar .zero) <|
  .seq (.whileDo
      (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one))
      (.assign sVar (.add (.var sVar) .one))) <|
  .seq (.assign lVar (.var sVar)) <|
  .seq (.assign rVar (.sub rem (.var sVar))) <|
  .ifThen (.lt rem (.var sVar))
    (.seq (.assign lVar rem) (.assign rVar (.var sVar)))

private theorem evalStmt_sqrtLoop {inVar sVar : ℕ} (his : sVar ≠ inVar)
    {σ : State} {n : ℕ} (hσ : σ.get inVar = n) {k : ℕ} (hk : k ≤ Nat.sqrt n) :
    EvalStmt
      (.whileDo
        (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one))
        (.assign sVar (.add (.var sVar) .one)))
      (σ.set sVar (k : ℤ))
      (σ.set sVar (Nat.sqrt n : ℤ)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkEq : k = Nat.sqrt n := by omega
    subst hkEq
    apply EvalStmt.whileFalse
    have hgt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa [sq] using Nat.lt_succ_sqrt' n
    have hgetIn : (σ.set sVar (Nat.sqrt n : ℤ)).get inVar = n := by
      rw [State.get_set_ne σ his.symm, hσ]
    simp only [evalBExp, evalAExp, State.get_set_self, hgetIn, decide_eq_false_iff_not, not_lt]
    exact_mod_cast (show n + 1 ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) by omega)
  | succ d ih =>
    have hlt : k + 1 ≤ Nat.sqrt n := by omega
    have hsq : (k + 1) * (k + 1) ≤ n := Nat.le_sqrt.1 hlt
    have hgetIn : (σ.set sVar (k : ℤ)).get inVar = n := by
      rw [State.get_set_ne σ his.symm, hσ]
    have hb : evalBExp (σ.set sVar (k : ℤ))
        (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one)) =
        true := by
      simp only [evalBExp, evalAExp, State.get_set_self, hgetIn, decide_eq_true_eq]
      exact_mod_cast (show (k + 1) * (k + 1) < n + 1 by omega)
    have hstep : EvalStmt (.assign sVar (.add (.var sVar) .one))
        (σ.set sVar (k : ℤ)) (σ.set sVar ((k + 1 : ℕ) : ℤ)) := by
      simpa [evalAExp] using EvalStmt.assign sVar (.add (.var sVar) .one) (σ.set sVar (k : ℤ))
    exact EvalStmt.whileTrue hb hstep (ih hlt (by omega))

/-- Correctness of `stmtUnpair`. -/
theorem evalStmt_stmtUnpair {inVar lVar rVar sVar : ℕ}
    (hil : lVar ≠ inVar) (hir : rVar ≠ inVar) (his : sVar ≠ inVar)
    (hls : sVar ≠ lVar) (hrs : sVar ≠ rVar)
    {σ : State} {n : ℕ} (hσ : σ.get inVar = n) :
    EvalStmt (stmtUnpair inVar lVar rVar sVar) σ
      (((σ.set sVar (Nat.sqrt n : ℤ)).set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ)) := by
  set s := Nat.sqrt n
  set σs := σ.set sVar (s : ℤ)
  have h1 : EvalStmt (.assign sVar .zero) σ (σ.set sVar (0 : ℕ)) := by
    simpa [evalAExp] using EvalStmt.assign sVar .zero σ
  have h2 := evalStmt_sqrtLoop his hσ (Nat.zero_le s)
  have hs_sq : s * s ≤ n := Nat.sqrt_le n
  have hσs_in : σs.get inVar = n := by rw [State.get_set_ne σ his.symm, hσ]
  have hσs_s : σs.get sVar = s := State.get_set_self σ sVar _
  set σl := σs.set lVar (s : ℤ)
  have h3 : EvalStmt (.assign lVar (.var sVar)) σs σl := by
    simpa [evalAExp, hσs_s] using EvalStmt.assign lVar (.var sVar) σs
  have hσl_in : σl.get inVar = n := by rw [State.get_set_ne σs hil.symm, hσs_in]
  have hσl_s : σl.get sVar = s := by rw [State.get_set_ne σs hls, hσs_s]
  set σr := σl.set rVar (((n : ℤ) - (s : ℤ) * (s : ℤ)) - (s : ℤ))
  have h4 : EvalStmt (.assign rVar (.sub (.sub (.var inVar) (.mul (.var sVar) (.var sVar)))
      (.var sVar))) σl σr := by
    simpa [evalAExp, hσl_in, hσl_s] using
      EvalStmt.assign rVar (.sub (.sub (.var inVar) (.mul (.var sVar) (.var sVar))) (.var sVar)) σl
  have hσr_in : σr.get inVar = n := by rw [State.get_set_ne σl hir.symm, hσl_in]
  have hσr_s : σr.get sVar = s := by rw [State.get_set_ne σl hrs, hσl_s]
  have hrem_val : evalAExp σr (.sub (.var inVar) (.mul (.var sVar) (.var sVar))) =
      ((n - s * s : ℕ) : ℤ) := by
    simp only [evalAExp, hσr_in, hσr_s]; omega
  refine EvalStmt.seq h1 (EvalStmt.seq h2 (EvalStmt.seq h3 (EvalStmt.seq h4 ?_)))
  by_cases hlt : n - s * s < s
  · have hb : evalBExp σr (.lt (.sub (.var inVar) (.mul (.var sVar) (.var sVar))) (.var sVar)) =
        true := by
      simp only [evalBExp, hrem_val, decide_eq_true_eq]
      change ((n - s * s : ℕ) : ℤ) < σr.get sVar
      rw [hσr_s]; exact_mod_cast hlt
    have hu : n.unpair = (n - s * s, s) := by simp [Nat.unpair, s, hlt]
    set σl' := σr.set lVar ((n - s * s : ℕ) : ℤ)
    have ha1 :
        EvalStmt (.assign lVar (.sub (.var inVar) (.mul (.var sVar) (.var sVar)))) σr σl' := by
      simpa [σl', hrem_val] using
        EvalStmt.assign lVar (.sub (.var inVar) (.mul (.var sVar) (.var sVar))) σr
    have hσl'_s : σl'.get sVar = s := by rw [State.get_set_ne σr hls, hσr_s]
    have ha2 : EvalStmt (.assign rVar (.var sVar)) σl'
        ((σs.set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ)) := by
      have hEq : σl'.set rVar (evalAExp σl' (.var sVar)) =
          (σs.set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ) := by
        rw [evalAExp, hσl'_s, hu]
        apply State.ext_get; intro v
        by_cases hv : v = rVar
        · subst hv; simp
        · rw [State.get_set_ne _ hv, State.get_set_ne _ hv]
          by_cases hv2 : v = lVar
          · subst hv2; simp [σl']
          · simp [σl', σr, σl, State.get_set_ne _ hv, State.get_set_ne _ hv2]
      rw [← hEq]; exact EvalStmt.assign _ _ σl'
    exact EvalStmt.ifTrue hb (EvalStmt.seq ha1 ha2)
  · have hb : evalBExp σr (.lt (.sub (.var inVar) (.mul (.var sVar) (.var sVar))) (.var sVar)) =
        false := by
      simp only [evalBExp, hrem_val, decide_eq_false_iff_not, not_lt]
      change σr.get sVar ≤ ((n - s * s : ℕ) : ℤ)
      rw [hσr_s]; exact_mod_cast not_lt.1 hlt
    have hu : n.unpair = (s, n - s * s - s) := by simp [Nat.unpair, s, hlt]
    have hEq : σr = (σs.set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ) := by
      rw [hu]
      apply State.ext_get; intro v
      by_cases hv : v = rVar
      · subst hv; simp only [σr, State.get_set_self]; omega
      · simp [σr, σl, State.get_set_ne _ hv]
    rw [← hEq]
    exact EvalStmt.ifFalse hb

end Cslib.Languages.Imp
