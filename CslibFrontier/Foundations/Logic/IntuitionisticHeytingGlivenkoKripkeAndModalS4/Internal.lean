/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Shared Internal Abstractions for IPC, Kripke FMP, and Modal `S4`

Cross-submodule helpers privately imported by sibling modules under
`CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4`:

1. Generic Hilbert deduction, single-hypothesis weakening, and hypothetical syllogism
   (`hilbert_deduct_of_elim`, `hilbert_weaken_cons`, `hilbert_imp_trans`);
2. Finite maximal-subset extension (`exists_maximal_subset`) and generic FMP root-gluing
   disjunction transfer (`disjunction_property_of_fmp`);
3. Generic Kripke-clause validity of the intuitionistic Hilbert axiom schemes
   (`kripke_forces_ipc_axioms`);
4. Duplicate-free variable list membership and compressed bitmask preorder encoding
   (`mem_foldr_insertUnique`, `exists_preorder_masks`);
5. Root-gluing embeddings, relation, and valuation (`glueEmb₁`, `glueEmb₂`, `glueRawRel`,
   `glueRawVal`, and branch/preorder lemmas).
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke.Internal

open Cslib.Logic.PL

/-! ### 1. Generic Hilbert deduction -/

/-- Generic Hilbert deduction theorem from context-polymorphic elimination, modus ponens,
and the combinators `K` and `S`. -/
theorem hilbert_deduct_of_elim {α : Type*} {imp : α → α → α} {Prov : List α → α → Prop}
    (hax : ∀ {Γ φ}, φ ∈ Γ → Prov Γ φ)
    (hmp : ∀ {Γ φ ψ}, Prov Γ (imp φ ψ) → Prov Γ φ → Prov Γ ψ)
    (hK : ∀ {Γ φ ψ}, Prov Γ (imp φ (imp ψ φ)))
    (hS : ∀ {Γ φ ψ χ}, Prov Γ (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ))))
    (helim : ∀ {Γ} {P : α → Prop}, (∀ {θ}, θ ∈ Γ → P θ) →
      (∀ {a b}, P (imp a b) → P a → P b) → (∀ {θ}, (∀ Δ, Prov Δ θ) → P θ) →
      ∀ {χ}, Prov Γ χ → P χ)
    (Γ : List α) (φ ψ : α) : Prov (φ :: Γ) ψ ↔ Prov Γ (imp φ ψ) := by
  constructor
  · exact helim (P := fun χ => Prov Γ (imp φ χ))
      (fun {θ} hm => by
        rw [List.mem_cons] at hm
        rcases hm with rfl | hmem
        · exact hmp (hmp (hS (φ := θ) (ψ := imp θ θ) (χ := θ)) (hK (φ := θ) (ψ := imp θ θ)))
            (hK (φ := θ) (ψ := θ))
        · exact hmp hK (hax hmem))
      (fun ih₁ ih₂ => hmp (hmp hS ih₁) ih₂)
      (fun h0 => hmp hK (h0 Γ))
  · intro h
    have hw : Prov (φ :: Γ) (imp φ ψ) :=
      helim (P := fun χ => Prov (φ :: Γ) χ)
        (fun hm => hax (List.mem_cons_of_mem φ hm)) hmp (fun h0 => h0 _) h
    exact hmp hw (hax List.mem_cons_self)

/-- Generic single-hypothesis context weakening from arbitrary-context weakening. -/
theorem hilbert_weaken_cons {α : Type*} {P : List α → Prop}
    (hweaken : ∀ {Γ Δ : List α}, (∀ θ ∈ Γ, θ ∈ Δ) → P Γ → P Δ)
    {Γ : List α} {a : α} (h : P Γ) : P (a :: Γ) :=
  hweaken (fun _ hm => List.mem_cons_of_mem a hm) h

/-- Generic hypothetical syllogism from deduction, assumption, modus ponens, and weakening. -/
theorem hilbert_imp_trans {α : Type*} {imp : α → α → α} {Prov : List α → α → Prop}
    (hded : ∀ Γ φ ψ, Prov (φ :: Γ) ψ ↔ Prov Γ (imp φ ψ))
    (hax : ∀ {Γ φ}, φ ∈ Γ → Prov Γ φ)
    (hmp : ∀ {Γ φ ψ}, Prov Γ (imp φ ψ) → Prov Γ φ → Prov Γ ψ)
    (hweaken : ∀ {Γ Δ : List α} {ψ : α}, (∀ θ ∈ Γ, θ ∈ Δ) → Prov Γ ψ → Prov Δ ψ)
    {Γ : List α} {φ ψ χ : α} (h₁ : Prov Γ (imp φ ψ)) (h₂ : Prov Γ (imp ψ χ)) :
    Prov Γ (imp φ χ) :=
  (hded Γ φ χ).mp
    (hmp (hilbert_weaken_cons hweaken h₂)
      (hmp (hilbert_weaken_cons hweaken h₁) (hax List.mem_cons_self)))

/-! ### 2. Finite maximal-subset extension and FMP disjunction transfer -/

/-- Every finite subset `Δ₀ ⊆ S` satisfying `P` extends to a `⊆`-maximal subset `Δ ⊆ S`
satisfying `P`. -/
theorem exists_maximal_subset {α : Type*} [DecidableEq α] {S Δ₀ : Finset α}
    {P : Finset α → Prop} (hΔ₀S : Δ₀ ⊆ S) (hP₀ : P Δ₀) :
    ∃ Δ : Finset α, Δ ⊆ S ∧ Δ₀ ⊆ Δ ∧ P Δ ∧ ∀ θ ∈ S, θ ∉ Δ → ¬ P (insert θ Δ) := by
  classical
  let F := S.powerset.filter fun Δ => Δ₀ ⊆ Δ ∧ P Δ
  have hmem₀ : Δ₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ₀S, le_rfl, hP₀⟩
  obtain ⟨Δ, hΔF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨Δ₀, hmem₀⟩
  rcases Finset.mem_filter.mp hΔF with ⟨hΔS, hΔ₀Δ, hPΔ⟩
  refine ⟨Δ, Finset.mem_powerset.mp hΔS, hΔ₀Δ, hPΔ, fun θ hθS hθΔ hP' => ?_⟩
  have hle := hmax (insert θ Δ) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hθS (Finset.mem_powerset.mp hΔS)),
      hΔ₀Δ.trans (Finset.subset_insert θ Δ), hP'⟩)
  rw [Finset.card_insert_of_notMem hθΔ] at hle
  omega

/-- Generic semantic disjunction-property transfer from finite-model completeness and a
root-gluing contradiction hypothesis. -/
theorem disjunction_property_of_fmp {α : Type*} {Model : ℕ → Type*}
    {Prov : α → Prop} {Bound : α → ℕ → Prop}
    {forces : ∀ {m}, Model m → Fin m → α → Bool}
    (hfmp : ∀ χ, (∀ m, Bound χ m → ∀ (M : Model m) (w : Fin m), forces M w χ = true) → Prov χ)
    {φ ψ : α}
    (hglue : ∀ {m₁ m₂} (M₁ : Model m₁) (M₂ : Model m₂) (w₁ : Fin m₁) (w₂ : Fin m₂),
      forces M₁ w₁ φ = true ∨ forces M₂ w₂ ψ = true) :
    Prov φ ∨ Prov ψ := by
  by_contra hnor
  push Not at hnor
  have hcnt : ∀ {χ}, ¬ Prov χ → ∃ (m : ℕ) (M : Model m) (w : Fin m), forces M w χ = false := by
    intro χ hnot
    have hall : ¬ ∀ m, Bound χ m → ∀ (M : Model m) (w : Fin m), forces M w χ = true :=
      fun h => hnot (hfmp χ h)
    push Not at hall
    rcases hall with ⟨m, _, M, w, hne⟩
    exact ⟨m, M, w, Bool.eq_false_iff.mpr hne⟩
  obtain ⟨m₁, M₁, w₁, hφf⟩ := hcnt hnor.left
  obtain ⟨m₂, M₂, w₂, hψf⟩ := hcnt hnor.right
  rcases hglue M₁ M₂ w₁ w₂ with h1 | h2
  · exact Bool.noConfusion (hφf.symm.trans h1)
  · exact Bool.noConfusion (hψf.symm.trans h2)

/-! ### 3. Generic Kripke-clause soundness of intuitionistic axioms -/

/-- Any finite preorder equipped with a monotone Kripke-style forcing function `F` validates all
nine intuitionistic Hilbert axiom schemes at every world. -/
theorem kripke_forces_ipc_axioms {m : ℕ} (acc : Fin m → Fin m → Bool)
    (hrefl : ∀ w : Fin m, acc w w = true)
    (htrans : ∀ u v w : Fin m, acc u v = true → acc v w = true → acc u w = true)
    (F : Fin m → Proposition ℕ → Bool)
    (hmono : ∀ u v ψ, acc u v = true → F u ψ = true → F v ψ = true)
    (hfalsum : ∀ w, F w .falsum = false)
    (hand : ∀ w a b, F w (.and a b) = (F w a && F w b))
    (hor : ∀ w a b, F w (.or a b) = (F w a || F w b))
    (himp : ∀ w a b, F w (.imp a b) = true ↔
      ∀ v : Fin m, acc w v = true → F v a = true → F v b = true) :
    (∀ u a b, F u (.imp a (.imp b a)) = true) ∧
    (∀ u a b c, F u (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))) = true) ∧
    (∀ u a b, F u (.imp (.and a b) a) = true) ∧
    (∀ u a b, F u (.imp (.and a b) b) = true) ∧
    (∀ u a b, F u (.imp a (.imp b (.and a b))) = true) ∧
    (∀ u a b, F u (.imp a (.or a b)) = true) ∧
    (∀ u a b, F u (.imp b (.or a b)) = true) ∧
    (∀ u a b c, F u (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c))) = true) ∧
    (∀ u a, F u (.imp .falsum a) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u a b
    simp only [himp]
    exact fun v₁ _ ha v₂ hv₂ _ => hmono v₁ v₂ a hv₂ ha
  · intro u a b c
    simp only [himp]
    intro v₁ _ h1 v₂ hv12 h2 v₃ hv23 ha
    exact h1 v₃ (htrans v₁ v₂ v₃ hv12 hv23) ha v₃ (hrefl v₃) (h2 v₃ hv23 ha)
  · intro u a b
    simp only [himp, hand, Bool.and_eq_true]
    exact fun _ _ h => h.left
  · intro u a b
    simp only [himp, hand, Bool.and_eq_true]
    exact fun _ _ h => h.right
  · intro u a b
    simp only [himp, hand, Bool.and_eq_true]
    exact fun v₁ _ ha v₂ hv₂ hb => ⟨hmono v₁ v₂ a hv₂ ha, hb⟩
  · intro u a b
    simp only [himp, hor, Bool.or_eq_true]
    exact fun _ _ ha => Or.inl ha
  · intro u a b
    simp only [himp, hor, Bool.or_eq_true]
    exact fun _ _ hb => Or.inr hb
  · intro u a b c
    simp only [himp, hor, Bool.or_eq_true]
    intro v₁ _ hac v₂ hv12 hbc v₃ hv23 horab
    exact horab.elim (hac v₃ (htrans v₁ v₂ v₃ hv12 hv23)) (hbc v₃ hv23)
  · intro u a
    simp only [himp, hfalsum]
    intro _ _ h
    cases h

/-! ### 4. Duplicate-free variable lists and compressed bitmask encoding -/

/-- Membership characterization for duplicate-free list merging via `foldr`. -/
theorem mem_foldr_insertUnique (xs ys : List ℕ) (z : ℕ) :
    z ∈ xs.foldr (fun x acc => if acc.contains x then acc else x :: acc) ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split_ifs with hc
    · have ha : a ∈ t ∨ a ∈ ys := (ih a).mp (List.contains_iff_mem.mp hc)
      rw [ih]
      grind
    · rw [List.mem_cons, ih]
      tauto

private theorem exists_bitmask_fin {N : ℕ} (g : Fin N → Bool) :
    ∃ m : ℕ, m < 2 ^ N ∧ ∀ t : Fin N, m.testBit t.val = g t := by
  induction N with
  | zero => exact ⟨0, by omega, fun t => Fin.elim0 t⟩
  | succ r ih =>
    obtain ⟨m, hm, hbits⟩ := ih (fun t : Fin r => g t.succ)
    have h0 : (g 0).toNat ≤ 1 := by cases g 0 <;> decide
    have hlt : 2 * m + (g 0).toNat < 2 ^ (r + 1) := by
      rw [Nat.pow_succ]
      omega
    refine ⟨2 * m + (g 0).toNat, hlt, Fin.cases ?_ fun i => ?_⟩
    · cases g 0 <;> simp [Nat.testBit_zero]
    · rw [Fin.val_succ, Nat.testBit_succ, show (2 * m + (g 0).toNat) / 2 = m by omega]
      exact hbits i

private theorem exists_bitmask_fin_grid {n k : ℕ} (f : Fin n → Fin k → Bool) :
    ∃ mask : Fin (2 ^ (n * k)),
      ∀ (i : Fin n) (j : Fin k), mask.val.testBit (i.val * k + j.val) = f i j := by
  let g : Fin (n * k) → Bool := fun idx =>
    if hk : k = 0 then false
    else f ⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n k))⟩
           ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩
  obtain ⟨m, hm, hbits⟩ := exists_bitmask_fin g
  refine ⟨⟨m, hm⟩, fun i j => ?_⟩
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hlt : i.val * k + j.val < n * k := by
    have hstep : i.val * k + j.val < (i.val + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact hstep.trans_le (Nat.mul_le_mul_right k i.isLt)
  have hbit := hbits ⟨i.val * k + j.val, hlt⟩
  simp only [g, hk, ↓reduceDIte] at hbit
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt j.isLt,
      Nat.add_zero]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  convert hbit using 2
  · exact Fin.ext hdiv.symm
  · exact Fin.ext hmod.symm

/-- Encodes a finite preorder relation `rel` and valuation `val` (compressed to variables in `vars`)
into `Nat.testBit` masks matching `ipcDecideBool` and `s4DecideBool`. -/
theorem exists_preorder_masks {n : ℕ} (rel : Fin n → Fin n → Bool)
    (val : Fin n → ℕ → Bool) (vars : List ℕ)
    (hrefl : ∀ w : Fin n, rel w w = true)
    (htrans : ∀ u v w : Fin n, rel u v = true → rel v w = true → rel u w = true) :
    ∃ (relMask : Fin (2 ^ (n * n))) (valMask : Fin (2 ^ (n * vars.length))),
      (fun u v : Fin n => relMask.val.testBit (u.val * n + v.val)) = rel ∧
      (∀ w : Fin n, relMask.val.testBit (w.val * n + w.val) = true) ∧
      (∀ u v w : Fin n, relMask.val.testBit (u.val * n + v.val) = true →
        relMask.val.testBit (v.val * n + w.val) = true →
        relMask.val.testBit (u.val * n + w.val) = true) ∧
      (∀ (u : Fin n) (j : Fin vars.length),
        valMask.val.testBit (u.val * vars.length + j.val) = val u (vars.getD j.val 0)) ∧
      (∀ (u : Fin n) (p : ℕ), p ∈ vars →
        (match vars.findIdx? (· == p) with
         | some j => valMask.val.testBit (u.val * vars.length + j)
         | none => false) = val u p) := by
  obtain ⟨relMask, hrel⟩ := exists_bitmask_fin_grid rel
  obtain ⟨valMask, hval⟩ := exists_bitmask_fin_grid
    (fun (u : Fin n) (j : Fin vars.length) => val u (vars.getD j.val 0))
  refine ⟨relMask, valMask, funext fun u => funext fun v => hrel u v,
    fun w => (hrel w w).trans (hrefl w),
    fun u v w huv hvw => (hrel u w).trans (htrans u v w ((hrel u v).symm.trans huv)
      ((hrel v w).symm.trans hvw)),
    hval, fun u p hp => ?_⟩
  have his : (vars.findIdx? (· == p)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨p, hp, beq_self_eq_true p⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp his
  rcases List.findIdx?_eq_some_iff_getElem.mp hj with ⟨hjlt, hbeq, _⟩
  rw [hj]
  have hget : vars.getD j 0 = p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
    exact beq_iff_eq.mp hbeq
  simpa only [hget] using hval u ⟨j, hjlt⟩

/-! ### 5. Root-gluing infrastructure -/

section Glue

variable {m₁ m₂ : ℕ}

/-- Left-branch embedding `Fin m₁ ↪ Fin (1 + m₁ + m₂)` shifting past the root `0`. -/
@[expose] def glueEmb₁ (x : Fin m₁) : Fin (1 + m₁ + m₂) :=
  ⟨1 + x.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.isLt 1) (Nat.le_add_right _ m₂)⟩

/-- Right-branch embedding `Fin m₂ ↪ Fin (1 + m₁ + m₂)` shifting past `1 + m₁`. -/
@[expose] def glueEmb₂ (y : Fin m₂) : Fin (1 + m₁ + m₂) :=
  ⟨1 + m₁ + y.val, Nat.add_lt_add_left y.isLt (1 + m₁)⟩

private def glueSplit (u : Fin (1 + m₁ + m₂)) : Option (Fin m₁ ⊕ Fin m₂) :=
  if h0 : u.val = 0 then none
  else if h1 : u.val < 1 + m₁ then some (.inl ⟨u.val - 1, by omega⟩)
  else some (.inr ⟨u.val - (1 + m₁), by omega⟩)

private def glueUnsplit : Option (Fin m₁ ⊕ Fin m₂) → Fin (1 + m₁ + m₂)
  | none => ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩
  | some (.inl x) => glueEmb₁ x
  | some (.inr y) => glueEmb₂ y

private theorem glueUnsplit_glueSplit (u : Fin (1 + m₁ + m₂)) :
    glueUnsplit (glueSplit u) = u := by
  apply Fin.ext
  unfold glueSplit
  split_ifs <;> dsimp only [glueUnsplit, glueEmb₁, glueEmb₂] <;> omega

@[local simp] private theorem glueSplit_emb₁ (x : Fin m₁) :
    glueSplit (glueEmb₁ (m₂ := m₂) x) = some (.inl x) := by
  simp [glueSplit, glueEmb₁]

@[local simp] private theorem glueSplit_emb₂ (y : Fin m₂) :
    glueSplit (glueEmb₂ (m₁ := m₁) y) = some (.inr y) := by
  simp [glueSplit, glueEmb₂]

private def glueOptRel (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool) :
    Option (Fin m₁ ⊕ Fin m₂) → Option (Fin m₁ ⊕ Fin m₂) → Bool
  | none, _ => true
  | some (.inl x), some (.inl y) => r₁ x y
  | some (.inr x), some (.inr y) => r₂ x y
  | _, _ => false

private def glueOptVal (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) :
    Option (Fin m₁ ⊕ Fin m₂) → ℕ → Bool
  | none, _ => false
  | some (.inl x), p => v₁ x p
  | some (.inr y), p => v₂ y p

/-- Glued accessibility relation placing world `0` below all worlds and keeping the two branches
disjoint. -/
def glueRawRel (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool)
    (u v : Fin (1 + m₁ + m₂)) : Bool :=
  glueOptRel r₁ r₂ (glueSplit u) (glueSplit v)

/-- Glued valuation assigning `false` at root `0` and delegating on each branch. -/
def glueRawVal (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool)
    (u : Fin (1 + m₁ + m₂)) (p : ℕ) : Bool :=
  glueOptVal v₁ v₂ (glueSplit u) p

/-- Root `0` sees every world under `glueRawRel`. -/
theorem glueRawRel_zero (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool)
    (w : Fin (1 + m₁ + m₂)) :
    glueRawRel r₁ r₂ ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ w = true := by
  simp [glueRawRel, glueOptRel, glueSplit]

/-- Root `0` falsifies every atom under `glueRawVal`. -/
theorem glueRawVal_zero (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) (p : ℕ) :
    glueRawVal v₁ v₂ ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ p = false := by
  simp [glueRawVal, glueOptVal, glueSplit]

/-- Left-branch p-morphism properties for `glueEmb₁`. -/
theorem glueRaw_branch1 (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool)
    (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) :
    (∀ (x : Fin m₁) (p : ℕ), glueRawVal v₁ v₂ (glueEmb₁ x) p = v₁ x p) ∧
    (∀ (x y : Fin m₁), glueRawRel r₁ r₂ (glueEmb₁ x) (glueEmb₁ y) = r₁ x y) ∧
    (∀ (x : Fin m₁) (v : Fin (1 + m₁ + m₂)),
      glueRawRel r₁ r₂ (glueEmb₁ x) v = true →
      ∃ y : Fin m₁, v = glueEmb₁ y ∧ r₁ x y = true) :=
  ⟨fun x p => by simp [glueRawVal, glueOptVal], fun x y => by simp [glueRawRel, glueOptRel],
   fun x v hxv => by
    have hback : ∀ {b}, glueOptRel r₁ r₂ (some (.inl x)) b = true →
        ∃ y, b = some (.inl y) ∧ r₁ x y = true
      | some (.inl y), h => ⟨y, rfl, h⟩
    simp only [glueRawRel, glueSplit_emb₁] at hxv
    rcases hback hxv with ⟨y, hv, hr⟩
    refine ⟨y, ?_, hr⟩
    rw [← glueUnsplit_glueSplit v, hv]
    rfl⟩

/-- Right-branch p-morphism properties for `glueEmb₂`. -/
theorem glueRaw_branch2 (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool)
    (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) :
    (∀ (y : Fin m₂) (p : ℕ), glueRawVal v₁ v₂ (glueEmb₂ y) p = v₂ y p) ∧
    (∀ (y z : Fin m₂), glueRawRel r₁ r₂ (glueEmb₂ y) (glueEmb₂ z) = r₂ y z) ∧
    (∀ (y : Fin m₂) (v : Fin (1 + m₁ + m₂)),
      glueRawRel r₁ r₂ (glueEmb₂ y) v = true →
      ∃ z : Fin m₂, v = glueEmb₂ z ∧ r₂ y z = true) :=
  ⟨fun y p => by simp [glueRawVal, glueOptVal], fun y z => by simp [glueRawRel, glueOptRel],
   fun y v hyv => by
    have hback : ∀ {b}, glueOptRel r₁ r₂ (some (.inr y)) b = true →
        ∃ z, b = some (.inr z) ∧ r₂ y z = true
      | some (.inr z), h => ⟨z, rfl, h⟩
    simp only [glueRawRel, glueSplit_emb₂] at hyv
    rcases hback hyv with ⟨z, hv, hr⟩
    refine ⟨z, ?_, hr⟩
    rw [← glueUnsplit_glueSplit v, hv]
    rfl⟩

/-- Reflexivity of `glueRawRel`. -/
theorem glueRaw_refl {r₁ : Fin m₁ → Fin m₁ → Bool} {r₂ : Fin m₂ → Fin m₂ → Bool}
    (h₁ : ∀ w, r₁ w w = true) (h₂ : ∀ w, r₂ w w = true) (u : Fin (1 + m₁ + m₂)) :
    glueRawRel r₁ r₂ u u = true := by
  have go : ∀ a, glueOptRel r₁ r₂ a a = true
    | none => rfl
    | some (.inl x) => h₁ x
    | some (.inr y) => h₂ y
  exact go (glueSplit u)

/-- Transitivity of `glueRawRel`. -/
theorem glueRaw_trans {r₁ : Fin m₁ → Fin m₁ → Bool} {r₂ : Fin m₂ → Fin m₂ → Bool}
    (h₁ : ∀ u v w, r₁ u v = true → r₁ v w = true → r₁ u w = true)
    (h₂ : ∀ u v w, r₂ u v = true → r₂ v w = true → r₂ u w = true)
    (u v w : Fin (1 + m₁ + m₂)) (huv : glueRawRel r₁ r₂ u v = true)
    (hvw : glueRawRel r₁ r₂ v w = true) : glueRawRel r₁ r₂ u w = true := by
  have go : ∀ {a b c}, glueOptRel r₁ r₂ a b = true → glueOptRel r₁ r₂ b c = true →
      glueOptRel r₁ r₂ a c = true
    | none, _, _, _, _ => rfl
    | some (.inl x), some (.inl y), some (.inl z), hxy, hyz => h₁ x y z hxy hyz
    | some (.inr x), some (.inr y), some (.inr z), hxy, hyz => h₂ x y z hxy hyz
  exact go huv hvw

/-- Antisymmetry of `glueRawRel`. -/
theorem glueRaw_antisymm {r₁ : Fin m₁ → Fin m₁ → Bool} {r₂ : Fin m₂ → Fin m₂ → Bool}
    (h₁ : ∀ u v, r₁ u v = true → r₁ v u = true → u = v)
    (h₂ : ∀ u v, r₂ u v = true → r₂ v u = true → u = v)
    (u v : Fin (1 + m₁ + m₂)) (huv : glueRawRel r₁ r₂ u v = true)
    (hvu : glueRawRel r₁ r₂ v u = true) : u = v := by
  have go : ∀ {a b}, glueOptRel r₁ r₂ a b = true → glueOptRel r₁ r₂ b a = true → a = b
    | none, none, _, _ => rfl
    | some (.inl x), some (.inl y), hxy, hyx =>
        congrArg (fun z => some (Sum.inl z)) (h₁ x y hxy hyx)
    | some (.inr x), some (.inr y), hxy, hyx =>
        congrArg (fun z => some (Sum.inr z)) (h₂ x y hxy hyx)
  exact Function.LeftInverse.injective (g := glueUnsplit (m₁ := m₁) (m₂ := m₂))
    glueUnsplit_glueSplit (go huv hvu)

/-- Monotonicity of `glueRawVal` along `glueRawRel`. -/
theorem glueRaw_monotone_val {r₁ : Fin m₁ → Fin m₁ → Bool} {r₂ : Fin m₂ → Fin m₂ → Bool}
    {v₁ : Fin m₁ → ℕ → Bool} {v₂ : Fin m₂ → ℕ → Bool}
    (h₁ : ∀ u v p, r₁ u v = true → v₁ u p = true → v₁ v p = true)
    (h₂ : ∀ u v p, r₂ u v = true → v₂ u p = true → v₂ v p = true)
    (u v : Fin (1 + m₁ + m₂)) (p : ℕ) (huv : glueRawRel r₁ r₂ u v = true)
    (hup : glueRawVal v₁ v₂ u p = true) : glueRawVal v₁ v₂ v p = true := by
  have go : ∀ {a b}, glueOptRel r₁ r₂ a b = true → glueOptVal v₁ v₂ a p = true →
      glueOptVal v₁ v₂ b p = true
    | some (.inl x), some (.inl y), hxy, hx => h₁ x y p hxy hx
    | some (.inr x), some (.inr y), hxy, hx => h₂ x y p hxy hx
  exact go huv hup

end Glue

end Cslib.Logic.IntuitionisticHeytingAndKripke.Internal
