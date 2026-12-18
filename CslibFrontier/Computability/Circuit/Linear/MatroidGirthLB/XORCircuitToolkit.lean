/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Algebraic Toolkit for Fan-In-2 XOR Circuits

Builds compositional primitives for `XORCircuit` over `ZMod 2`:
1. Wire-evaluation and wire-depth unfolding lemmas (`wireVec_input`, `wireVec_gate_at`,
   `wireDepth_input`, `wireDepth_gate_at`, `wireDepth_le_depth`).
2. Sparse-matrix compilation via balanced binary XOR trees (`exists_ofSparseMatrix`,
   `exists_ofSparseMatrix_nnz`, `exists_zeroGateCircuit`), achieving gate count
   `≤ ∑_i (wt(M_i) - 1)` and depth `≤ d` when every row has Hamming weight at most `2^d`.
3. Wire-folding sequential composition (`exists_wireFoldingCompose`): if `C₁` computes `M₁` and
   `C₂` computes `M₂`, then `M₂ * M₁` is computed by a circuit of size at most `C₁.size + C₂.size`
   and depth at most `C₁.depth + C₂.depth`.
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## `ZMod 2` Vector Helpers and `XORCircuit` Unfolding Lemmas -/

/-- Every vector over `ZMod 2` satisfies `v + v = 0`. -/
theorem zmod2_vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext j
  exact CharTwo.add_self_eq_zero (v j)

/-- An input wire `w < n` computes the `w`-th standard basis vector. -/
theorem wireVec_input {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) (h : w.val < n) :
    C.wireVec w = Pi.single (⟨w.val, h⟩ : Fin n) (1 : ZMod 2) := by
  ext j
  rw [XORCircuit.wireVec]
  simp only [h, ↓reduceDIte, Pi.single_apply, Fin.ext_iff]

/-- A gate wire `w ≥ n` computes the sum of its left and right input wire vectors. -/
theorem wireVec_gate {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) (h : ¬ w.val < n) :
    let g := C.gates ⟨w.val - n, by omega⟩
    C.wireVec w =
      C.wireVec ⟨g.left.val, by have := g.left.isLt; dsimp at this; omega⟩ +
      C.wireVec ⟨g.right.val, by have := g.right.isLt; dsimp at this; omega⟩ := by
  intro g
  ext j
  rw [XORCircuit.wireVec]
  simp only [h, ↓reduceDIte, Pi.add_apply, g]

/-- Every input wire `w < n` has depth `0`. -/
theorem wireDepth_input {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) (h : w.val < n) :
    C.wireDepth w = 0 := by
  rw [XORCircuit.wireDepth]
  simp only [h, ↓reduceDIte]

/-- A gate wire `w ≥ n` has depth `1 + max (depth left) (depth right)`. -/
theorem wireDepth_gate {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) (h : ¬ w.val < n) :
    let g := C.gates ⟨w.val - n, by omega⟩
    C.wireDepth w =
      1 + max (C.wireDepth ⟨g.left.val, by have := g.left.isLt; dsimp at this; omega⟩)
              (C.wireDepth ⟨g.right.val, by have := g.right.isLt; dsimp at this; omega⟩) := by
  intro g
  rw [XORCircuit.wireDepth]
  simp only [h, ↓reduceDIte, g]

private lemma gate_val_eq {n : ℕ} (C : XORCircuit n) (t : Fin C.size)
    (k : ℕ) (hk : k < C.size) (h : k = t.val) :
    (C.gates ⟨k, hk⟩).left.val = (C.gates t).left.val ∧
      (C.gates ⟨k, hk⟩).right.val = (C.gates t).right.val := by
  subst h
  exact ⟨rfl, rfl⟩

/-- Gate-indexed unfolding of `XORCircuit.wireVec` at gate `t`. -/
theorem wireVec_gate_at {n : ℕ} (C : XORCircuit n) (t : Fin C.size) :
    C.wireVec ⟨n + t.val, by omega⟩ =
      C.wireVec ⟨(C.gates t).left.val, by have := (C.gates t).left.isLt; omega⟩ +
      C.wireVec ⟨(C.gates t).right.val, by have := (C.gates t).right.isLt; omega⟩ := by
  rw [wireVec_gate C ⟨n + t.val, by omega⟩ (by dsimp only; omega)]
  have ⟨hL, hR⟩ := gate_val_eq C t (n + t.val - n) (by omega) (Nat.add_sub_cancel_left n t.val)
  simp only [hL, hR]

/-- Gate-indexed unfolding of `XORCircuit.wireDepth` at gate `t`. -/
theorem wireDepth_gate_at {n : ℕ} (C : XORCircuit n) (t : Fin C.size) :
    C.wireDepth ⟨n + t.val, by omega⟩ =
      1 + max (C.wireDepth ⟨(C.gates t).left.val, by have := (C.gates t).left.isLt; omega⟩)
              (C.wireDepth ⟨(C.gates t).right.val, by have := (C.gates t).right.isLt; omega⟩) := by
  rw [wireDepth_gate C ⟨n + t.val, by omega⟩ (by dsimp only; omega)]
  have ⟨hL, hR⟩ := gate_val_eq C t (n + t.val - n) (by omega) (Nat.add_sub_cancel_left n t.val)
  simp only [hL, hR]

/-- Every wire's depth is bounded above by the circuit depth. -/
theorem wireDepth_le_depth {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) :
    C.wireDepth w ≤ C.depth :=
  Finset.le_sup (f := C.wireDepth) (Finset.mem_univ w)

/-- Characterization of `C.depth ≤ d` as a pointwise wire-depth bound. -/
theorem depth_le_iff {n : ℕ} (C : XORCircuit n) (d : ℕ) :
    C.depth ≤ d ↔ ∀ w : Fin (n + C.size), C.wireDepth w ≤ d := by
  simp only [XORCircuit.depth, Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- The zero-gate `XORCircuit` on `n` input wires. -/
@[expose] def emptyCircuit (n : ℕ) : XORCircuit n :=
  ⟨0, fun t => Fin.elim0 t⟩

/-- The zero-gate `XORCircuit` has depth `0`. -/
theorem emptyCircuit_depth (n : ℕ) : (emptyCircuit n).depth = 0 := by
  apply Nat.le_zero.mp
  rw [depth_le_iff]
  intro w
  exact Nat.le_of_eq (wireDepth_input _ _ (by simpa only [emptyCircuit, add_zero] using w.isLt))

/-! ## Circuit Extension, Gate Appending, and Balanced XOR Trees -/

private def castGate {n t₁ t₂ : ℕ} (h : t₁ = t₂) (g : XORGate n t₁) : XORGate n t₂ where
  left := ⟨g.left.val, by have := g.left.isLt; omega⟩
  right := ⟨g.right.val, by have := g.right.isLt; omega⟩
  lt_inputs := g.lt_inputs

private def snocCircuit {n : ℕ} (C : XORCircuit n) (g : XORGate n C.size) : XORCircuit n where
  size := C.size + 1
  gates t :=
    if h : t.val < C.size then C.gates ⟨t.val, h⟩ else castGate (by omega) g

private structure CircuitExtends {n : ℕ} (C C' : XORCircuit n) : Prop where
  size_le : C.size ≤ C'.size
  wireVec_eq : ∀ w : Fin (n + C.size),
    C'.wireVec ⟨w.val, by have := size_le; omega⟩ = C.wireVec w
  wireDepth_eq : ∀ w : Fin (n + C.size),
    C'.wireDepth ⟨w.val, by have := size_le; omega⟩ = C.wireDepth w

private lemma CircuitExtends.refl {n : ℕ} (C : XORCircuit n) : CircuitExtends C C where
  size_le := le_refl _
  wireVec_eq _ := rfl
  wireDepth_eq _ := rfl

private lemma CircuitExtends.trans {n : ℕ} {C₁ C₂ C₃ : XORCircuit n}
    (h12 : CircuitExtends C₁ C₂) (h23 : CircuitExtends C₂ C₃) : CircuitExtends C₁ C₃ where
  size_le := le_trans h12.size_le h23.size_le
  wireVec_eq w :=
    (h23.wireVec_eq ⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.add_le_add_left h12.size_le n)⟩).trans
      (h12.wireVec_eq w)
  wireDepth_eq w :=
    (h23.wireDepth_eq ⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.add_le_add_left h12.size_le n)⟩).trans
      (h12.wireDepth_eq w)

private lemma snocCircuit_extends {n : ℕ} (C : XORCircuit n) (g : XORGate n C.size) :
    CircuitExtends C (snocCircuit C g) := by
  have hboth : ∀ k : ℕ, ∀ hk : k < n + C.size,
      (snocCircuit C g).wireVec ⟨k, by dsimp only [snocCircuit]; omega⟩ = C.wireVec ⟨k, hk⟩ ∧
      (snocCircuit C g).wireDepth ⟨k, by dsimp only [snocCircuit]; omega⟩ =
        C.wireDepth ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hlt : k < n
      · exact ⟨by rw [wireVec_input _ _ hlt, wireVec_input _ _ hlt],
          by rw [wireDepth_input _ _ hlt, wireDepth_input _ _ hlt]⟩
      · have hlt_s : k - n < C.size := by omega
        have hgate : (snocCircuit C g).gates ⟨k - n, by dsimp only [snocCircuit]; omega⟩ =
            C.gates ⟨k - n, hlt_s⟩ := by
          simp only [snocCircuit, hlt_s, ↓reduceDIte]
        have hL : ((snocCircuit C g).gates ⟨k - n, by dsimp only [snocCircuit]; omega⟩).left.val =
            (C.gates ⟨k - n, hlt_s⟩).left.val := by rw [hgate]
        have hR : ((snocCircuit C g).gates ⟨k - n, by dsimp only [snocCircuit]; omega⟩).right.val =
            (C.gates ⟨k - n, hlt_s⟩).right.val := by rw [hgate]
        have hl : (C.gates ⟨k - n, hlt_s⟩).left.val < k := by
          have := (C.gates ⟨k - n, hlt_s⟩).left.isLt
          dsimp only at this
          omega
        have hr : (C.gates ⟨k - n, hlt_s⟩).right.val < k := by
          have := (C.gates ⟨k - n, hlt_s⟩).right.isLt
          dsimp only at this
          omega
        obtain ⟨hvl, hdl⟩ := ih _ hl (by omega)
        obtain ⟨hvr, hdr⟩ := ih _ hr (by omega)
        refine ⟨?_, ?_⟩
        · rw [wireVec_gate (snocCircuit C g) _ hlt, wireVec_gate C _ hlt]
          simp only [hL, hR]
          rw [hvl, hvr]
        · rw [wireDepth_gate (snocCircuit C g) _ hlt, wireDepth_gate C _ hlt]
          simp only [hL, hR]
          rw [hdl, hdr]
  exact ⟨Nat.le_succ _, fun w => (hboth w.val w.isLt).1, fun w => (hboth w.val w.isLt).2⟩

private lemma snocCircuit_new_spec {n : ℕ} (C : XORCircuit n) (g : XORGate n C.size) :
    (snocCircuit C g).wireVec ⟨n + C.size, by dsimp only [snocCircuit]; omega⟩ =
      C.wireVec g.left + C.wireVec g.right ∧
    (snocCircuit C g).wireDepth ⟨n + C.size, by dsimp only [snocCircuit]; omega⟩ =
      1 + max (C.wireDepth g.left) (C.wireDepth g.right) := by
  have hext := snocCircuit_extends C g
  let t : Fin (snocCircuit C g).size := ⟨C.size, by dsimp only [snocCircuit]; omega⟩
  have hgate : (snocCircuit C g).gates t = castGate rfl g := by
    simp only [snocCircuit, t, lt_self_iff_false, ↓reduceDIte]
  have hL : ((snocCircuit C g).gates t).left.val = g.left.val := by
    rw [hgate]
    rfl
  have hR : ((snocCircuit C g).gates t).right.val = g.right.val := by
    rw [hgate]
    rfl
  refine ⟨?_, ?_⟩
  · rw [wireVec_gate_at (snocCircuit C g) t]
    simp only [hL, hR]
    rw [hext.wireVec_eq g.left, hext.wireVec_eq g.right]
  · rw [wireDepth_gate_at (snocCircuit C g) t]
    simp only [hL, hR]
    rw [hext.wireDepth_eq g.left, hext.wireDepth_eq g.right]

private lemma snocCircuit_depth_le {n : ℕ} (C : XORCircuit n) (g : XORGate n C.size) :
    (snocCircuit C g).depth ≤
      max C.depth
        ((snocCircuit C g).wireDepth ⟨n + C.size, by dsimp only [snocCircuit]; omega⟩) := by
  rw [depth_le_iff]
  intro w
  by_cases hlt : w.val < n + C.size
  · have heq : (snocCircuit C g).wireDepth w = C.wireDepth ⟨w.val, hlt⟩ :=
      (snocCircuit_extends C g).wireDepth_eq ⟨w.val, hlt⟩
    rw [heq]
    exact le_trans (wireDepth_le_depth C _) (le_max_left _ _)
  · have hw : w = ⟨n + C.size, by dsimp only [snocCircuit]; omega⟩ := by
      ext
      have hwlt := w.isLt
      dsimp only [snocCircuit] at hwlt ⊢
      omega
    rw [hw]
    exact le_max_right _ _

private def optVec {n : ℕ} (C : XORCircuit n) : Option (Fin (n + C.size)) → (Fin n → ZMod 2)
  | none => 0
  | some w => C.wireVec w

private def optDepth {n : ℕ} (C : XORCircuit n) : Option (Fin (n + C.size)) → ℕ
  | none => 0
  | some w => C.wireDepth w

private def liftOpt {n : ℕ} {C C' : XORCircuit n} (h : CircuitExtends C C') :
    Option (Fin (n + C.size)) → Option (Fin (n + C'.size))
  | none => none
  | some w => some ⟨w.val, by have := h.size_le; omega⟩

private lemma optVec_liftOpt {n : ℕ} {C C' : XORCircuit n} (h : CircuitExtends C C')
    (x : Option (Fin (n + C.size))) :
    optVec C' (liftOpt h x) = optVec C x := by
  cases x with
  | none => rfl
  | some w => exact h.wireVec_eq w

private lemma optDepth_liftOpt {n : ℕ} {C C' : XORCircuit n} (h : CircuitExtends C C')
    (x : Option (Fin (n + C.size))) :
    optDepth C' (liftOpt h x) = optDepth C x := by
  cases x with
  | none => rfl
  | some w => exact h.wireDepth_eq w

private lemma exists_addOpt {n : ℕ} (C : XORCircuit n)
    (a b : Option (Fin (n + C.size))) :
    ∃ (C' : XORCircuit n) (res : Option (Fin (n + C'.size))),
      CircuitExtends C C' ∧
      C'.size ≤ C.size + (if a.isSome ∧ b.isSome then 1 else 0) ∧
      optVec C' res = optVec C a + optVec C b ∧
      optDepth C' res ≤ max (optDepth C a) (optDepth C b) +
        (if a.isSome ∧ b.isSome then 1 else 0) ∧
      C'.depth ≤ max C.depth (optDepth C' res) ∧
      (a = none → b = none → res = none) := by
  have hsnoc : ∀ (u v : Fin (n + C.size)) (huv : u.val < v.val),
      ∃ (C' : XORCircuit n) (res : Option (Fin (n + C'.size))),
        CircuitExtends C C' ∧
        C'.size ≤ C.size + 1 ∧
        optVec C' res = C.wireVec u + C.wireVec v ∧
        optDepth C' res ≤ max (C.wireDepth u) (C.wireDepth v) + 1 ∧
        C'.depth ≤ max C.depth (optDepth C' res) := by
    intro u v huv
    let g : XORGate n C.size := ⟨u, v, huv⟩
    let C' := snocCircuit C g
    let w : Fin (n + C'.size) := ⟨n + C.size, by dsimp only [C', snocCircuit]; omega⟩
    obtain ⟨hv, hd⟩ := snocCircuit_new_spec C g
    refine ⟨C', some w, snocCircuit_extends C g, le_refl _, hv, ?_, snocCircuit_depth_le C g⟩
    change C'.wireDepth w ≤ max (C.wireDepth u) (C.wireDepth v) + 1
    dsimp only [g] at hd
    rw [hd]
    omega
  cases a with
  | none =>
    refine ⟨C, b, CircuitExtends.refl C, by simp, by simp [optVec], by simp [optDepth],
      le_max_left _ _, fun _ hb => hb⟩
  | some w₁ =>
    cases b with
    | none =>
      refine ⟨C, some w₁, CircuitExtends.refl C, by simp, by simp [optVec], by simp [optDepth],
        le_max_left _ _, fun h => by cases h⟩
    | some w₂ =>
      rcases lt_trichotomy w₁.val w₂.val with hlt | heq | hgt
      · obtain ⟨C', res, h1, h2, h3, h4, h5⟩ := hsnoc w₁ w₂ hlt
        exact ⟨C', res, h1, by simpa only [Option.isSome_some, and_self, ↓reduceIte] using h2,
          h3, by simpa only [optDepth, Option.isSome_some, and_self, ↓reduceIte] using h4,
          h5, fun h => by cases h⟩
      · have hw : w₁ = w₂ := Fin.ext heq
        subst hw
        refine ⟨C, none, CircuitExtends.refl C, by simp, by simp [optVec, zmod2_vec_add_self],
          by simp [optDepth], le_max_left _ _, fun h => by cases h⟩
      · obtain ⟨C', res, h1, h2, h3, h4, h5⟩ := hsnoc w₂ w₁ hgt
        refine ⟨C', res, h1, by simpa only [Option.isSome_some, and_self, ↓reduceIte] using h2,
          by simpa only [optVec, add_comm] using h3, ?_, h5, fun h => by cases h⟩
        simpa only [optDepth, Option.isSome_some, and_self, ↓reduceIte, max_comm] using h4

private lemma exists_balancedTree {n : ℕ} (d : ℕ) :
    ∀ (d₀ : ℕ) (C : XORCircuit n) (L : List (Option (Fin (n + C.size)))),
      L.length ≤ 2 ^ d → (∀ x ∈ L, optDepth C x ≤ d₀) →
      ∃ (C' : XORCircuit n) (res : Option (Fin (n + C'.size))),
        CircuitExtends C C' ∧
        C'.size ≤ C.size + (L.length - 1) ∧
        optVec C' res = (L.map (optVec C)).sum ∧
        optDepth C' res ≤ d₀ + d ∧
        C'.depth ≤ max C.depth (d₀ + d) ∧
        (L = [] → res = none) := by
  induction d with
  | zero =>
    intro d₀ C L hL hd
    cases L with
    | nil =>
      exact ⟨C, none, CircuitExtends.refl C, by simp, by simp [optVec], by simp [optDepth],
        le_max_left _ _, fun _ => rfl⟩
    | cons a tail =>
      cases tail with
      | nil =>
        refine ⟨C, a, CircuitExtends.refl C, by simp, by simp, ?_, le_max_left _ _,
          fun h => by cases h⟩
        simpa only [add_zero] using hd a (List.mem_cons_self ..)
      | cons b rest =>
        simp only [List.length_cons, pow_zero] at hL
        omega
  | succ d ih =>
    intro d₀ C L hL hd
    let L₁ := L.take (2 ^ d)
    let L₂ := L.drop (2 ^ d)
    have hLsplit : L₁ ++ L₂ = L := List.take_append_drop (2 ^ d) L
    have hsum_len : L₁.length + L₂.length = L.length := by rw [← List.length_append, hLsplit]
    have hL₁_len : L₁.length ≤ 2 ^ d := List.length_take_le _ _
    have hL₂_len : L₂.length ≤ 2 ^ d := by
      by_cases hne : L₂ = []
      · simp only [hne, List.length_nil, Nat.zero_le]
      · have hgt : 2 ^ d ≤ L.length := by
          by_contra hlt
          push Not at hlt
          exact hne (List.drop_eq_nil_of_le (le_of_lt hlt))
        have h1 : L₁.length = 2 ^ d := List.length_take_of_le hgt
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
    have hd₁ : ∀ x ∈ L₁, optDepth C x ≤ d₀ := fun x hx => hd x (List.mem_of_mem_take hx)
    obtain ⟨C₁, r₁, hext₁, hsize₁, hvec₁, hdep₁, hCdep₁, hnil₁⟩ := ih d₀ C L₁ hL₁_len hd₁
    let L₂' := L₂.map (liftOpt hext₁)
    have hL₂'_len : L₂'.length ≤ 2 ^ d := by simpa only [L₂', List.length_map] using hL₂_len
    have hd₂ : ∀ x ∈ L₂', optDepth C₁ x ≤ d₀ := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [optDepth_liftOpt]
      exact hd y (List.mem_of_mem_drop hy)
    obtain ⟨C₂, r₂, hext₂, hsize₂, hvec₂, hdep₂, hCdep₂, hnil₂⟩ := ih d₀ C₁ L₂' hL₂'_len hd₂
    obtain ⟨C₃, r₃, hext₃, hsize₃, hvec₃, hdep₃, hCdep₃, hnil₃⟩ :=
      exists_addOpt C₂ (liftOpt hext₂ r₁) r₂
    have hdep_r₁ : optDepth C₂ (liftOpt hext₂ r₁) ≤ d₀ + d := by
      rw [optDepth_liftOpt]
      exact hdep₁
    have hadd1 : (if (liftOpt hext₂ r₁).isSome ∧ r₂.isSome then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    refine ⟨C₃, r₃, (hext₁.trans hext₂).trans hext₃, ?_, ?_, by omega, by omega, ?_⟩
    · have hlen2 : L₂'.length = L₂.length := List.length_map _
      by_cases h2nil : L₂ = []
      · have h2'nil : L₂' = [] := by simp only [L₂', h2nil, List.map_nil]
        have hr2 : r₂ = none := hnil₂ h2'nil
        simp only [hr2, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
          add_zero] at hsize₃
        have h2zero : L₂.length = 0 := by simp only [h2nil, List.length_nil]
        omega
      · have h2pos : 1 ≤ L₂.length := List.length_pos_of_ne_nil h2nil
        have hgt : 2 ^ d ≤ L.length := by
          by_contra hlt
          push Not at hlt
          exact h2nil (List.drop_eq_nil_of_le (le_of_lt hlt))
        have h1eq : L₁.length = 2 ^ d := List.length_take_of_le hgt
        have h1pos : 1 ≤ L₁.length := h1eq ▸ Nat.one_le_two_pow
        omega
    · have hmap2 : L₂'.map (optVec C₁) = L₂.map (optVec C) := by
        simp only [L₂', List.map_map]
        exact List.map_congr_left fun y _ => optVec_liftOpt hext₁ y
      calc optVec C₃ r₃ = optVec C₂ (liftOpt hext₂ r₁) + optVec C₂ r₂ := hvec₃
        _ = optVec C₁ r₁ + (L₂'.map (optVec C₁)).sum := by rw [optVec_liftOpt, hvec₂]
        _ = (L₁.map (optVec C)).sum + (L₂.map (optVec C)).sum := by rw [hvec₁, hmap2]
        _ = ((L₁ ++ L₂).map (optVec C)).sum := by rw [List.map_append, List.sum_append]
        _ = (L.map (optVec C)).sum := by rw [hLsplit]
    · intro hLnil
      have h1nil : L₁ = [] := by simp only [L₁, hLnil, List.take_nil]
      have h2nil : L₂' = [] := by simp only [L₂', L₂, hLnil, List.drop_nil, List.map_nil]
      have hr1 : r₁ = none := hnil₁ h1nil
      have hr2 : r₂ = none := hnil₂ h2nil
      exact hnil₃ (by simp only [hr1, liftOpt]) hr2

/-! ## Sparse Matrix Compilation and Sequential Wire-Folding Composition -/

private lemma list_sum_pi_single_eq_vec {n : ℕ} (v : Fin n → ZMod 2) :
    let S := Finset.univ.filter (fun j : Fin n => v j ≠ 0)
    (S.toList.map (fun j => Pi.single j (1 : ZMod 2))).sum = v := by
  intro S
  have hsum : (S.toList.map (fun j => Pi.single j (1 : ZMod 2))).sum =
      ∑ j ∈ S, Pi.single j (1 : ZMod 2) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, ← Cslib.ForMathlib.sum_zmodTwo_smul_eq_sum_filter Finset.univ v]
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

/-- Any binary matrix `M` whose rows all have Hamming weight at most `2^d` is computed by an
`XORCircuit` of size at most `∑ i, (wt(M i) - 1)` and depth at most `d`. -/
theorem exists_ofSparseMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (d : ℕ)
    (hrow : ∀ i : Fin m, hammingWeight (M i) ≤ 2 ^ d) :
    ∃ C : XORCircuit n,
      C.Computes M ∧
      C.size ≤ ∑ i : Fin m, (hammingWeight (M i) - 1) ∧
      C.depth ≤ d := by
  classical
  have hrec : ∀ k : ℕ, k ≤ m →
      ∃ C : XORCircuit n,
        (∀ i : Fin m, i.val < k → M i = 0 ∨ ∃ w : Fin (n + C.size), C.wireVec w = M i) ∧
        C.size ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
          (hammingWeight (M i) - 1) ∧
        C.depth ≤ d := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨emptyCircuit n, fun i hi => by omega, by simp [emptyCircuit], ?_⟩
      rw [emptyCircuit_depth]
      exact Nat.zero_le _
    | succ k ih =>
      intro hk
      obtain ⟨C, hcomp, hsize, hdep⟩ := ih (by omega)
      let i₀ : Fin m := ⟨k, hk⟩
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => M i₀ j ≠ 0)
      have hScard : S.card = hammingWeight (M i₀) := by
        unfold hammingWeight
        congr 1
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      let L : List (Option (Fin (n + C.size))) :=
        S.toList.map (fun j => some ⟨j.val, by omega⟩)
      have hLlen : L.length = hammingWeight (M i₀) := by
        simp only [L, List.length_map, Finset.length_toList, hScard]
      have hLle : L.length ≤ 2 ^ d := hLlen ▸ hrow i₀
      have hLdep : ∀ x ∈ L, optDepth C x ≤ 0 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact Nat.le_of_eq (wireDepth_input C _ j.isLt)
      obtain ⟨C', res, hext, hsize', hvec', _, hCdep', _⟩ :=
        exists_balancedTree d 0 C L hLle hLdep
      refine ⟨C', ?_, ?_, by omega⟩
      · intro i hi
        by_cases hlt : i.val < k
        · rcases hcomp i hlt with h0 | ⟨w, hw⟩
          · exact Or.inl h0
          · exact Or.inr
              ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.add_le_add_left hext.size_le n)⟩,
                (hext.wireVec_eq w).trans hw⟩
        · have hi_eq : i = i₀ := Fin.ext (by dsimp only [i₀]; omega)
          rw [hi_eq]
          have hopt : optVec C' res = M i₀ := by
            rw [hvec']
            have hmap : L.map (optVec C) =
                S.toList.map (fun j => Pi.single j (1 : ZMod 2)) := by
              simp only [L, List.map_map]
              exact List.map_congr_left fun j _ => wireVec_input C ⟨j.val, by omega⟩ j.isLt
            rw [hmap]
            exact list_sum_pi_single_eq_vec (M i₀)
          cases res with
          | none => exact Or.inl hopt.symm
          | some w => exact Or.inr ⟨w, hopt⟩
      · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀]
          omega
        have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m => i.val < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀, lt_self_iff_false,
            not_false_eq_true]
        rw [hfilt, Finset.sum_insert hnotmem]
        rw [hLlen] at hsize'
        omega
  obtain ⟨C, hcomp, hsize, hdep⟩ := hrec m (le_refl m)
  refine ⟨C, fun i => hcomp i i.isLt, ?_, hdep⟩
  have hfilt : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
  rwa [hfilt] at hsize

/-- Sparse-matrix compilation with total gate count bounded by `matrixNNZ M`. -/
theorem exists_ofSparseMatrix_nnz {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (d : ℕ)
    (hrow : ∀ i : Fin m, hammingWeight (M i) ≤ 2 ^ d) :
    ∃ C : XORCircuit n, C.Computes M ∧ C.size ≤ matrixNNZ M ∧ C.depth ≤ d := by
  obtain ⟨C, hcomp, hsize, hdep⟩ := exists_ofSparseMatrix M d hrow
  refine ⟨C, hcomp, ?_, hdep⟩
  calc C.size ≤ ∑ i : Fin m, (hammingWeight (M i) - 1) := hsize
    _ ≤ ∑ i : Fin m, hammingWeight (M i) := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = matrixNNZ M := sum_row_hammingWeight_eq_matrixNNZ M

/-- Any binary matrix with row weights at most `1` is computed with `0` gates and depth `0`. -/
theorem exists_zeroGateCircuit {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (hrow : ∀ i : Fin m, hammingWeight (M i) ≤ 1) :
    ∃ C : XORCircuit n, C.Computes M ∧ C.size = 0 ∧ C.depth = 0 := by
  obtain ⟨C, hcomp, hsize, hdep⟩ := exists_ofSparseMatrix M 0 (by simpa only [pow_zero] using hrow)
  have hzero : ∑ i : Fin m, (hammingWeight (M i) - 1) = 0 :=
    Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hrow i)
  exact ⟨C, hcomp, by omega, by omega⟩

/-- If every row of `M₂` is zero, a standard basis vector, or a row of `M₁`, then any circuit
computing `M₁` also computes `M₂`. -/
theorem computes_of_rows_in {m₁ m₂ n : ℕ} {C : XORCircuit n}
    {M₁ : Matrix (Fin m₁) (Fin n) (ZMod 2)} {M₂ : Matrix (Fin m₂) (Fin n) (ZMod 2)}
    (h₁ : C.Computes M₁)
    (hrows : ∀ i : Fin m₂,
      M₂ i = 0 ∨ (∃ j : Fin n, M₂ i = Pi.single j 1) ∨ (∃ i₀ : Fin m₁, M₂ i = M₁ i₀)) :
    C.Computes M₂ := by
  intro i
  rcases hrows i with h0 | ⟨j, hj⟩ | ⟨i₀, hi₀⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨j.val, by omega⟩, by rw [wireVec_input _ _ j.isLt, hj]⟩
  · rw [hi₀]
    exact h₁ i₀

private lemma matrix_mul_row_eq_transpose_mulVec {m k n : ℕ}
    (M₂ : Matrix (Fin m) (Fin k) (ZMod 2)) (M₁ : Matrix (Fin k) (Fin n) (ZMod 2)) (i : Fin m) :
    (M₂ * M₁) i = M₁.transpose.mulVec (M₂ i) := by
  ext j
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- **Sequential wire-folding composition:** if `C₁` computes `M₁` and `C₂` computes `M₂`, then
`M₂ * M₁` is computed by an `XORCircuit` with size `≤ C₁.size + C₂.size` and depth
`≤ C₁.depth + C₂.depth`. -/
theorem exists_wireFoldingCompose {m k n : ℕ}
    {M₁ : Matrix (Fin k) (Fin n) (ZMod 2)} {M₂ : Matrix (Fin m) (Fin k) (ZMod 2)}
    {C₁ : XORCircuit n} {C₂ : XORCircuit k}
    (h₁ : C₁.Computes M₁) (h₂ : C₂.Computes M₂) :
    ∃ C : XORCircuit n,
      C.Computes (M₂ * M₁) ∧
      C.size ≤ C₁.size + C₂.size ∧
      C.depth ≤ C₁.depth + C₂.depth := by
  classical
  have hrec : ∀ t : ℕ, ∀ ht : t ≤ C₂.size,
      ∃ (C : XORCircuit n) (env : Fin (k + t) → Option (Fin (n + C.size))),
        C.size ≤ C₁.size + t ∧
        C.depth ≤ C₁.depth + C₂.depth ∧
        (∀ u : Fin (k + t),
          optVec C (env u) = M₁.transpose.mulVec (C₂.wireVec ⟨u.val, by omega⟩) ∧
          optDepth C (env u) ≤ C₁.depth + C₂.wireDepth ⟨u.val, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hinit : ∀ j : Fin k, ∃ o : Option (Fin (n + C₁.size)), optVec C₁ o = M₁ j := fun j => by
        rcases h₁ j with h0 | ⟨w, hw⟩
        · exact ⟨none, h0.symm⟩
        · exact ⟨some w, hw⟩
      choose env0 henv0 using hinit
      refine ⟨C₁, fun u => env0 ⟨u.val, by omega⟩, by omega, by omega, fun u => ?_⟩
      have hu : u.val < k := by omega
      refine ⟨?_, ?_⟩
      · rw [henv0, wireVec_input C₂ ⟨u.val, by omega⟩ hu]
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [wireDepth_input C₂ ⟨u.val, by omega⟩ hu]
        change optDepth C₁ (env0 ⟨u.val, hu⟩) ≤ C₁.depth + 0
        cases h : env0 ⟨u.val, hu⟩ with
        | none => simp only [optDepth, Nat.zero_le]
        | some w =>
          have := wireDepth_le_depth C₁ w
          dsimp only [optDepth]
          omega
    | succ t ih =>
      intro ht
      obtain ⟨C, env, hsize, hdep, hinv⟩ := ih (by omega)
      let g := C₂.gates ⟨t, ht⟩
      obtain ⟨C', newW, hext, hsize', hvec', hodep', hCdep', _⟩ :=
        exists_addOpt C (env g.left) (env g.right)
      let env' : Fin (k + (t + 1)) → Option (Fin (n + C'.size)) := fun u =>
        if hu : u.val < k + t then liftOpt hext (env ⟨u.val, hu⟩) else newW
      have hadd1 : (if (env g.left).isSome ∧ (env g.right).isSome then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hnew_depth : optDepth C' newW ≤ C₁.depth + C₂.wireDepth ⟨k + t, by omega⟩ := by
        have hl := (hinv g.left).2
        have hr := (hinv g.right).2
        have hwg := wireDepth_gate_at C₂ ⟨t, ht⟩
        dsimp only [g] at hl hr hodep' hadd1
        rw [hwg]
        omega
      have hle_dep : C₂.wireDepth ⟨k + t, by omega⟩ ≤ C₂.depth := wireDepth_le_depth C₂ _
      refine ⟨C', env', by omega, by omega, fun u => ?_⟩
      by_cases hu : u.val < k + t
      · simp only [env', hu, ↓reduceDIte]
        rw [optVec_liftOpt, optDepth_liftOpt]
        exact hinv ⟨u.val, hu⟩
      · have hfin : (⟨u.val, by omega⟩ : Fin (k + C₂.size)) = ⟨k + t, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [env', hu, ↓reduceDIte, hfin]
        refine ⟨?_, hnew_depth⟩
        rw [hvec', (hinv g.left).1, (hinv g.right).1, wireVec_gate_at C₂ ⟨t, ht⟩, Matrix.mulVec_add]
  obtain ⟨C, env, hsize, hdep, hinv⟩ := hrec C₂.size (le_refl _)
  refine ⟨C, ?_, hsize, hdep⟩
  intro i
  rw [matrix_mul_row_eq_transpose_mulVec]
  rcases h₂ i with h0 | ⟨w, hw⟩
  · left
    rw [h0, Matrix.mulVec_zero]
  · have hopt := (hinv w).1
    rw [hw] at hopt
    cases h : env w with
    | none =>
      left
      rw [h] at hopt
      exact hopt.symm
    | some w' =>
      right
      rw [h] at hopt
      exact ⟨w', hopt⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
