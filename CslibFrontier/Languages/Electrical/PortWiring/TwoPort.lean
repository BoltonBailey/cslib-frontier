/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced
public import CslibFrontier.Languages.Electrical.TwoPort

/-!
# Wiring two-ports in cascade, series, and parallel

Connects `Text.Decomposition.dcPortBehavior_iff_of_groundReferenced` and
`Text.Decomposition.dcPortBehavior_iff_of_paired` with `TwoPort.cascade`, `seriesConn`, and
`parallelConn` from `CslibFrontier.Languages.Electrical.TwoPort`.

## Main results

* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_eq_cascade`: cascade of two
  ground-referenced two-ports.
* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_eq_seriesConn`: series–series connection of
  ground-referenced two-ports with common ground.
* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_eq_parallelConn`: parallel–parallel
  connection of ground-referenced two-ports with common ground.
* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_le_seriesConn_of_paired` and
  `Cslib.Electrical.Text.Decomposition.dcPortBehavior_le_parallelConn_of_paired`: containment under
  `Paired`.
* `Cslib.Electrical.Text.Decomposition.phasorPortBehavior_iff_cascade` and
  `Cslib.Electrical.Text.Decomposition.phasorPortBehavior_iff_parallelConn`: the cascade and the
  parallel connection of ground-referenced two-ports for the phasor port behaviour, at every
  complex frequency.
-/

public section

open Finset

namespace Cslib.Electrical.Text.Decomposition

variable {N : ParsedNetlist} {D : Decomposition} {n : ℕ}

section TwoParts

variable {p q : Fin D.parts.length}

private theorem sum_two (hpq : p ≠ q) (hall : ∀ r, r = p ∨ r = q) {M : Type*} [AddCommMonoid M]
    (f : Fin D.parts.length → M) :
    ∑ r, f r = f p + f q := by
  have : (univ : Finset (Fin D.parts.length)) = {p, q} := by
    ext r
    simpa using hall r
  rw [this, Finset.sum_pair hpq]

private theorem exists_terminal (P : Part) {ports : Fin 2 → Port}
    (hgr : GroundReferenced P ports) {A : Fin 2 → Port}
    (hA : (fun j => (ports j).rename P.node) = A) {x : ℕ} (hx : x ≠ 0)
    (h : ∃ j, (A j).pos = x ∨ (A j).neg = x) : ∃ t ∈ P.terminals, P.node t = x := by
  subst hA
  obtain ⟨j, hj | hj⟩ := h <;> dsimp only [Port.rename] at hj
  · exact ⟨_, (hgr.1 j).2.1 fun h0 => hx (by rw [← hj, h0, Part.node_zero]), hj⟩
  · exact ⟨_, (hgr.1 j).2.2 fun h0 => hx (by rw [← hj, h0, Part.node_zero]), hj⟩

/-- The argument shared by `dcPortBehavior_iff_two` and `phasorPortBehavior_iff_two`, for any
scalars and any port behaviours `Beh r` of the parts: with exactly the two parts `p ≠ q`, a family
of part port currents balancing at every node is a pair `JA`, `JB`. -/
private theorem exists_two_iff {K : Type*} [Field K] (hpq : p ≠ q) (hall : ∀ r, r = p ∨ r = q)
    {ports : Fin D.parts.length → Fin 2 → Port}
    (Beh : Fin D.parts.length → (Fin 2 → K) → (Fin 2 → K) → Prop) {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (V I : Fin n → K) :
    (∃ (Φ : Fin N.netlist.nodes → K) (J : Fin D.parts.length → Fin 2 → K),
      (∀ r, Beh r (fun j => potential Φ ((ports r j).rename (D.part r).node).pos -
          potential Φ ((ports r j).rename (D.part r).node).neg) (J r)) ∧
      (∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg) ↔
    ∃ (Φ : Fin N.netlist.nodes → K) (JA JB : Fin 2 → K),
      Beh p (fun j => potential Φ (A j).pos - potential Φ (A j).neg) JA ∧
      Beh q (fun j => potential Φ (B j).pos - potential Φ (B j).neg) JB ∧
      (∀ g : Fin N.netlist.nodes, Port.injection A JA ((g : ℕ) + 1) +
        Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  subst hA hB
  constructor
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    refine ⟨Φ, J p, J q, hJ p, hJ q, fun g => ?_, hV⟩
    rw [← hkcl g, sum_two hpq hall]
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    refine ⟨Φ, fun r => if r = p then JA else JB, fun r => ?_, fun g => ?_, hV⟩
    · rcases hall r with rfl | rfl
      · simpa using hJA
      · simpa [Ne.symm hpq] using hJB
    · rw [sum_two hpq hall]
      simpa [Ne.symm hpq] using hkcl g

/-- Under Brune's condition, a DC port behaviour of a joined netlist of two parts comes from global
potentials and part port currents that balance at every node. -/
private theorem exists_of_paired_two (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hports : ∀ r j, (ports r j).check (D.part r).netlist = true) {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (hG : ∀ j, (G j).check N.netlist = true) {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired (m := fun _ => 2) N D ports G u) {V I : Fin n → ℝ}
    (hVI : N.netlist.DCPortBehavior G u V I) :
    ∃ (Φ : Fin N.netlist.nodes → ℝ) (JA JB : Fin 2 → ℝ),
      (D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (A j).pos - potential Φ (A j).neg) JA ∧
      (D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (B j).pos - potential Φ (B j).neg) JB ∧
      (∀ g : Fin N.netlist.nodes, Port.injection A JA ((g : ℕ) + 1) +
        Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  obtain ⟨Φ, J, hJ, hkcl, hV⟩ := (dcPortBehavior_iff_of_paired h hG hpaired V I).1 hVI
  subst hA hB
  exact ⟨Φ, J p, J q,
    (hJ p).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h p (hports p) hi,
    (hJ q).elim fun _ hi => dcPortBehavior_part (m := fun _ => 2) h q (hports q) hi,
    fun g => by rw [← hkcl g, sum_two hpq hall], hV⟩

/-- The DC port behaviour of a joined netlist of two parts referenced to the ground, with the
renamed ports `A` and `B` of the parts. -/
private theorem dcPortBehavior_iff_two (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ r, ∃ t ∈ (D.part r).terminals, (D.part r).node t = x)
    {u : Fin N.netlist.inputs → ℝ} (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (JA JB : Fin 2 → ℝ),
      (D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (A j).pos - potential Φ (A j).neg) JA ∧
      (D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)
        (fun j => potential Φ (B j).pos - potential Φ (B j).neg) JB ∧
      (∀ g : Fin N.netlist.nodes, Port.injection A JA ((g : ℕ) + 1) +
        Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  rw [dcPortBehavior_iff_of_groundReferenced (m := fun _ => 2) h hGt hgr]
  exact exists_two_iff hpq hall
    (fun r => (D.part r).netlist.DCPortBehavior (ports r) ((D.part r).inputSignal (fun _ => u) 0))
    hA hB V I

/-- If every non-ground endpoint of the joined ports `G` is an endpoint of `A` or `B`, then it is
the image of a terminal of a part. -/
private theorem endpoints_of_mem {ports : Fin D.parts.length → Fin 2 → Port}
    (hgrp : GroundReferenced (D.part p) (ports p)) (hgrq : GroundReferenced (D.part q) (ports q))
    {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (hG : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      (∃ k, (A k).pos = x ∨ (A k).neg = x) ∨ (∃ k, (B k).pos = x ∨ (B k).neg = x)) :
    ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ r, ∃ t ∈ (D.part r).terminals, (D.part r).node t = x := fun j x hx hx0 =>
  (hG j x hx hx0).elim
    (fun h => ⟨p, exists_terminal _ hgrp hA hx0 h⟩)
    (fun h => ⟨q, exists_terminal _ hgrq hB hx0 h⟩)

private theorem le_of_rename (h : D.check N = true) {r : Fin D.parts.length} {k : ℕ}
    {ports : Fin k → Port} {A : Fin k → Port}
    (hA : (fun j => (ports j).rename (D.part r).node) = A) (j : Fin k) :
    (A j).pos ≤ N.netlist.nodes ∧ (A j).neg ≤ N.netlist.nodes := by
  subst hA
  exact ⟨node_le_of_check h r _, node_le_of_check h r _⟩

private theorem fin2_eq_iff {α : Type*} {x : Fin 2 → α} (hx : x 0 ≠ x 1) (a b : Fin 2) :
    x a = x b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> simp [hx, Ne.symm hx]

private theorem kcl_at {K : Type*} [DivisionRing K] {Nn : ℕ} {A B : Fin 2 → Port}
    {G : Fin n → Port} {JA JB : Fin 2 → K} {I : Fin n → K}
    (hkcl : ∀ g : Fin Nn, Port.injection A JA ((g : ℕ) + 1) +
      Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1))
    {y : ℕ} (hy0 : y ≠ 0) (hy : y ≤ Nn) :
    Port.injection A JA y + Port.injection B JB y = Port.injection G I y := by
  simpa [show y - 1 + 1 = y by omega] using hkcl ⟨y - 1, by omega⟩

/-- Distinct non-ground nodes within range can be assigned arbitrary potentials. -/
private theorem exists_potential_on {α : Type*} [Zero α] (Nn : ℕ) (l : List (ℕ × α))
    (h0 : ∀ p ∈ l, p.1 ≠ 0) (hle : ∀ p ∈ l, p.1 ≤ Nn) (hnd : (l.map Prod.fst).Nodup) :
    ∃ Φ : Fin Nn → α, ∀ p ∈ l, potential Φ p.1 = p.2 := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨Φ, hΦ⟩ := ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))
      (fun p hp => hle p (List.mem_cons_of_mem _ hp)) hnd.2
    refine ⟨fun g => if (g : ℕ) + 1 = a.1 then a.2 else Φ g, fun p hp => ?_⟩
    rw [Netlist.potential_of _ (h0 p hp) (hle p hp)]
    have hs : p.1 - 1 + 1 = p.1 := by
      have := h0 p hp
      omega
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [hs]
    · rw [ite_eq_right (by rw [hs]; exact fun he => hnd.1 ⟨p, hp, he⟩),
        ← Netlist.potential_of Φ (h0 p (List.mem_cons_of_mem _ hp))
          (hle p (List.mem_cons_of_mem _ hp))]
      exact hΦ p hp

private theorem injection_eq_of_pos {m : ℕ} {P : Fin m → Port} (K : Fin m → ℝ) {y : ℕ}
    {j₀ : Fin m} (hpos : ∀ j, (P j).pos = y ↔ j = j₀) (hneg : ∀ j, (P j).neg ≠ y) :
    Port.injection P K y = K j₀ := by
  rw [Port.injection, Finset.sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by
    simp [Port.incidence, mt (hpos j).1 hj, hneg j]]
  simp [Port.incidence, (hpos j₀).2 rfl, hneg j₀]

private theorem injection_eq_of_neg {m : ℕ} {P : Fin m → Port} (K : Fin m → ℝ) {y : ℕ}
    {j₀ : Fin m} (hneg : ∀ j, (P j).neg = y ↔ j = j₀) (hpos : ∀ j, (P j).pos ≠ y) :
    Port.injection P K y = -K j₀ := by
  rw [Port.injection, Finset.sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by
    simp [Port.incidence, mt (hneg j).1 hj, hpos j]]
  simp [Port.incidence, (hneg j₀).2 rfl, hpos j₀]

private theorem injection_two {K' : Type*} [DivisionRing K'] [CharZero K'] (a b c d : ℕ)
    (K : Fin 2 → K') (y : ℕ) :
    Port.injection ![⟨a, b⟩, ⟨c, d⟩] K y =
      ((if a = y then 1 else 0) - (if b = y then 1 else 0)) * K 0 +
        ((if c = y then 1 else 0) - (if d = y then 1 else 0)) * K 1 := by
  simp only [Port.injection, Fin.sum_univ_two, Port.incidence, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.cast_sub, apply_ite (Rat.cast (K := K')), Rat.cast_one, Rat.cast_zero]
  rfl

/-- **The cascade from a join at three nodes**, the step shared by the DC and phasor cascade
theorems: potentials `Φ` and port currents of two behaviours `P`, `Q` on the ports `(x₁, 0)`,
`(x₂, 0)` and `(x₂, 0)`, `(x₃, 0)` that balance at every node are their cascade at `(x₁, 0)`,
`(x₃, 0)`. -/
private theorem join_iff_cascade {K : Type*} [Field K] [CharZero K] {Nn x₁ x₂ x₃ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (l₁ : x₁ ≤ Nn) (l₂ : x₂ ≤ Nn) (l₃ : x₃ ≤ Nn) (P Q : (Fin 2 → K) → (Fin 2 → K) → Prop)
    (V I : Fin 2 → K) :
    (∃ (Φ : Fin Nn → K) (JA JB : Fin 2 → K),
      P (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) JA ∧
      Q (fun j => potential Φ ((![⟨x₂, 0⟩, ⟨x₃, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₂, 0⟩, ⟨x₃, 0⟩] : Fin 2 → Port) j).neg) JB ∧
      (∀ g : Fin Nn, Port.injection ![⟨x₁, 0⟩, ⟨x₂, 0⟩] JA ((g : ℕ) + 1) +
        Port.injection ![⟨x₂, 0⟩, ⟨x₃, 0⟩] JB ((g : ℕ) + 1) =
          Port.injection ![⟨x₁, 0⟩, ⟨x₃, 0⟩] I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ ((![⟨x₁, 0⟩, ⟨x₃, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₃, 0⟩] : Fin 2 → Port) j).neg) ↔
      TwoPort.cascade P Q V I := by
  constructor
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    have k₁ : JA 0 = I 0 := by
      simpa [injection_two, h₁.symm, h₁₂.symm, h₁₃.symm] using kcl_at hkcl h₁ l₁
    have k₂ : JA 1 + JB 0 = 0 := by
      simpa [injection_two, h₂.symm, h₁₂, h₂₃.symm] using kcl_at hkcl h₂ l₂
    have k₃ : JB 1 = I 1 := by
      simpa [injection_two, h₃.symm, h₁₃, h₂₃] using kcl_at hkcl h₃ l₃
    refine ⟨potential Φ x₂, JA 1, ?_, ?_⟩
    · convert hJA using 1
      · ext j
        fin_cases j <;> simp [hV, Netlist.potential_zero]
      · ext j
        fin_cases j <;> simp [k₁]
    · convert hJB using 1
      · ext j
        fin_cases j <;> simp [hV, Netlist.potential_zero]
      · ext j
        fin_cases j <;> simp [k₃, eq_neg_of_add_eq_zero_right k₂]
  · rintro ⟨v, i, hP, hQ⟩
    obtain ⟨Φ, hΦ⟩ := exists_potential_on Nn [(x₁, V 0), (x₂, v), (x₃, V 1)]
      (by simp [h₁, h₂, h₃])
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨l₁, l₂, l₃⟩)
      (by simp [h₁₂, h₁₃, h₂₃])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨p₁, p₂, p₃⟩ := hΦ
    refine ⟨Φ, ![I 0, i], ![-i, I 1], ?_, ?_, fun g => ?_, fun j => ?_⟩
    · convert hP using 1
      ext j
      fin_cases j <;> simp [p₁, p₂, Netlist.potential_zero]
    · convert hQ using 1
      ext j
      fin_cases j <;> simp [p₂, p₃, Netlist.potential_zero]
    · simp only [injection_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · fin_cases j <;> simp [p₁, p₃, Netlist.potential_zero]

/-- **The parallel connection from a join at two nodes**, the step shared by the DC and phasor
parallel theorems. -/
private theorem join_iff_parallelConn {K : Type*} [Field K] [CharZero K] {Nn x₁ x₂ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₁₂ : x₁ ≠ x₂) (l₁ : x₁ ≤ Nn) (l₂ : x₂ ≤ Nn)
    (P Q : (Fin 2 → K) → (Fin 2 → K) → Prop) (V I : Fin 2 → K) :
    (∃ (Φ : Fin Nn → K) (JA JB : Fin 2 → K),
      P (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) JA ∧
      Q (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) JB ∧
      (∀ g : Fin Nn, Port.injection ![⟨x₁, 0⟩, ⟨x₂, 0⟩] JA ((g : ℕ) + 1) +
        Port.injection ![⟨x₁, 0⟩, ⟨x₂, 0⟩] JB ((g : ℕ) + 1) =
          Port.injection ![⟨x₁, 0⟩, ⟨x₂, 0⟩] I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) ↔
      parallelConn P Q V I := by
  constructor
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    have k₁ : JA 0 + JB 0 = I 0 := by
      simpa [injection_two, h₁.symm, h₁₂.symm] using kcl_at hkcl h₁ l₁
    have k₂ : JA 1 + JB 1 = I 1 := by
      simpa [injection_two, h₂.symm, h₁₂] using kcl_at hkcl h₂ l₂
    have hV' : (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) = V :=
      funext fun j => (hV j).symm
    refine ⟨JA, JB, hV' ▸ hJA, hV' ▸ hJB, funext fun j => ?_⟩
    fin_cases j
    · exact k₁.symm
    · exact k₂.symm
  · rintro ⟨I₁, I₂, hP, hQ, rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_potential_on Nn [(x₁, V 0), (x₂, V 1)]
      (by simp [h₁, h₂])
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨l₁, l₂⟩)
      (by simp [h₁₂])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨p₁, p₂⟩ := hΦ
    have hV' : (fun j => potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).pos -
        potential Φ ((![⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 2 → Port) j).neg) = V := by
      ext j
      fin_cases j <;> simp [p₁, p₂, Netlist.potential_zero]
    refine ⟨Φ, I₁, I₂, hV' ▸ hP, hV' ▸ hQ, fun g => ?_, fun j => ?_⟩
    · simp only [injection_two, Pi.add_apply]
      ring
    · rw [← hV']

/-- **The cascade connection of two netlists.** Two parts with ports referenced to the ground, the
second port of the first (at node `x₂`) wired to the first port of the second: the joined netlist,
with ports at `x₁` and `x₃`, has the DC port behaviour of the cascade of the parts' behaviours. No
condition on the parts is needed beyond the ground reference: the current returning from each
port flows through the common ground. -/
theorem dcPortBehavior_eq_cascade (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ x₃ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₂, 0⟩, ⟨x₃, 0⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, 0⟩, ⟨x₃, 0⟩] u =
      TwoPort.cascade
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have hGt := endpoints_of_mem (hgr p) (hgr q) hA hB (G := ![⟨x₁, 0⟩, ⟨x₃, 0⟩]) fun j x hx hx0 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    fin_cases j <;> rcases hx with rfl | rfl <;> first | exact absurd rfl hx0 |
      simp [Fin.exists_fin_two]
  funext V I
  exact propext <| (dcPortBehavior_iff_two h hpq hall hgr hA hB hGt V I).trans
    (join_iff_cascade h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (le_of_rename h hA 0).1 (le_of_rename h hA 1).1
      (le_of_rename h hB 1).1 _ _ V I)

/-- **The series connection of two netlists, the second turned upside down.** The first part's
ports are referenced to the ground at their negative terminals (positive terminals `x₁`, `x₂`),
the second part's at their positive terminals (negative terminals `y₁`, `y₂`); the common
terminals meet at the ground. The joined netlist, with ports `(x₁, y₁)` and `(x₂, y₂)`, has the
DC port behaviour of the series connection of the parts' behaviours. -/
theorem dcPortBehavior_eq_seriesConn (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hxx : x₁ ≠ x₂) (hyy : y₁ ≠ y₂) (h₁₁ : x₁ ≠ y₁) (h₁₂ : x₁ ≠ y₂) (h₂₁ : x₂ ≠ y₁)
    (h₂₂ : x₂ ≠ y₂)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨0, y₁⟩, ⟨0, y₂⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, y₁⟩, ⟨x₂, y₂⟩] u =
      seriesConn
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have hGt := endpoints_of_mem (hgr p) (hgr q) hA hB (G := ![⟨x₁, y₁⟩, ⟨x₂, y₂⟩]) fun j x hx _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    fin_cases j <;> rcases hx with rfl | rfl <;> simp [Fin.exists_fin_two]
  funext V I
  refine propext <| (dcPortBehavior_iff_two h hpq hall hgr hA hB hGt V I).trans ⟨?_, ?_⟩
  · rintro ⟨Φ, JA, JB, hJA, hJB, hkcl, hV⟩
    have eA : JA = I := funext fun j => by
      fin_cases j
      · simpa [injection_two, hx₁.symm, hxx.symm, h₁₁.symm, h₁₂.symm] using
          kcl_at hkcl hx₁ (le_of_rename h hA 0).1
      · simpa [injection_two, hx₂.symm, hxx, h₂₁.symm, h₂₂.symm] using
          kcl_at hkcl hx₂ (le_of_rename h hA 1).1
    have eB : JB = I := funext fun j => by
      fin_cases j
      · simpa [injection_two, hy₁.symm, h₁₁, h₂₁, hyy.symm] using
          kcl_at hkcl hy₁ (le_of_rename h hB 0).2
      · simpa [injection_two, hy₂.symm, h₁₂, h₂₂, hyy] using
          kcl_at hkcl hy₂ (le_of_rename h hB 1).2
    refine ⟨_, _, eA ▸ hJA, eB ▸ hJB, ?_⟩
    ext j
    fin_cases j <;> simp [hV, Netlist.potential_zero] <;> ring
  · rintro ⟨VA, VB, hP, hQ, rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_potential_on N.netlist.nodes
      [(x₁, VA 0), (x₂, VA 1), (y₁, -VB 0), (y₂, -VB 1)]
      (by simp [hx₁, hx₂, hy₁, hy₂])
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(le_of_rename h hA 0).1, (le_of_rename h hA 1).1,
          (le_of_rename h hB 0).2, (le_of_rename h hB 1).2⟩)
      (by simp [hxx, h₁₁, h₁₂, h₂₁, h₂₂, hyy])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨p₁, p₂, p₃, p₄⟩ := hΦ
    refine ⟨Φ, I, I, ?_, ?_, fun g => ?_, fun j => ?_⟩
    · convert hP using 1
      ext j
      fin_cases j <;> simp [p₁, p₂, Netlist.potential_zero]
    · convert hQ using 1
      ext j
      fin_cases j <;> simp [p₃, p₄, Netlist.potential_zero]
    · simp only [injection_two]
      ring
    · fin_cases j <;> simp [p₁, p₂, p₃, p₄]

/-- **Series wiring under Brune's condition.** Two parts wired in series: the first part's port `j`
from `x j` to `z j`, the second's from `z j` to `y j`, the joined netlist's port `j` from `x j`
to `y j` (the `y j` may coincide, or be the ground). If the wiring keeps the port currents paired
(`Paired`), the DC port behaviour of the joined netlist is contained in the series connection of
the parts' behaviours. -/
theorem dcPortBehavior_le_seriesConn_of_paired (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q)
    {ports : Fin D.parts.length → Fin 2 → Port}
    (hports : ∀ r j, (ports r j).check (D.part r).netlist = true) {x y z : Fin 2 → ℕ}
    (hx : x 0 ≠ x 1) (hz : z 0 ≠ z 1) (hx0 : ∀ j, x j ≠ 0) (hz0 : ∀ j, z j ≠ 0)
    (hxy : ∀ j j', x j ≠ y j') (hxz : ∀ j j', x j ≠ z j') (hzy : ∀ j j', z j ≠ y j')
    (hA : (fun j => (ports p j).rename (D.part p).node) = fun j => ⟨x j, z j⟩)
    (hB : (fun j => (ports q j).rename (D.part q).node) = fun j => ⟨z j, y j⟩)
    {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired (m := fun _ => 2) N D ports (fun j => ⟨x j, y j⟩) u) (V I : Fin 2 → ℝ)
    (hVI : N.netlist.DCPortBehavior (fun j => ⟨x j, y j⟩) u V I) :
    seriesConn
      ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
      ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0))
      V I := by
  have hG : ∀ j, (⟨x j, y j⟩ : Port).check N.netlist = true := fun j => by
    simp [Port.check, (le_of_rename h hA j).1, (le_of_rename h hB j).2]
  obtain ⟨Φ, JA, JB, hP, hQ, hkcl, hV⟩ :=
    exists_of_paired_two h hpq hall hports hA hB hG hpaired hVI
  have kx : ∀ j, JA j = I j := fun j => by
    have k := kcl_at hkcl (hx0 j) (le_of_rename h hA j).1
    rw [injection_eq_of_pos _ (fun j' => fin2_eq_iff hx j' j) (fun j' => (hxz j j').symm),
      Port.injection_eq_zero _ (fun j' => ⟨(hxz j j').symm, (hxy j j').symm⟩),
      injection_eq_of_pos _ (fun j' => fin2_eq_iff hx j' j) (fun j' => (hxy j j').symm)] at k
    linarith
  have kz : ∀ j, JB j = JA j := fun j => by
    have k := kcl_at hkcl (hz0 j) (le_of_rename h hA j).2
    rw [injection_eq_of_neg _ (fun j' => fin2_eq_iff hz j' j) (fun j' => hxz j' j),
      injection_eq_of_pos _ (fun j' => fin2_eq_iff hz j' j) (fun j' => (hzy j j').symm),
      Port.injection_eq_zero _ (fun j' => ⟨hxz j' j, (hzy j j').symm⟩)] at k
    linarith
  have eP : JA = I := funext kx
  have eQ : JB = I := funext fun j => (kz j).trans (kx j)
  refine ⟨_, _, eP ▸ hP, eQ ▸ hQ, ?_⟩
  ext j
  simp [hV]

/-- **Parallel wiring under Brune's condition.** Two parts wired in parallel at the same ports, port
`j` from `x j` to `z j` (the `z j` may be shared, or the ground). If the wiring keeps the port
currents paired (`Paired`), the DC port behaviour of the joined netlist is contained in the
parallel connection of the parts' behaviours. -/
theorem dcPortBehavior_le_parallelConn_of_paired (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q)
    {ports : Fin D.parts.length → Fin 2 → Port}
    (hports : ∀ r j, (ports r j).check (D.part r).netlist = true) {x z : Fin 2 → ℕ}
    (hx : x 0 ≠ x 1) (hx0 : ∀ j, x j ≠ 0) (hxz : ∀ j j', x j ≠ z j')
    (hA : (fun j => (ports p j).rename (D.part p).node) = fun j => ⟨x j, z j⟩)
    (hB : (fun j => (ports q j).rename (D.part q).node) = fun j => ⟨x j, z j⟩)
    {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired (m := fun _ => 2) N D ports (fun j => ⟨x j, z j⟩) u) (V I : Fin 2 → ℝ)
    (hVI : N.netlist.DCPortBehavior (fun j => ⟨x j, z j⟩) u V I) :
    parallelConn
      ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
      ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0))
      V I := by
  have hG : ∀ j, (⟨x j, z j⟩ : Port).check N.netlist = true := fun j => by
    simp [Port.check, (le_of_rename h hA j).1, (le_of_rename h hA j).2]
  obtain ⟨Φ, JA, JB, hP, hQ, hkcl, hV⟩ :=
    exists_of_paired_two h hpq hall hports hA hB hG hpaired hVI
  have kx : ∀ j, JA j + JB j = I j := fun j => by
    have k := kcl_at hkcl (hx0 j) (le_of_rename h hA j).1
    rwa [injection_eq_of_pos _ (fun j' => fin2_eq_iff hx j' j) (fun j' => (hxz j j').symm),
      injection_eq_of_pos _ (fun j' => fin2_eq_iff hx j' j) (fun j' => (hxz j j').symm),
      injection_eq_of_pos _ (fun j' => fin2_eq_iff hx j' j) (fun j' => (hxz j j').symm)] at k
  have hV' : (fun j => potential Φ ((⟨x j, z j⟩ : Port)).pos -
      potential Φ ((⟨x j, z j⟩ : Port)).neg) = V := funext fun j => (hV j).symm
  exact ⟨JA, JB, hV' ▸ hP, hV' ▸ hQ, funext fun j => (kx j).symm⟩

/-- **The parallel connection of two netlists referenced to a common ground.** Two parts whose
ports are referenced to the ground, wired terminal to terminal at nodes `x₁` and `x₂`: the joined
netlist, with its ports at the same nodes, has the DC port behaviour of the parallel connection
of the parts' behaviours. No condition on the parts is needed beyond the ground reference
(`paired_of_groundReferenced`). -/
theorem dcPortBehavior_eq_parallelConn (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₁₂ : x₁ ≠ x₂)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (u : Fin N.netlist.inputs → ℝ) :
    N.netlist.DCPortBehavior ![⟨x₁, 0⟩, ⟨x₂, 0⟩] u =
      parallelConn
        ((D.part p).netlist.DCPortBehavior (ports p) ((D.part p).inputSignal (fun _ => u) 0))
        ((D.part q).netlist.DCPortBehavior (ports q) ((D.part q).inputSignal (fun _ => u) 0)) := by
  have hGt := endpoints_of_mem (hgr p) (hgr q) hA hB (G := ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    fun j x hx _ => .inl ⟨j, by simpa [eq_comm] using hx⟩
  funext V I
  exact propext <| (dcPortBehavior_iff_two h hpq hall hgr hA hB hGt V I).trans
    (join_iff_parallelConn h₁ h₂ h₁₂ (le_of_rename h hA 0).1 (le_of_rename h hA 1).1 _ _ V I)

/-! ### The phasor semantics -/

/-- The phasor port behaviour of a joined netlist of two parts referenced to the ground, with the
renamed ports `A` and `B` of the parts (the phasor counterpart of `dcPortBehavior_iff_two`). -/
private theorem phasorPortBehavior_iff_two (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {A B : Fin 2 → Port}
    (hA : (fun j => (ports p j).rename (D.part p).node) = A)
    (hB : (fun j => (ports q j).rename (D.part q).node) = B) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ r, ∃ t ∈ (D.part r).terminals, (D.part r).node t = x) (s : ℂ) (V I : Fin n → ℂ) :
    N.netlist.PhasorPortBehavior G s V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℂ) (JA JB : Fin 2 → ℂ),
      (D.part p).netlist.PhasorPortBehavior (ports p) s
        (fun j => potential Φ (A j).pos - potential Φ (A j).neg) JA ∧
      (D.part q).netlist.PhasorPortBehavior (ports q) s
        (fun j => potential Φ (B j).pos - potential Φ (B j).neg) JB ∧
      (∀ g : Fin N.netlist.nodes, Port.injection A JA ((g : ℕ) + 1) +
        Port.injection B JB ((g : ℕ) + 1) = Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  rw [phasorPortBehavior_iff_of_groundReferenced (m := fun _ => 2) h hGt hgr]
  exact exists_two_iff hpq hall (fun r => (D.part r).netlist.PhasorPortBehavior (ports r) s) hA hB
    V I

/-- **The cascade connection of two netlists, at every complex frequency** (the phasor counterpart
of `dcPortBehavior_eq_cascade`). Two parts with ports referenced to the ground, the second port
of the first (at node `x₂`) wired to the first port of the second: at every `s`, the joined
netlist, with ports at `x₁` and `x₃`, has the phasor port behaviour of the cascade of the parts'
phasor port behaviours. Brune's condition holds at every `s` by the ground reference
(`phasorPaired_of_groundReferenced`). -/
theorem phasorPortBehavior_iff_cascade (h : D.check N = true)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ x₃ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₂, 0⟩, ⟨x₃, 0⟩])
    (s : ℂ) (V I : Fin 2 → ℂ) :
    N.netlist.PhasorPortBehavior ![⟨x₁, 0⟩, ⟨x₃, 0⟩] s V I ↔
      TwoPort.cascade ((D.part p).netlist.PhasorPortBehavior (ports p) s)
        ((D.part q).netlist.PhasorPortBehavior (ports q) s) V I := by
  have hpq : p ≠ q := by
    rintro rfl
    have := congrFun (hA.symm.trans hB) 0
    simp only [Matrix.cons_val_zero, Port.mk.injEq, and_true] at this
    exact h₁₂ this
  have hGt := endpoints_of_mem (hgr p) (hgr q) hA hB (G := ![⟨x₁, 0⟩, ⟨x₃, 0⟩]) fun j x hx hx0 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    fin_cases j <;> rcases hx with rfl | rfl <;> first | exact absurd rfl hx0 |
      simp [Fin.exists_fin_two]
  exact (phasorPortBehavior_iff_two h hpq hall hgr hA hB hGt s V I).trans
    (join_iff_cascade h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (le_of_rename h hA 0).1 (le_of_rename h hA 1).1
      (le_of_rename h hB 1).1 _ _ V I)

/-- **The parallel connection of two netlists referenced to a common ground, at every complex
frequency** (the phasor counterpart of `dcPortBehavior_eq_parallelConn`). -/
theorem phasorPortBehavior_iff_parallelConn (h : D.check N = true) (hpq : p ≠ q)
    (hall : ∀ r, r = p ∨ r = q) {ports : Fin D.parts.length → Fin 2 → Port}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r)) {x₁ x₂ : ℕ}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₁₂ : x₁ ≠ x₂)
    (hA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (s : ℂ) (V I : Fin 2 → ℂ) :
    N.netlist.PhasorPortBehavior ![⟨x₁, 0⟩, ⟨x₂, 0⟩] s V I ↔
      parallelConn ((D.part p).netlist.PhasorPortBehavior (ports p) s)
        ((D.part q).netlist.PhasorPortBehavior (ports q) s) V I := by
  have hGt := endpoints_of_mem (hgr p) (hgr q) hA hB (G := ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    fun j x hx _ => .inl ⟨j, by simpa [eq_comm] using hx⟩
  exact (phasorPortBehavior_iff_two h hpq hall hgr hA hB hGt s V I).trans
    (join_iff_parallelConn h₁ h₂ h₁₂ (le_of_rename h hA 0).1 (le_of_rename h hA 1).1 _ _ V I)

end TwoParts

end Cslib.Electrical.Text.Decomposition
