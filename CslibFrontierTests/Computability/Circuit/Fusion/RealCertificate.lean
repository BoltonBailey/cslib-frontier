/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate module)

import CslibFrontier.Computability.Circuit.Fusion.RealCertificate
import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
import Mathlib.Tactic.FinCases

/-!
# Checked Non-Vacuity Witnesses for `Fusion.RealCertificate`

Ordinary-`import` client tests exercising concrete finite witnesses for `TriangleDagProtocol` ↔
`MonRealDAG`, `TrianglePairCover` extraction and `RealProtocol` compilation
(`exists_realProtocol_local_exceedsAt` and `exists_realProtocol_exceedsAt`) on `MAJ_3`,
general real-halfspace semantic interpolation
(`exists_monRealDAG_of_realTriangle_semanticRefutation`), mixed-assignment Stabbing Planes
`ExceedsAt` extraction (`StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes`),
the `TH_3^4` `2 ≤ length` lower bound via `trianglePairCover_length_one_disjoint`, concrete
instances of all five barriers (`B1` on `XOR_3`, `B2` and `B3` on `AND_3`, an explicit
`IsUltra ∧ IsExact` 2-of-3 majority witness on `XOR_3` defeated by `B4` and instantiating `B5b`
over `ℝ`, and `B5a` over `ℝ`), and a reduced-axiom guard on
`exists_two_realTriangles_inter_not_realTriangle`.
-/

namespace CslibFrontierTests.Computability.Circuit.Fusion.RealCertificate

open Finset Cslib Cslib.Communication Cslib.Circuits Cslib.Circuits.Fusion Cslib.Logic.PL

/-- Concrete `MAJ_3` round-trip witness: a `MonRealDAG 3 ℤ` of `binCount = 2` compiles to a
2-inner-node `TriangleDagProtocol` solving `ExceedsAt`, back to a separating `MonRealDAG` with
`binCount ≤ 2`, extracts a `TrianglePairCover` of length `2`, and compiles over `ℝ` to an
Alice-local `RealProtocol` of depth `≤ 4` and a public-leaf `RealProtocol` of depth `≤ 6`. -/
example :
    let maj3Set : Set (BitString 3) :=
      {x | 2 ≤ (univ.filter fun i : Fin 3 => x i = true).card}
    ∃ (P : TriangleDagProtocol (BitString 3) (BitString 3) (Fin 3) ℤ 2)
      (D' : CuttingPlanes.MonRealDAG 3 (WithBot (WithTop ℤ)))
      (tau : WithBot (WithTop ℤ))
      (cov : TrianglePairCover maj3Set (fun i => {x : BitString 3 | x i = true}) ℤ)
      (Ploc : StabbingPlanes.RealProtocol (BitString 3) (BitString 3) (BitString 3 → Fin 3))
      (Ppub : StabbingPlanes.RealProtocol (BitString 3) (BitString 3) (Fin 3)),
      maj3Set.Nonempty ∧ maj3Setᶜ.Nonempty ∧
      P.Solves ExceedsAt maj3Set maj3Setᶜ ∧
      D'.binCount ≤ 2 ∧
      cov.pairs.length = 2 ∧
      Ploc.depth ≤ 4 ∧
      (∀ x ∈ maj3Set, ∀ y ∈ maj3Setᶜ, ExceedsAt x y (Ploc.run x y x)) ∧
      Ppub.depth ≤ 6 ∧
      Ppub.Solves ExceedsAt maj3Set maj3Setᶜ ∧
      (∀ x ∈ maj3Set, tau ≤ D'.eval x) ∧
      (∀ y ∈ maj3Setᶜ, D'.eval y < tau) := by
  intro maj3Set
  let D : CuttingPlanes.MonRealDAG 3 ℤ :=
    { size := 5
      hPos := by decide
      gates := fun t =>
        if ht0 : t.val = 0 then .var 0 0 1 (by omega)
        else if ht1 : t.val = 1 then .var 1 0 1 (by omega)
        else if ht2 : t.val = 2 then .var 2 0 1 (by omega)
        else if ht3 : t.val = 3 then
          .bin ⟨0, by omega⟩ ⟨1, by omega⟩ (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
        else
          .bin ⟨3, by have := t.isLt; omega⟩ ⟨2, by have := t.isLt; omega⟩ (· + ·)
            (fun _ _ _ _ ha hb => add_le_add ha hb) }
  have hbin : D.binCount = 2 := rfl
  have heval : ∀ z : BitString 3,
      D.eval z = (if z 0 then 1 else 0) + (if z 1 then 1 else 0) + (if z 2 then 1 else 0) := by
    intro z
    unfold CuttingPlanes.MonRealDAG.eval
    have h4 : D.evalWire z ⟨4, by decide⟩ =
        D.evalWire z ⟨3, by decide⟩ + D.evalWire z ⟨2, by decide⟩ :=
      D.evalWire_bin z ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ _ _ rfl
    have h3 : D.evalWire z ⟨3, by decide⟩ =
        D.evalWire z ⟨0, by decide⟩ + D.evalWire z ⟨1, by decide⟩ :=
      D.evalWire_bin z ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ rfl
    have h0 : D.evalWire z ⟨0, by decide⟩ = if z 0 then 1 else 0 :=
      D.evalWire_var z ⟨0, by decide⟩ 0 0 1 (by omega) rfl
    have h1 : D.evalWire z ⟨1, by decide⟩ = if z 1 then 1 else 0 :=
      D.evalWire_var z ⟨1, by decide⟩ 1 0 1 (by omega) rfl
    have h2 : D.evalWire z ⟨2, by decide⟩ = if z 2 then 1 else 0 :=
      D.evalWire_var z ⟨2, by decide⟩ 2 0 1 (by omega) rfl
    change D.evalWire z ⟨4, by decide⟩ = _
    rw [h4, h3, h0, h1, h2]
  have hsep : ∀ x ∈ maj3Set, ∀ y ∈ maj3Setᶜ, D.eval y < D.eval x := by
    intro x hx y hy
    change 2 ≤ (univ.filter fun i : Fin 3 => x i = true).card at hx
    change ¬ (2 ≤ (univ.filter fun i : Fin 3 => y i = true).card) at hy
    rw [heval x, heval y]
    revert hx hy
    revert x y
    decide
  obtain ⟨P₀, hP₀⟩ := exists_triangleDagProtocol_of_monRealDAG D hsep
  let P : TriangleDagProtocol (BitString 3) (BitString 3) (Fin 3) ℤ 2 := hbin ▸ P₀
  have hP : P.Solves ExceedsAt maj3Set maj3Setᶜ := by
    dsimp only [P]
    cases hbin
    exact hP₀
  obtain ⟨D', tau, hbin', hA', hB'⟩ := P.exists_monRealDAG hP
  let cov := TrianglePairCover.ofMonRealDAG D (fun x hx y hy hle =>
    not_lt_of_ge hle (hsep x hx y hy))
  have hcov_len : cov.pairs.length = 2 := (TrianglePairCover.length_ofMonRealDAG D _).trans hbin
  let mapTri (T : RealTriangle maj3Set ↥(maj3Setᶜ) ℤ) : RealTriangle maj3Set ↥(maj3Setᶜ) ℝ :=
    ⟨fun x => (T.alice x : ℝ), fun y => (T.bob y : ℝ)⟩
  let covR : TrianglePairCover maj3Set (fun i => {x : BitString 3 | x i = true}) ℝ
      Semifilter.IsUltra :=
    { pairs := cov.pairs.map fun p => ⟨mapTri p.leftTri, mapTri p.rightTri⟩
      isCover := fun w hp => by
        refine cov.isCover ⟨w.point, w.filter, trivial, w.above⟩ fun p hpZ => ?_
        let pR : TrianglePair maj3Set ↥(maj3Setᶜ) ℝ := ⟨mapTri p.leftTri, mapTri p.rightTri⟩
        have hpR : pR ∈ cov.pairs.map (fun q => ⟨mapTri q.leftTri, mapTri q.rightTri⟩) :=
          List.mem_map_of_mem hpZ
        have hfp : pR.fiberPair w.point = p.fiberPair w.point :=
          Prod.ext (Set.ext fun _ => Int.cast_le) (Set.ext fun _ => Int.cast_le)
        exact hfp ▸ hp pR hpR }
  have hcovR_len : covR.pairs.length = 2 := (List.length_map _).trans hcov_len
  obtain ⟨Ploc, hdLoc, hLoc⟩ := covR.exists_realProtocol_local_exceedsAt (by omega)
  obtain ⟨Ppub, hdPub, hPub⟩ := covR.exists_realProtocol_exceedsAt (by omega)
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hne1 : maj3Set.Nonempty := ⟨fun _ => true, by decide⟩
  have hne0 : maj3Setᶜ.Nonempty := ⟨fun _ => false, by decide⟩
  exact ⟨P, D', tau, cov, Ploc, Ppub, hne1, hne0, hP, hbin', hcov_len,
    by omega, hLoc, by omega, hPub, hA', hB'⟩

/-- Concrete `exists_monRealDAG_of_realTriangle_semanticRefutation` witness on `OR_2` (`m = 2`,
`Y = Bool`, `Z = Unit`, `V = ℤ`, `k = 5`): two private-dependent `𝒜`-axioms `(x₀ ∨ y)` and
`(x₁ ∨ ¬y)` resolve against `ℬ = {¬x₀ ∧ ¬x₁}` via explicit integer complement triangles,
separating both unit-weight `OR_2` witnesses `(1, 0)` and `(0, 1)` from `(0, 0)` with
`C.binCount ≤ 5`. -/
example :
    let A₀ : Set (Fin 2 ⊕ Bool → Bool) := {σ | σ (.inl 0) = true ∨ σ (.inr false) = true}
    let A₁ : Set (Fin 2 ⊕ Bool → Bool) := {σ | σ (.inl 1) = true ∨ σ (.inr false) = false}
    let B₀ : Set (Fin 2 ⊕ Unit → Bool) := {τ | τ (.inl 0) = false ∧ τ (.inl 1) = false}
    let 𝒜 : Set (Set (Fin 2 ⊕ Bool → Bool)) := {A₀, A₁}
    let ℬ : Set (Set (Fin 2 ⊕ Unit → Bool)) := {B₀}
    (SemanticDerivation.Models 𝒜).Nonempty ∧
    (SemanticDerivation.Models ℬ).Nonempty ∧
    ∃ (C : CuttingPlanes.MonRealDAG 2 (WithBot (WithTop ℤ)))
      (tau : WithBot (WithTop ℤ)),
      C.binCount ≤ 5 ∧
      tau ≤ C.eval (fun i => decide (i = 0)) ∧
      tau ≤ C.eval (fun i => decide (i = 1)) ∧
      C.eval (fun _ => false) < tau := by
  intro A₀ A₁ B₀ 𝒜 ℬ
  let D : Fin 5 → Set (Fin 2 ⊕ (Bool ⊕ Unit) → Bool)
    | ⟨0, _⟩ => SemanticDerivation.leftCylinder A₀
    | ⟨1, _⟩ => SemanticDerivation.leftCylinder A₁
    | ⟨2, _⟩ => {σ | σ (.inl 0) = true ∨ σ (.inl 1) = true}
    | ⟨3, _⟩ => SemanticDerivation.rightCylinder B₀
    | ⟨4, _⟩ => ∅
  let tri : Fin 5 → RealTriangle ((Fin 2 → Bool) × (Bool → Bool))
      ((Fin 2 → Bool) × (Unit → Bool)) ℤ
    | ⟨0, _⟩ => ⟨fun a => if a.snd false then 0 else 1, fun _ => 0⟩
    | ⟨1, _⟩ => ⟨fun a => if a.snd false then 1 else 0, fun _ => 0⟩
    | ⟨2, _⟩ => ⟨fun _ => 1, fun _ => 0⟩
    | ⟨3, _⟩ => ⟨fun _ => 0, fun _ => 0⟩
    | ⟨4, _⟩ => ⟨fun _ => 1, fun _ => 0⟩
  have hRef : IsSemanticRefutation (SemanticDerivation.initSets 𝒜 ℬ) D := by
    refine ⟨fun j => ?_, ⟨4, by decide⟩, rfl⟩
    fin_cases j
    · exact Or.inl (Or.inl ⟨A₀, Or.inl rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨A₁, Or.inr rfl, rfl⟩)
    · refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩)
      rintro σ ⟨h0, h1⟩
      change (σ (.inl 0) = true ∨ σ (.inr (.inl false)) = true) at h0
      change (σ (.inl 1) = true ∨ σ (.inr (.inl false)) = false) at h1
      cases hq : σ (.inr (.inl false))
      · rcases h0 with hx0 | hqf
        · exact Or.inl hx0
        · rw [hq] at hqf; cases hqf
      · rcases h1 with hx1 | hqt
        · exact Or.inr hx1
        · rw [hq] at hqt; cases hqt
    · exact Or.inl (Or.inr ⟨B₀, rfl, rfl⟩)
    · refine Or.inr (Or.inr ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide, ?_⟩)
      rintro σ ⟨h2, h3⟩
      change (σ (.inl 0) = false ∧ σ (.inl 1) = false) at h3
      rcases h2 with hx0 | hx1
      · rw [h3.1] at hx0; cases hx0
      · rw [h3.2] at hx1; cases hx1
  have htri : ∀ j a b, a ∈ SemanticDerivation.Models 𝒜 →
      b ∈ SemanticDerivation.Models ℬ →
      ((tri j).mem a b ↔ ¬ SemanticDerivation.MemRight (D j) a b) := by
    intro j a b _ hb
    obtain ⟨hb0, hb1⟩ : b.fst 0 = false ∧ b.fst 1 = false := hb B₀ rfl
    fin_cases j
    · dsimp only [tri, D, RealTriangle.mem, SemanticDerivation.MemRight,
        SemanticDerivation.leftCylinder]
      change (0 : ℤ) < (if a.snd false then 0 else 1) ↔
        ¬ (b.fst 0 = true ∨ a.snd false = true)
      rw [hb0]
      cases a.snd false <;> decide
    · dsimp only [tri, D, RealTriangle.mem, SemanticDerivation.MemRight,
        SemanticDerivation.leftCylinder]
      change (0 : ℤ) < (if a.snd false then 1 else 0) ↔
        ¬ (b.fst 1 = true ∨ a.snd false = false)
      rw [hb1]
      cases a.snd false <;> decide
    · dsimp only [tri, D, RealTriangle.mem, SemanticDerivation.MemRight]
      change (0 : ℤ) < 1 ↔ ¬ (b.fst 0 = true ∨ b.fst 1 = true)
      rw [hb0, hb1]; decide
    · dsimp only [tri, D, RealTriangle.mem, SemanticDerivation.MemRight,
        SemanticDerivation.rightCylinder]
      change (0 : ℤ) < 0 ↔ ¬ (b.fst 0 = false ∧ b.fst 1 = false)
      rw [hb0, hb1]; decide
    · dsimp only [tri, D, RealTriangle.mem, SemanticDerivation.MemRight]
      change (0 : ℤ) < 1 ↔ ¬ False
      decide
  have hleaf : ∀ j S, S ∈ 𝒜 → SemanticDerivation.leftCylinder S = D j →
      ∃ e : Fin 2, ∀ a ∈ SemanticDerivation.Models 𝒜,
        ∀ b ∈ SemanticDerivation.Models ℬ,
          (tri j).mem a b → ExceedsAt a.fst b.fst e := by
    intro j S hS hcyl
    fin_cases j
    · refine ⟨0, fun a ha b hb hmem => ?_⟩
      have hqf : a.snd false = false := by
        change (0 : ℤ) < (if a.snd false = true then 0 else 1) at hmem
        by_contra hqt
        rw [ite_eq_left (Bool.eq_true_of_not_eq_false hqt)] at hmem
        omega
      have hA0 : a.fst 0 = true ∨ a.snd false = true := ha A₀ (Or.inl rfl)
      have hb0 : b.fst 0 = false := (hb B₀ rfl).1
      exact ⟨hA0.resolve_right (by rw [hqf]; decide), hb0⟩
    · refine ⟨1, fun a ha b hb hmem => ?_⟩
      have hqt : a.snd false = true := by
        change (0 : ℤ) < (if a.snd false = true then 1 else 0) at hmem
        by_contra hqf
        rw [ite_eq_right hqf] at hmem
        omega
      have hA1 : a.fst 1 = true ∨ a.snd false = false := ha A₁ (Or.inr rfl)
      have hb1 : b.fst 1 = false := (hb B₀ rfl).2
      exact ⟨hA1.resolve_right (by rw [hqt]; decide), hb1⟩
    · exfalso
      rcases hS with rfl | rfl
      · have hmem : Sum.elim (fun _ : Fin 2 => false)
            (Sum.elim (fun _ : Bool => true) (fun _ : Unit => false)) ∈
            SemanticDerivation.leftCylinder (Z := Unit) A₀ := Or.inr rfl
        rw [hcyl] at hmem
        exact nomatch hmem
      · have hmem : Sum.elim (fun _ : Fin 2 => false)
            (Sum.elim (fun _ : Bool => false) (fun _ : Unit => false)) ∈
            SemanticDerivation.leftCylinder (Z := Unit) A₁ := Or.inr rfl
        rw [hcyl] at hmem
        exact nomatch hmem
    · exfalso
      have hmem : Sum.elim (fun _ : Fin 2 => true)
          (Sum.elim (fun _ : Bool => true) (fun _ : Unit => false)) ∈
          SemanticDerivation.leftCylinder (Z := Unit) S := by
        rcases hS with rfl | rfl <;> exact Or.inl rfl
      rw [hcyl] at hmem
      exact Bool.noConfusion hmem.1
    · exfalso
      have hmem : Sum.elim (fun _ : Fin 2 => true)
          (Sum.elim (fun _ : Bool => true) (fun _ : Unit => false)) ∈
          SemanticDerivation.leftCylinder (Z := Unit) S := by
        rcases hS with rfl | rfl <;> exact Or.inl rfl
      rw [hcyl] at hmem
      exact hmem
  obtain ⟨C, tau, hbin, hCA, hCB⟩ :=
    exists_monRealDAG_of_realTriangle_semanticRefutation hRef tri htri hleaf
  have ha0 : (fun i : Fin 2 => decide (i = 0), fun _ : Bool => false) ∈
      SemanticDerivation.Models 𝒜 := by
    rintro S (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha1 : (fun i : Fin 2 => decide (i = 1), fun _ : Bool => true) ∈
      SemanticDerivation.Models 𝒜 := by
    rintro S (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hb0 : (fun _ : Fin 2 => false, fun _ : Unit => false) ∈
      SemanticDerivation.Models ℬ := by
    rintro S rfl
    exact ⟨rfl, rfl⟩
  exact ⟨⟨_, ha0⟩, ⟨_, hb0⟩, C, tau, hbin,
    hCA _ _ ha0, hCA _ _ ha1, hCB _ _ hb0⟩

/-- Concrete `StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes` witness (`m = 2`,
`Y = Fin 1`, `Z = Fin 1`): a depth-`1`, size-`3` `StabbingPlanes.Tree` branching on `y₀ ≥ 1` with
multi-clause `FarkasCert` leaves refutes `ΓA = {(x₀ ∨ y₀), (x₁ ∨ ¬y₀)}` vs `ΓB = {¬x₀, ¬x₁}`,
extracting a `RealProtocol` of depth `≤ 2` and leafCount `≤ 6` that outputs coordinate `0` on
`((1, 0), 0)` and coordinate `1` on `((0, 1), 1)`. -/
example :
    let ΓA : CNF (Fin 2 ⊕ Fin 1) :=
      [[(.inl 0, true), (.inr 0, true)], [(.inl 1, true), (.inr 0, false)]]
    let ΓB : CNF (Fin 2 ⊕ Fin 1) :=
      [[(.inl 0, false)], [(.inl 1, false)]]
    let ModA := SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓA})
    let ModB := SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓB})
    ∃ (T : StabbingPlanes.Tree
          (CNF.relabel (Sum.map id Sum.inl) ΓA ++ CNF.relabel (Sum.map id Sum.inr) ΓB) [])
      (P : StabbingPlanes.RealProtocol
          ((Fin 2 → Bool) × (Fin 1 → Bool)) ((Fin 2 → Bool) × (Fin 1 → Bool)) (Fin 2)),
      T.depth = 1 ∧ T.size = 3 ∧
      P.depth ≤ 2 ∧ P.leafCount ≤ 6 ∧
      ModA.Nonempty ∧ ModB.Nonempty ∧
      P.Solves (fun a b e => ExceedsAt a.fst b.fst e) ModA ModB ∧
      P.run (fun i => decide (i = 0), fun _ => false) (fun _ => false, fun _ => false) = 0 ∧
      P.run (fun i => decide (i = 1), fun _ => true) (fun _ => false, fun _ => false) = 1 := by
  intro ΓA ΓB ModA ModB
  let φ : CNF (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) :=
    CNF.relabel (Sum.map id Sum.inl) ΓA ++ CNF.relabel (Sum.map id Sum.inr) ΓB
  let yVar : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) := .inr (.inl 0)
  let aSlab : (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) →₀ ℤ := Finsupp.single yVar 1
  let ctxL : List (Ineq (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))) := [Ineq.mk (-aSlab) 0]
  let ctxR : List (Ineq (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))) := [Ineq.mk aSlab 1]
  have hsum4 : ∀ f : Fin 4 → Ineq (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)),
      (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 :=
    Fin.sum_univ_four
  let certL : StabbingPlanes.FarkasCert (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) φ ctxL :=
    { clauseMul := fun i => if i.val = 0 ∨ i.val = 2 then 1 else 0
      ctxMul := fun _ => 1
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        have htot :
            (∑ i : Fin φ.length,
              (if i.val = 0 ∨ i.val = 2 then 1 else 0) • φ[i].toIneq) +
            (∑ i : Fin ctxL.length, (1 : ℕ) • ctxL[i]) +
            (0 : (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) →₀ ℕ).sum (fun v m => m • Ineq.nonneg v) +
            (0 : (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) →₀ ℕ).sum (fun v m => m • Ineq.leOne v) =
            Ineq.contra := by
          change (∑ i : Fin 4,
              (if i.val = 0 ∨ i.val = 2 then 1 else 0) • φ[i.val].toIneq) +
            (∑ i : Fin 1, (1 : ℕ) • ctxL[i.val]) + _ + _ = _
          rw [hsum4, Fintype.sum_unique, Finsupp.sum_zero_index, Finsupp.sum_zero_index,
            add_zero, add_zero]
          ext v
          · rcases v with x | (y | z)
            · fin_cases x <;>
                simp [φ, ΓA, ΓB, ctxL, aSlab, yVar, CNF.relabel, Clause.relabel,
                  Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
            · fin_cases y
              simp [φ, ΓA, ΓB, ctxL, aSlab, yVar, CNF.relabel, Clause.relabel,
                Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
            · fin_cases z
              simp [φ, ΓA, ΓB, ctxL, aSlab, yVar, CNF.relabel, Clause.relabel,
                Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
          · simp [φ, ΓA, ΓB, ctxL, aSlab, yVar, CNF.relabel, Clause.relabel,
              Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
        exact ⟨congrArg Ineq.coeff htot, by rw [htot]; simp⟩ }
  let certR : StabbingPlanes.FarkasCert (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) φ ctxR :=
    { clauseMul := fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0
      ctxMul := fun _ => 1
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        have htot :
            (∑ i : Fin φ.length,
              (if i.val = 1 ∨ i.val = 3 then 1 else 0) • φ[i].toIneq) +
            (∑ i : Fin ctxR.length, (1 : ℕ) • ctxR[i]) +
            (0 : (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) →₀ ℕ).sum (fun v m => m • Ineq.nonneg v) +
            (0 : (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) →₀ ℕ).sum (fun v m => m • Ineq.leOne v) =
            Ineq.contra := by
          change (∑ i : Fin 4,
              (if i.val = 1 ∨ i.val = 3 then 1 else 0) • φ[i.val].toIneq) +
            (∑ i : Fin 1, (1 : ℕ) • ctxR[i.val]) + _ + _ = _
          rw [hsum4, Fintype.sum_unique, Finsupp.sum_zero_index, Finsupp.sum_zero_index,
            add_zero, add_zero]
          ext v
          · rcases v with x | (y | z)
            · fin_cases x <;>
                simp [φ, ΓA, ΓB, ctxR, aSlab, yVar, CNF.relabel, Clause.relabel,
                  Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
            · fin_cases y
              simp [φ, ΓA, ΓB, ctxR, aSlab, yVar, CNF.relabel, Clause.relabel,
                Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
            · fin_cases z
              simp [φ, ΓA, ΓB, ctxR, aSlab, yVar, CNF.relabel, Clause.relabel,
                Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
          · simp [φ, ΓA, ΓB, ctxR, aSlab, yVar, CNF.relabel, Clause.relabel,
              Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ineq.contra]
        exact ⟨congrArg Ineq.coeff htot, by rw [htot]; simp⟩ }
  let T : StabbingPlanes.Tree φ [] := .branch aSlab 1 (.leaf certL) (.leaf certR)
  have hpos : ∀ c ∈ ΓA, ∀ i : Fin 2, 0 ≤ c.toIneq.coeff (.inl i) := by
    intro c hc i
    simp only [ΓA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> fin_cases i <;>
      simp [Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne]
  have hunit : ∀ c ∈ ΓA, ∀ i₁ i₂ : Fin 2,
      c.toIneq.coeff (.inl i₁) ≠ 0 → c.toIneq.coeff (.inl i₂) ≠ 0 → i₁ = i₂ := by
    intro c hc i₁ i₂ h1 h2
    simp only [ΓA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> fin_cases i₁ <;> fin_cases i₂
    all_goals first
      | rfl
      | (exfalso; revert h1 h2; simp [Clause.toIneq, Literal.toIneq, Ineq.nonneg, Ineq.leOne])
  obtain ⟨P, hdP, hlP, hSolves⟩ :=
    StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes (m := 2) (by decide)
      ΓA ΓB hpos hunit T
  let a₀ : (Fin 2 → Bool) × (Fin 1 → Bool) := (fun i => decide (i = 0), fun _ => false)
  let a₁ : (Fin 2 → Bool) × (Fin 1 → Bool) := (fun i => decide (i = 1), fun _ => true)
  let b₀ : (Fin 2 → Bool) × (Fin 1 → Bool) := (fun _ => false, fun _ => false)
  have ha₀ : a₀ ∈ ModA := by
    rintro _ ⟨c, hc, rfl⟩
    simp only [ΓA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have ha₁ : a₁ ∈ ModA := by
    rintro _ ⟨c, hc, rfl⟩
    simp only [ΓA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hb₀ : b₀ ∈ ModB := by
    rintro _ ⟨c, hc, rfl⟩
    simp only [ΓB, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hex₀ : ExceedsAt a₀.fst b₀.fst (P.run a₀ b₀) := hSolves a₀ ha₀ b₀ hb₀
  have hex₁ : ExceedsAt a₁.fst b₀.fst (P.run a₁ b₀) := hSolves a₁ ha₁ b₀ hb₀
  have hrun₀ : P.run a₀ b₀ = 0 := of_decide_eq_true hex₀.1
  have hrun₁ : P.run a₁ b₀ = 1 := of_decide_eq_true hex₁.1
  have hclog : Nat.clog 2 ΓA.length = 1 := by decide
  have hlenA : ΓA.length = 2 := rfl
  have hTd : T.depth = 1 := rfl
  have hTs : T.size = 3 := rfl
  rw [hTd, hclog] at hdP
  rw [hTs, hlenA] at hlP
  exact ⟨T, P, hTd, hTs, hdP, hlP, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hSolves, hrun₀, hrun₁⟩

/-- Concrete `TH_3^4` non-triviality lower bound: every `Semifilter.IsUltra` `TrianglePairCover`
for `TH_3^4` over `ℤ` has `2 ≤ c.pairs.length`, contrasting with `t = 1` on `TH_2^4`. -/
example :
    let th3_4 : Set (BitString 4) :=
      {x | 3 ≤ (univ.filter fun i : Fin 4 => x i = true).card}
    (∃ c2 : TrianglePairCover {x : BitString 4 | 2 ≤ (univ.filter fun i => x i = true).card}
        (fun i => {x : BitString 4 | x i = true}) ℤ (fun _ => True),
      c2.pairs.length = 1) ∧
    (∀ c3 : TrianglePairCover th3_4 (fun i => {x : BitString 4 | x i = true}) ℤ Semifilter.IsUltra,
      2 ≤ c3.pairs.length) := by
  classical
  intro th3_4
  refine ⟨exists_trianglePairCover_th2_length_one 4, fun c3 => ?_⟩
  by_contra hlt2
  have hne_lit : ∀ (x : th3_4) (i : Fin 4),
      x.val i = true →
      (Subtype.val ⁻¹' {z : BitString 4 | z i = true} : Set ↥(th3_4ᶜ)).Nonempty := by
    have hcard_one : ∀ k : Fin 4,
        ¬ (3 ≤ (univ.filter fun j : Fin 4 => decide (j = k) = true).card) := by decide
    exact fun _ i _ => ⟨⟨fun j => decide (j = i), hcard_one i⟩, decide_eq_true rfl⟩
  have hNotZero : c3.pairs.length ≠ 0 := by
    intro h0
    let x₀ : th3_4 := ⟨fun i => decide (i ≠ 3), by decide⟩
    let y₀ : ↥(th3_4ᶜ) := ⟨fun _ => false, by decide⟩
    let F₀ : Semifilter ↥(th3_4ᶜ) :=
      { toFun := fun s =>
          y₀ ∈ s ∨ ∃ i : Fin 4, x₀.val i = true ∧ {z : ↥(th3_4ᶜ) | z.val i = true} ⊆ s
        monotone' := fun _ _ hst hs => hs.elim (fun h => Or.inl (hst h))
          (fun ⟨i, hi, hsub⟩ => Or.inr ⟨i, hi, hsub.trans hst⟩)
        map_top' := propext ⟨fun _ => trivial, fun _ => Or.inl trivial⟩
        map_bot' := propext ⟨fun h => h.elim id (fun ⟨i, hxi, hsub⟩ => by
          obtain ⟨z, hz⟩ := hne_lit x₀ i hxi; exact hsub hz), False.elim⟩ }
    have hU₀ : F₀.IsUltra := fun s =>
      if hy : y₀ ∈ s then Or.inl (Or.inl hy) else Or.inr (Or.inl hy)
    refine c3.isCover ⟨x₀, F₀, hU₀, fun i hi => Or.inr ⟨i, hi, Set.Subset.refl _⟩⟩ fun p hp => ?_
    rw [List.length_eq_zero_iff.mp h0] at hp
    cases hp
  have h1 : c3.pairs.length = 1 := by omega
  obtain ⟨p, hp_eq⟩ : ∃ p, c3.pairs = [p] := by
    cases hcp : c3.pairs with
    | nil => rw [hcp] at h1; cases h1
    | cons p ps =>
      rw [hcp, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at h1
      subst h1
      exact ⟨p, rfl⟩
  have hp_mem : p ∈ c3.pairs := by rw [hp_eq]; exact List.mem_singleton_self p
  let x₀ : th3_4 := ⟨fun i => decide (i ≠ 3), by decide⟩
  let y01 : ↥(th3_4ᶜ) := ⟨fun i => decide (i = 0 ∨ i = 1), by decide⟩
  let y02 : ↥(th3_4ᶜ) := ⟨fun i => decide (i = 0 ∨ i = 2), by decide⟩
  let y12 : ↥(th3_4ᶜ) := ⟨fun i => decide (i = 1 ∨ i = 2), by decide⟩
  let countIn (s : Set ↥(th3_4ᶜ)) : ℕ :=
    (if y01 ∈ s then 1 else 0) + (if y02 ∈ s then 1 else 0) + (if y12 ∈ s then 1 else 0)
  let Fmaj : Semifilter ↥(th3_4ᶜ) :=
    { toFun := fun s => 2 ≤ countIn s
      monotone' := fun s t hst hs => by
        dsimp only [countIn] at hs ⊢
        have h01 : (if y01 ∈ s then 1 else 0) ≤ (if y01 ∈ t then 1 else 0) := by
          by_cases h : y01 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        have h02 : (if y02 ∈ s then 1 else 0) ≤ (if y02 ∈ t then 1 else 0) := by
          by_cases h : y02 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        have h12 : (if y12 ∈ s then 1 else 0) ≤ (if y12 ∈ t then 1 else 0) := by
          by_cases h : y12 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        omega
      map_top' := propext ⟨fun _ => trivial, fun _ => by
        rw [Set.top_eq_univ]
        dsimp only [countIn]
        rw [ite_eq_left (Set.mem_univ y01), ite_eq_left (Set.mem_univ y02),
          ite_eq_left (Set.mem_univ y12)]
        omega⟩
      map_bot' := propext ⟨fun h => by
        rw [Set.bot_eq_empty] at h
        dsimp only [countIn] at h
        rw [ite_eq_right (Set.notMem_empty y01), ite_eq_right (Set.notMem_empty y02),
          ite_eq_right (Set.notMem_empty y12)] at h
        omega, False.elim⟩ }
  have hUmaj : Fmaj.IsUltra := fun s => by
    change 2 ≤ countIn s ∨ 2 ≤ countIn sᶜ
    dsimp only [countIn]
    by_cases h1' : y01 ∈ s <;> by_cases h2' : y02 ∈ s <;> by_cases h3' : y12 ∈ s <;>
      simp only [Set.mem_compl_iff, h1', h2', h3', not_true_eq_false, not_false_eq_true,
        ↓reduceIte] <;> omega
  have hAboveMaj : ∀ i : Fin 4, x₀.val i = true →
      Fmaj (Subtype.val ⁻¹' {z : BitString 4 | z i = true}) := by
    intro i hxi
    let litSet (k : Fin 4) : Set ↥(th3_4ᶜ) := Subtype.val ⁻¹' {z : BitString 4 | z k = true}
    change 2 ≤ countIn (litSet i)
    fin_cases i
    · have a : y01 ∈ litSet ⟨0, by decide⟩ := rfl
      have b : y02 ∈ litSet ⟨0, by decide⟩ := rfl
      dsimp only [countIn]
      rw [ite_eq_left a, ite_eq_left b]; omega
    · have a : y01 ∈ litSet ⟨1, by decide⟩ := rfl
      have b : y12 ∈ litSet ⟨1, by decide⟩ := rfl
      dsimp only [countIn]
      rw [ite_eq_left a, ite_eq_left b]; omega
    · have a : y02 ∈ litSet ⟨2, by decide⟩ := rfl
      have b : y12 ∈ litSet ⟨2, by decide⟩ := rfl
      dsimp only [countIn]
      rw [ite_eq_left a, ite_eq_left b]; omega
    · exfalso; dsimp only at hxi; revert hxi; decide
  have hDisj := trianglePairCover_length_one_disjoint c3 h1 p hp_mem x₀ (hne_lit x₀)
  refine c3.isCover ⟨x₀, Fmaj, hUmaj, hAboveMaj⟩ fun q hq hL hR => ?_
  rw [hp_eq, List.mem_singleton] at hq
  rw [hq] at hL hR
  change 2 ≤ countIn (p.fiberPair x₀).fst at hL
  change 2 ≤ countIn (p.fiberPair x₀).snd at hR
  exfalso
  dsimp only [countIn] at hL hR
  by_cases a1 : y01 ∈ (p.fiberPair x₀).fst <;> by_cases a2 : y02 ∈ (p.fiberPair x₀).fst <;>
    by_cases a3 : y12 ∈ (p.fiberPair x₀).fst <;>
    by_cases b1 : y01 ∈ (p.fiberPair x₀).snd <;> by_cases b2 : y02 ∈ (p.fiberPair x₀).snd <;>
    by_cases b3 : y12 ∈ (p.fiberPair x₀).snd
  all_goals
    simp only [a1, a2, a3, b1, b2, b3, ↓reduceIte] at hL hR
    first
      | omega
      | (have hmem : y01 ∈ (p.fiberPair x₀).fst ∩ (p.fiberPair x₀).snd := ⟨a1, b1⟩;
         rw [hDisj] at hmem; exact hmem)
      | (have hmem : y02 ∈ (p.fiberPair x₀).fst ∩ (p.fiberPair x₀).snd := ⟨a2, b2⟩;
         rw [hDisj] at hmem; exact hmem)
      | (have hmem : y12 ∈ (p.fiberPair x₀).fst ∩ (p.fiberPair x₀).snd := ⟨a3, b3⟩;
         rw [hDisj] at hmem; exact hmem)

/-- Concrete evaluation of Barriers B1–B5:
- **B1** on `XOR_3` (`binCount ≤ 5`);
- **B2** on `AND_3` (`binCount ≤ 11`);
- **B3** on `AND_3` (`binCount ≤ 2`);
- **B4** & **B5b** on an explicit 2-of-3 majority semifilter witness `w` over
  `{(1,1,0), (1,0,1), (0,1,1)} ⊆ (XOR_3)ᶜ` above `x₀ = (1,1,1)` satisfying both `Semifilter.IsUltra`
  and `w.IsExact` (showing B4's quantifier domain is non-empty and defeated by a single chain pair,
  while B5b bounds its reciprocal covering rate by `32`);
- **B5a** instantiated at `V = ℝ` on `Fin 2 × Fin 2`. -/
example :
    let xor3 : BitString 3 → Bool := fun x => x 0 ^^ x 1 ^^ x 2
    let xor3Set : Set (BitString 3) := {x | xor3 x = true}
    (∃ D1 : CuttingPlanes.MonRealDAG (3 + 3) ℤ,
      D1.binCount ≤ 5 ∧
      ∀ x : BitString 3,
        (1 ≤ D1.eval (Boolean.AltFormula.literals x)) ↔ xor3 x = true) ∧
    (∃ D2 : CuttingPlanes.MonRealDAG (3 + (3 + 3)) ℤ,
      D2.binCount ≤ 11 ∧
      ∀ x : BitString 3,
        (∀ y : BitString 3, 1 ≤ D2.eval (Fin.append x (Boolean.AltFormula.literals y))) ↔
          (x 0 && x 1 && x 2) = true) ∧
    (∃ D3 : CuttingPlanes.MonRealDAG 3 (BitString 3),
      D3.binCount ≤ 2 ∧
      D3.eval (fun _ => true) = (fun _ => true) ∧
      D3.eval (fun _ => false) = (fun _ => false)) ∧
    (∃ (w : SemifilterWitness xor3Set
          (fun l => {x : BitString 3 | Boolean.AltFormula.literals x l = true})
          Semifilter.IsUltra)
        (b d : ↥(xor3Setᶜ) → ℤ) (α γ : ℤ),
      w.IsExact ∧ ¬ w.filter.PreservesPair ({y | α ≤ b y}, {y | γ ≤ d y})) ∧
    (∃ T₁ T₂ : RealTriangle (Fin 2) (Fin 2) ℤ,
      (∀ i j : Fin 2, (T₁.mem i j ∧ T₂.mem i j) ↔ i = j) ∧
      ∀ T : RealTriangle (Fin 2) (Fin 2) ℝ,
        ¬ ∀ i j : Fin 2, T.mem i j ↔ (T₁.mem i j ∧ T₂.mem i j)) ∧
    ((0 : ℝ) < 1 ∧ (1 : ℝ) / 1 ≤ 8 * (3 : ℕ) + 8) := by
  classical
  intro xor3 xor3Set
  have hmono : Monotone (fun x : BitString 3 => x 0 && x 1 && x 2) := by
    intro x y hxy
    have h0 : x 0 ≤ y 0 := hxy 0
    have h1 : x 1 ≤ y 1 := hxy 1
    have h2 : x 2 ≤ y 2 := hxy 2
    change (x 0 && x 1 && x 2) ≤ (y 0 && y 1 && y 2)
    revert h0 h1 h2
    generalize x 0 = a0, y 0 = b0, x 1 = a1, y 1 = b1, x 2 = a2, y 2 = b2
    revert a0 b0 a1 b1 a2 b2
    decide
  let x₀ : xor3Set := ⟨fun _ => true, by decide⟩
  let y01 : ↥(xor3Setᶜ) := ⟨fun i => decide (i ≠ 2), by decide⟩
  let y02 : ↥(xor3Setᶜ) := ⟨fun i => decide (i ≠ 1), by decide⟩
  let y12 : ↥(xor3Setᶜ) := ⟨fun i => decide (i ≠ 0), by decide⟩
  let countIn (s : Set ↥(xor3Setᶜ)) : ℕ :=
    (if y01 ∈ s then 1 else 0) + (if y02 ∈ s then 1 else 0) + (if y12 ∈ s then 1 else 0)
  let Fmaj : Semifilter ↥(xor3Setᶜ) :=
    { toFun := fun s => 2 ≤ countIn s
      monotone' := fun s t hst hs => by
        dsimp only [countIn] at hs ⊢
        have h01 : (if y01 ∈ s then 1 else 0) ≤ (if y01 ∈ t then 1 else 0) := by
          by_cases h : y01 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        have h02 : (if y02 ∈ s then 1 else 0) ≤ (if y02 ∈ t then 1 else 0) := by
          by_cases h : y02 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        have h12 : (if y12 ∈ s then 1 else 0) ≤ (if y12 ∈ t then 1 else 0) := by
          by_cases h : y12 ∈ s
          · rw [ite_eq_left h, ite_eq_left (hst h)]
          · rw [ite_eq_right h]; omega
        omega
      map_top' := propext ⟨fun _ => trivial, fun _ => by
        rw [Set.top_eq_univ]
        dsimp only [countIn]
        rw [ite_eq_left (Set.mem_univ y01), ite_eq_left (Set.mem_univ y02),
          ite_eq_left (Set.mem_univ y12)]
        omega⟩
      map_bot' := propext ⟨fun h => by
        rw [Set.bot_eq_empty] at h
        dsimp only [countIn] at h
        rw [ite_eq_right (Set.notMem_empty y01), ite_eq_right (Set.notMem_empty y02),
          ite_eq_right (Set.notMem_empty y12)] at h
        omega, False.elim⟩ }
  have hUmaj : Fmaj.IsUltra := fun s => by
    change 2 ≤ countIn s ∨ 2 ≤ countIn sᶜ
    dsimp only [countIn]
    by_cases h1' : y01 ∈ s <;> by_cases h2' : y02 ∈ s <;> by_cases h3' : y12 ∈ s <;>
      simp only [Set.mem_compl_iff, h1', h2', h3', not_true_eq_false, not_false_eq_true,
        ↓reduceIte] <;> omega
  have hLitIff : ∀ l : Fin (3 + 3),
      Fmaj (Subtype.val ⁻¹' {x : BitString 3 | Boolean.AltFormula.literals x l = true}) ↔
        Boolean.AltFormula.literals x₀.val l = true := by
    intro l
    let litSet (k : Fin (3 + 3)) : Set ↥(xor3Setᶜ) :=
      Subtype.val ⁻¹' {x : BitString 3 | Boolean.AltFormula.literals x k = true}
    change 2 ≤ countIn (litSet l) ↔ Boolean.AltFormula.literals x₀.val l = true
    fin_cases l
    · have a : y01 ∈ litSet ⟨0, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨0, by decide⟩ = true; decide
      have b : y02 ∈ litSet ⟨0, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨0, by decide⟩ = true; decide
      have c : y12 ∉ litSet ⟨0, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨0, by decide⟩ ≠ true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨0, by decide⟩ = true := by decide
      dsimp only [countIn]; rw [ite_eq_left a, ite_eq_left b, ite_eq_right c, hx]; decide
    · have a : y01 ∈ litSet ⟨1, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨1, by decide⟩ = true; decide
      have b : y02 ∉ litSet ⟨1, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨1, by decide⟩ ≠ true; decide
      have c : y12 ∈ litSet ⟨1, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨1, by decide⟩ = true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨1, by decide⟩ = true := by decide
      dsimp only [countIn]; rw [ite_eq_left a, ite_eq_right b, ite_eq_left c, hx]; decide
    · have a : y01 ∉ litSet ⟨2, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨2, by decide⟩ ≠ true; decide
      have b : y02 ∈ litSet ⟨2, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨2, by decide⟩ = true; decide
      have c : y12 ∈ litSet ⟨2, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨2, by decide⟩ = true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨2, by decide⟩ = true := by decide
      dsimp only [countIn]; rw [ite_eq_right a, ite_eq_left b, ite_eq_left c, hx]; decide
    · have a : y01 ∉ litSet ⟨3, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨3, by decide⟩ ≠ true; decide
      have b : y02 ∉ litSet ⟨3, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨3, by decide⟩ ≠ true; decide
      have c : y12 ∈ litSet ⟨3, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨3, by decide⟩ = true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨3, by decide⟩ = false := by decide
      dsimp only [countIn]; rw [ite_eq_right a, ite_eq_right b, ite_eq_left c, hx]; decide
    · have a : y01 ∉ litSet ⟨4, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨4, by decide⟩ ≠ true; decide
      have b : y02 ∈ litSet ⟨4, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨4, by decide⟩ = true; decide
      have c : y12 ∉ litSet ⟨4, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨4, by decide⟩ ≠ true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨4, by decide⟩ = false := by decide
      dsimp only [countIn]; rw [ite_eq_right a, ite_eq_left b, ite_eq_right c, hx]; decide
    · have a : y01 ∈ litSet ⟨5, by decide⟩ := by
        change Boolean.AltFormula.literals y01.val ⟨5, by decide⟩ = true; decide
      have b : y02 ∉ litSet ⟨5, by decide⟩ := by
        change Boolean.AltFormula.literals y02.val ⟨5, by decide⟩ ≠ true; decide
      have c : y12 ∉ litSet ⟨5, by decide⟩ := by
        change Boolean.AltFormula.literals y12.val ⟨5, by decide⟩ ≠ true; decide
      have hx : Boolean.AltFormula.literals x₀.val ⟨5, by decide⟩ = false := by decide
      dsimp only [countIn]; rw [ite_eq_left a, ite_eq_right b, ite_eq_right c, hx]; decide
  let w : SemifilterWitness xor3Set
      (fun l => {x : BitString 3 | Boolean.AltFormula.literals x l = true}) Semifilter.IsUltra :=
    ⟨x₀, Fmaj, hUmaj, fun l hl => (hLitIff l).mpr hl⟩
  have hwExact : w.IsExact := hLitIff
  have hB5b := trianglePair_fixedDistribution_counting_bound (V := ℝ) zero_lt_one (W := Unit)
    (fun _ => Fmaj) (fun _ => x₀)
    (fun _ i => by
      have hpos := (hLitIff (Fin.castAdd 3 i)).mpr (by
        rw [Boolean.AltFormula.literals, Fin.append_left])
      have hset : Subtype.val ⁻¹'
          {x : BitString 3 | Boolean.AltFormula.literals x (Fin.castAdd 3 i) = true} =
          {y : ↥(xor3Setᶜ) | y.val i = x₀.val i} := by
        ext y
        change Boolean.AltFormula.literals y.val (Fin.castAdd 3 i) = true ↔ y.val i = true
        rw [Boolean.AltFormula.literals, Fin.append_left]
      exact hset ▸ hpos)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by simp only [Fintype.sum_unique])
    (d := 1) (fun tp => by
      simp only [Fintype.sum_unique, one_mul]
      split_ifs <;> linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, hB5b⟩
  · exact exists_monRealDAG_literals_le_two_mul_sub_one (n := 3) (by omega) xor3
  · exact exists_conondet_monRealDAG_le_four_mul_sub_one (n := 3) (by omega)
      (fun x => x 0 && x 1 && x 2) hmono
  · obtain ⟨D3, hbin3, hev3⟩ :=
      exists_monRealDAG_preorder_le_sub_one (n := 3) (by omega)
        (fun x => x 0 && x 1 && x 2) hmono
    exact ⟨D3, hbin3, hev3 (fun _ => true), hev3 (fun _ => false)⟩
  · obtain ⟨b, d, hdef⟩ := exists_single_chainPair_defeats_all_exact_ultra xor3
    obtain ⟨α, γ, hnotP⟩ := hdef w hwExact
    exact ⟨w, b, d, α, γ, hwExact, hnotP⟩
  · obtain ⟨T₁, T₂, hdiag, hno⟩ := exists_two_realTriangles_inter_not_realTriangle
    exact ⟨T₁, T₂, hdiag, hno ℝ⟩

/-! ### Reduced-Axiom Guard -/

/-- info: 'Cslib.Circuits.Fusion.exists_two_realTriangles_inter_not_realTriangle' depends on
axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_two_realTriangles_inter_not_realTriangle

end CslibFrontierTests.Computability.Circuit.Fusion.RealCertificate
