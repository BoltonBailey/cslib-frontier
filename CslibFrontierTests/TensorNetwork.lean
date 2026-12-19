/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.Compiler.NetworkBatchedLookup
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BatchSubstitution
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Compression
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FixedBatch
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TableSynthesis
import Mathlib.FieldTheory.Finite.GaloisField

/-! Concrete tests for trivalent open bit networks: self-loop compression, single-call
substitution, batch call substitution, and substitution in tensor powers. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TensorNetwork

open Cslib.Circuits.Frontier

private def loopWithLegs (I : Type) [Finite I] : OpenBitNetwork ℕ I Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ _ _ := 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ _ := rfl

example : (loopWithLegs Unit).Trivalent ∧ (loopWithLegs Unit).size = 2 ∧
    (loopWithLegs Unit).volume = 3 ∧ ¬ (loopWithLegs Bool).Trivalent := by
  simp [loopWithLegs, OpenBitNetwork.Trivalent, OpenBitNetwork.size, OpenBitNetwork.volume,
    Nat.card_eq_fintype_card]

example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (M : OpenBitNetwork ℕ Empty V E), M.Trivalent ∧ M.volume = 2 ∧
      M.contraction Empty.elim = 2 := by
  let N : OpenBitNetwork ℕ Empty (Empty ⊕ Unit) Unit :=
    { src _ := .inr (), tgt _ := .inr (), site := Empty.elim, tensor _ _ _ := 1,
      tensor_congr _ _ _ _ := rfl, exterior_congr _ _ _ _ _ := rfl }
  let D : OpenBitNetwork ℕ Bool Unit Empty :=
    { src := Empty.elim, tgt := Empty.elim, site _ := (),
      tensor _ _ x := if x false = x true then 1 else 0,
      tensor_congr _ _ _ _ := rfl,
      exterior_congr _ _ _ _ h := by rw [h false rfl, h true rfl] }
  let ports : N.Port (.inr ()) ≃ Bool :=
    { toFun p := Sum.elim (Sum.elim (fun _ => false) (fun _ => true)) Empty.elim p.val
      invFun b := if b then ⟨.inl (.inr ()), rfl⟩ else ⟨.inl (.inl ()), rfl⟩
      left_inv := by
        rintro ⟨(u | u) | i, _⟩
        · cases u; rfl
        · cases u; rfl
        · exact i.elim
      right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl }
  have hd : D.Trivalent := by
    rintro ⟨⟩
    change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
      Nat.card {i : Bool // () = ()} ≤ 3
    simp [Nat.card_eq_fintype_card]
  obtain ⟨V, E, hV, hE, dE, M, ht, hsize, hval⟩ :=
    OpenBitNetwork.exists_replace_calls N D (fun _ => ports) (fun o => o.elim) hd (by
      rintro ⟨⟩ α x; simp [TensorNetwork.contraction, D, ports, N])
  refine ⟨V, E, hV, hE, dE, M, ht, by simpa [Nat.card_eq_fintype_card] using hsize, ?_⟩
  rw [hval]; simp [TensorNetwork.contraction, N]

example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (M : OpenBitNetwork ℕ Empty V E), M.Trivalent ∧ M.volume = 4 ∧
      M.contraction Empty.elim = 5 := by
  let weight (b : Bool) : ℕ := if b then 2 else 1
  let N : OpenBitNetwork ℕ Empty (Empty ⊕ Bool) Unit :=
    { src _ := .inr false, tgt _ := .inr true, site := Empty.elim, tensor _ α _ := weight (α ()),
      tensor_congr := by
        rintro (o | b) α β h
        · exact o.elim
        · cases b
          · rw [h () (.inl rfl)]
          · rw [h () (.inr rfl)]
      exterior_congr _ _ _ _ _ := rfl }
  let D : OpenBitNetwork ℕ (Fin 3 × Unit) (Fin 3) Empty :=
    { src := Empty.elim, tgt := Empty.elim, site := Prod.fst,
      tensor t _ x := weight (x (t, ())), tensor_congr _ _ _ _ := rfl,
      exterior_congr t _ _ _ h := congrArg weight (h (t, ()) rfl) }
  let ports (c : Bool) : N.Port (.inr c) ≃ Unit :=
    { toFun _ := ()
      invFun _ := if hc : c = true then ⟨.inl (.inr ()), by simp [N, hc]⟩
        else ⟨.inl (.inl ()), by cases c <;> simp_all [N]⟩
      left_inv := by
        rintro ⟨(u | u) | i, h⟩
        · change Sum.inr false = Sum.inr c at h; cases Sum.inr.inj h; rfl
        · change Sum.inr true = Sum.inr c at h; cases Sum.inr.inj h; rfl
        · exact i.elim
      right_inv _ := rfl }
  have hd : D.Trivalent := by
    intro t
    change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
      Nat.card {p : Fin 3 × Unit // p.1 = t} ≤ 3
    simp only [Nat.card_of_isEmpty, add_zero, zero_add]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (by simp [Nat.card_eq_fintype_card])
  let slots : {c : Bool // () = ()} ↪ Fin 3 :=
    ⟨fun c => (finTwoEquiv.symm c.val).castLE (by decide), fun _ _ h =>
      Subtype.ext (finTwoEquiv.symm.injective (Fin.castLE_injective _ h))⟩
  obtain ⟨V, E, hV, hE, dE, M, ht, hsize, heval⟩ := OpenBitNetwork.exists_replace_call_batches
    N D (fun _ => ()) (fun | () => slots) ports (fun x => weight (x ())) (fun _ => false) rfl
    (fun o => o.elim) hd (fun x => by simp [TensorNetwork.contraction, D]) (by
      rintro (⟨⟩ | ⟨⟩) α x <;> simp [N, ports])
  refine ⟨V, E, hV, hE, dE, M, ht, by simpa [Nat.card_eq_fintype_card] using hsize, ?_⟩
  rw [heval]
  change (∑ α : Unit → Bool, ∏ v : Empty ⊕ Bool, weight (α ())) = 5
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  decide

/-- One vertex reading one exterior bit, with value `3` on `true` and `1` on `false`. -/
private def leg : OpenBitNetwork ℕ Unit Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ x := if x () then 3 else 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ x y h := by rw [h () rfl]

private theorem leg_trivalent : leg.Trivalent := by
  intro v
  change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} + Nat.card {i : Unit // () = v} ≤ 3
  simp [Nat.card_eq_fintype_card]

/-- The power multiplies the copies: on all-true inputs, two copies give `3 * 3`. -/
example : (leg.power (Fin 2)).contraction (fun _ => true) = 9 := by
  rw [OpenBitNetwork.contraction_power]
  simp [leg, TensorNetwork.contraction]

example : (leg.power (Fin 2)).Trivalent ∧ (leg.power (Fin 2)).volume = 4 ∧ leg.ArityLE 3 := by
  refine ⟨leg_trivalent.power _, ?_, leg_trivalent.arityLE⟩
  rw [OpenBitNetwork.volume_power]
  simp [OpenBitNetwork.volume]

/-- Mapping scalars commutes with contraction and preserves trivalence and volume. -/
example : (leg.map (Nat.castRingHom ℤ)).Trivalent ∧ (leg.map (Nat.castRingHom ℤ)).volume = 2 ∧
    (leg.map (Nat.castRingHom ℤ)).contraction (fun _ => true) = 3 := by
  refine ⟨leg_trivalent.map _, ?_, ?_⟩
  · rw [OpenBitNetwork.volume_map]
    simp [OpenBitNetwork.volume]
  · rw [OpenBitNetwork.contraction_map]
    simp [leg, TensorNetwork.contraction]

/-- The uniform bound `exists_power_substitute_of_arityLE` on a network with a self-loop. -/
example : ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
    (M : OpenBitNetwork ℕ (Fin 2 × Unit) W F), M.Trivalent ∧ M.volume ≤ 8 ∧
      M.contraction (fun _ => true) = 4 := by
  have htriv : (loopWithLegs Unit).Trivalent := by
    simp [loopWithLegs, OpenBitNetwork.Trivalent, Nat.card_eq_fintype_card]
  obtain ⟨W, F, _, _, _, M, hM, hvol, hx⟩ :=
    (loopWithLegs Unit).exists_power_substitute_of_arityLE (T := Fin 2) (C := 2) htriv.arityLE
      fun P _ hP k => by
        let D : OpenBitNetwork ℕ (Fin 2 × P) (Fin 2) Empty :=
          { src := Empty.elim
            tgt := Empty.elim
            site := Prod.fst
            tensor t _ z := k (fun p => z (t, p))
            tensor_congr _ _ _ _ := rfl
            exterior_congr t _ x y h := by
              congr 1
              funext p
              exact h (t, p) rfl }
        refine ⟨Fin 2, Empty, inferInstance, inferInstance, inferInstance, D, ?_, ?_, ?_⟩
        · intro t
          change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
            Nat.card {p : Fin 2 × P // p.1 = t} ≤ 3
          simp only [Nat.card_of_isEmpty, add_zero, zero_add]
          exact (Nat.card_le_card_of_injective (fun p => p.val.2) fun p q h =>
            Subtype.ext (Prod.ext (p.property.trans q.property.symm) h)).trans hP
        · have hcard : D.volume = 2 * (1 + Nat.card P) := by
            simp only [OpenBitNetwork.volume, Nat.card_prod, Nat.card_of_isEmpty,
              Nat.card_eq_fintype_card, Fintype.card_fin]
            omega
          exact_mod_cast hcard.le
        · intro z
          simp [D, TensorNetwork.contraction]
  refine ⟨W, F, inferInstance, inferInstance, inferInstance, M, hM, ?_, ?_⟩
  · have hbound : (M.volume : ℝ) ≤
        ((2 * (Nat.card Unit + 2 * Nat.card Unit + Nat.card Unit) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hvol
    exact (Nat.cast_le.mp hbound).trans (by simp [Nat.card_eq_fintype_card])
  · rw [hx]
    have hloop (x : Unit → Bool) : (loopWithLegs Unit).contraction x = 2 := by
      simp only [loopWithLegs, TensorNetwork.contraction, Finset.sum_apply,
        Fintype.prod_unique, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      decide
    simp [hloop]

open scoped Classical in
private def fourCopyLoop : OpenBitNetwork ℕ (Fin 4 × Unit) Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ α x := (if α () then 1 else 0) * ∏ i : Fin 4, if x (i, ()) then 1 else 0
  tensor_congr _ α β h := by
    have hab := h () (.inl rfl)
    simp [hab]
  exterior_congr _ _ _ _ h := by
    have hex := fun i : Fin 4 => h (i, ()) rfl
    simp [hex]

/-- At the original vertex, only the target end of the loop receives false. -/
private def inconsistentLoop (p : fourCopyLoop.Port ()) : Bool :=
  match p.val with
  | .inl (.inr _) => false
  | _ => true

open scoped Classical in
example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork ℕ (Fin 5 × Unit) V E), M.volume ≤ 45 ∧
      (∃ (v pin : V) (ports : fourCopyLoop.Port () ≃ M.Port v),
        v ≠ pin ∧ Nat.card (M.Port v) = 6 ∧ Nat.card (M.Port pin) = 1 ∧
          M.portTable v (inconsistentLoop ∘ ports.symm) = 1 ∧
            M.portTable pin (fun _ => false) = 0) ∧
      M.contraction (fun _ => true) = 1 ∧ M.contraction (fun p => decide (p.1.val ≠ 0)) = 0 := by
  let f (z : Unit → Bool) : ℕ := if z () then 1 else 0
  have hc : Nat.card (fourCopyLoop.Port ()) = 6 := by
    let equiv : fourCopyLoop.Port () ≃ (Unit ⊕ Unit) ⊕ (Fin 4 × Unit) :=
      Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
    rw [Nat.card_congr equiv]
    simp
  have hs : fourCopyLoop.volume ≤ 2 * 1 * 4 := by simp [OpenBitNetwork.volume]
  have hv (x : Fin 4 × Unit → Bool) :
      fourCopyLoop.contraction x = ∏ i : Fin 4, f (fun j => x (i, j)) := by
    simp only [TensorNetwork.contraction, Finset.sum_apply, Fintype.prod_unique, fourCopyLoop, f]
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
    simp
  have ha : fourCopyLoop.ArityLE 6 := by
    rintro ⟨⟩
    exact hc.le
  obtain ⟨V, E, _, _, _, M, vertices, _, hMv, hports, hpins, hMx⟩ :=
    fourCopyLoop.exists_repeatAndTrim (e := 5) ha
      (by decide) (by decide) (by simp) hs f (fun _ => true) rfl hv
  obtain ⟨ports, hp⟩ := hports (1 : Fin 2) ()
  obtain ⟨_, hpinCard, hpin⟩ := hpins ((0 : Fin 3), ())
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, M, hMv, ?_, ?_, ?_⟩
  · refine ⟨vertices (.inl (1, ())), vertices (.inr ((0 : Fin 3), ())), ports,
      fun h => ?_, (Nat.card_congr ports).symm.trans hc, hpinCard, ?_, ?_⟩
    · exact Sum.inl_ne_inr (vertices.injective h)
    · rw [hp]
      have h : (inconsistentLoop ∘ ports.symm) ∘ ports = inconsistentLoop := by
        funext q
        simp
      rw [h]
      simp [OpenBitNetwork.portTable, fourCopyLoop, inconsistentLoop]
    · simpa using hpin (fun _ => false)
  · rw [hMx]
    simp [f]
  · rw [hMx, Fin.prod_univ_five]
    rfl

/-- Trivalent table synthesis on a 4-bit nonlinear integer table. -/
example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork ℤ (Fin 4) V E), N.Trivalent ∧ N.volume ≤ 224 ∧
      N.contraction ![true, true, true, false] = 8 ∧
      N.contraction ![false, true, false, false] = -1 := by
  let f (x : Fin 4 → Bool) : ℤ :=
    (if x 0 && x 1 then 3 else -1) + (if x 2 != x 3 then 5 else 0)
  obtain ⟨V, E, _, _, _, N, hN, hvol, hcon⟩ := OpenBitNetwork.exists_trivalent_table f
  exact ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, by simpa using hvol,
    by rw [hcon]; decide, by rw [hcon]; decide⟩

/-- Field descent from `GF(4)` (`GaloisField 2 2`) down to `ZMod 2`, where characteristic 2
divides the extension degree 2 and trace descent would vanish on `1`. -/
example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork (ZMod 2) (Fin 2) V E), M.Trivalent ∧
      M.contraction ![true, true] = 1 ∧ M.contraction ![true, false] = 0 := by
  let target (x : Fin 2 → Bool) : ZMod 2 := if x 0 && x 1 then 1 else 0
  let N : OpenBitNetwork (GaloisField 2 2) (Fin 2) Unit Empty :=
    { src := Empty.elim
      tgt := Empty.elim
      site _ := ()
      tensor _ _ x := algebraMap (ZMod 2) (GaloisField 2 2) (target x)
      tensor_congr _ _ _ _ := rfl
      exterior_congr _ _ x y h := by
        congr 1
        dsimp [target]
        rw [h 0 rfl, h 1 rfl] }
  have hN : N.Trivalent := by
    rintro ⟨⟩
    change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
      Nat.card {i : Fin 2 // () = ()} ≤ 3
    simp [Nat.card_eq_fintype_card]
  have hcon (x : Fin 2 → Bool) :
      N.contraction x = algebraMap (ZMod 2) (GaloisField 2 2) (target x) := by
    simp [N, TensorNetwork.contraction]
  obtain ⟨V, E, _, _, _, M, hM, _, hMc⟩ :=
    OpenBitNetwork.exists_field_descent_of_algebraMap N hN target hcon
  exact ⟨V, E, inferInstance, inferInstance, inferInstance, M, hM,
    by rw [hMc]; decide, by rw [hMc]; decide⟩

/-- Concrete non-vacuity of the finite-extension cardinality and degree window over `ZMod 2`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in Filter.atTop,
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Module.Finite (ZMod 2) K),
      2 * (1 + h ^ 4) ^ 2 ≤ Fintype.card K ∧ Fintype.card K ≤ h ^ 12 ∧
      (Module.finrank (ZMod 2) K : ℝ) ≤ C * Real.log h := by
  obtain ⟨C, hC, hwin⟩ := OpenBitNetwork.exists_finite_extension_window (ZMod 2) (ZMod 2) 2
  refine ⟨C, hC, ?_⟩
  filter_upwards [hwin] with h ⟨K, _, _, _, _, _, _, hlo, hhi, hdeg⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hlo, hhi, hdeg⟩

end CslibFrontierTests.TensorNetwork
