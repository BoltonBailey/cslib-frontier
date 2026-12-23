/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.DHPSI
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Diffie–Hellman Private Set Intersection (`DH-PSI`)

Exercises `Cslib.Crypto.Protocols.DHPSI` over `ZMod 11` with `(ZMod 11)ˣ` blinding exponents:

1. Exact 2-message (`clientOutput`) and 3-message (`serverOutput`) correctness via `decide` on
   overlapping, disjoint, empty, and identical finite sets, alongside `blindSet_comm` and
   `blindSet_inv`.
2. Concrete single-element uniformity over `(ZMod 11) \ {0}` (`map_units_smul_eq_uniformOfFinset`,
   `map_clientRound1_singleton`) and `A`-restricted client transcript invariance under a secret
   uniform random injection (`map_clientView_embedding_eq_of_inter_eq_card_eq` on
   `Fin 4 ↪ ZMod 11`).
3. Negative boundary witnesses via `decide` and `PMF.support`: cross-set hash collisions producing
   false positives in `clientOutput` and `serverOutput`, zero hashed input (`H x = 0`) breaking
   Round 1 uniformity (`clientRound1`), and a 1-query ROM distinguisher separating `B₁ = {1}` from
   `B₂ = {2}` via `H 1 ∈ (clientView H 1 1 {0} B).response.serverBlinded` when `H 1 ≠ H 2`.
-/

public section

namespace CslibFrontierTests.Crypto.DHPSI

open Cslib.Probability Cslib.Crypto.Protocols.DHPSI
open scoped ENNReal

/-- Injective nonzero hash map `Fin 6 → ZMod 11` sending `i ↦ i + 1`. -/
@[expose] def injHash11 (i : Fin 6) : ZMod 11 :=
  (i.val + 1 : ZMod 11)

/-- Concrete client blinding key `3 ∈ (ZMod 11)ˣ` with inverse `4`. -/
@[expose] def clientKey11 : (ZMod 11)ˣ :=
  Units.mk (3 : ZMod 11) (4 : ZMod 11) (by decide) (by decide)

/-- Concrete server blinding key `7 ∈ (ZMod 11)ˣ` with inverse `8`. -/
@[expose] def serverKey11 : (ZMod 11)ˣ :=
  Units.mk (7 : ZMod 11) (8 : ZMod 11) (by decide) (by decide)

/-- Concrete `collHash11 : Fin 4 → ZMod 11` with a collision `collHash11 0 = 1 = collHash11 3`. -/
@[expose] def collHash11 (i : Fin 4) : ZMod 11 :=
  if i = 3 then 1 else (i.val + 1 : ZMod 11)

/-- Concrete injective map `Fin 4 → ZMod 11` witnessing nonemptiness of `Fin 4 ↪ ZMod 11`. -/
@[expose] def injEmb11 : Fin 4 ↪ ZMod 11 :=
  ⟨fun i => injHash11 ⟨i.val, by omega⟩, by decide⟩

instance : Nonempty (Fin 4 ↪ ZMod 11) :=
  ⟨injEmb11⟩

/-- Concrete 2-message and 3-message `DH-PSI` correctness, symmetry, and cardinality over `ZMod 11`
on overlapping, disjoint, empty, and identical finite sets (`decide`). -/
theorem dhpsi_zmod11_correctness_decide :
    let A : Finset (Fin 6) := {0, 2, 4}
    let B : Finset (Fin 6) := {1, 2, 4, 5}
    let D : Finset (Fin 6) := {1, 3}
    clientOutput injHash11 clientKey11 serverKey11 A B = {2, 4} ∧
      serverOutput injHash11 clientKey11 serverKey11 A B = {2, 4} ∧
      clientOutput injHash11 clientKey11 serverKey11 A B =
        clientOutput injHash11 serverKey11 clientKey11 B A ∧
      (clientOutput injHash11 clientKey11 serverKey11 A B).card = 2 ∧
      clientOutput injHash11 clientKey11 serverKey11 A D = ∅ ∧
      serverOutput injHash11 clientKey11 serverKey11 A D = ∅ ∧
      clientOutput injHash11 clientKey11 serverKey11 ∅ B = ∅ ∧
      clientOutput injHash11 clientKey11 serverKey11 A A = A ∧
      blindSet clientKey11 (blindSet serverKey11 ({1, 4, 9} : Finset (ZMod 11))) =
        blindSet serverKey11 (blindSet clientKey11 ({1, 4, 9} : Finset (ZMod 11))) ∧
      blindSet clientKey11⁻¹ (blindSet clientKey11 ({1, 4, 9} : Finset (ZMod 11))) = {1, 4, 9} := by
  decide

/-- Single-element Round 1 uniformity over `(ZMod 11) \ {0}`: distinct nonzero inputs give the
exact same Round 1 `PMF`, and every nonzero group element carries probability `1 / 10`. -/
theorem singleton_uniformity_zmod11 :
    ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => clientRound1 injHash11 α {0}) =
        ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => clientRound1 injHash11 α {3}) ∧
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (3 : ZMod 11)) 5 = (10 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (3 : ZMod 11)) 0 = 0 := by
  have h0 : injHash11 0 ≠ 0 := by decide
  have h3 : injHash11 3 ≠ 0 := by decide
  have h3val : (3 : ZMod 11) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hmem : (5 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have hcardErase : ((Finset.univ : Finset (ZMod 11)).erase 0).card = 10 := by decide
  have hnmem : (0 : ZMod 11) ∉ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [map_clientRound1_singleton hcard injHash11 h0,
      map_clientRound1_singleton hcard injHash11 h3]
  · rw [map_units_smul_eq_uniformOfFinset hcard h3val]
    erw [PMF.uniformOfFinset_apply]
    simp only [hmem, hcardErase, ↓reduceIte, Nat.cast_ofNat]
  · rw [map_units_smul_eq_uniformOfFinset hcard h3val]
    erw [PMF.uniformOfFinset_apply]
    simp only [hnmem, ↓reduceIte]

/-- Concrete instantiation of `A`-restricted client transcript invariance under a secret uniform
random injection on `Fin 4 ↪ ZMod 11` (not ROM privacy), replacing an unmatched item `{2}` by
disjoint `{3}`. -/
theorem idealized_privacy_fin4_zmod11 :
    let A : Finset (Fin 4) := {0, 1}
    let B₁ : Finset (Fin 4) := {1, 2}
    let B₂ : Finset (Fin 4) := {1, 3}
    ((PMF.uniformOfFintype (Fin 4 ↪ ZMod 11)).map fun H : Fin 4 ↪ ZMod 11 =>
        clientView H clientKey11 serverKey11 A B₁) =
      ((PMF.uniformOfFintype (Fin 4 ↪ ZMod 11)).map fun H : Fin 4 ↪ ZMod 11 =>
        clientView H clientKey11 serverKey11 A B₂) := by
  intro A B₁ B₂
  have hinter : A ∩ B₁ = A ∩ B₂ := by decide
  have hcard : B₁.card = B₂.card := by decide
  exact map_clientView_embedding_eq_of_inter_eq_card_eq (G := ZMod 11)
    clientKey11 serverKey11 hinter hcard

/-- Negative witness showing `map_clientView_uniform` and
`map_clientView_embedding_eq_of_inter_eq_card_eq` are not public-ROM privacy: for `A = {0}`,
`B₁ = {1}`, `B₂ = {2}` (sharing `A ∩ B = ∅` and `B.card = 1`) and `α = β = 1 : (ZMod 7)ˣ`,
querying `H 1` distinguishes `B₁` from `B₂` whenever `H 1 ≠ H 2`, since
`H 1 ∈ (clientView H 1 1 {0} {1}).response.serverBlinded` while
`H 1 ∉ (clientView H 1 1 {0} {2}).response.serverBlinded`. -/
private example (H : Fin 3 → ZMod 7) (hne : H 1 ≠ H 2) :
    (({0} : Finset (Fin 3)) ∩ {1} = {0} ∩ {2}) ∧
      (({1} : Finset (Fin 3)).card = ({2} : Finset (Fin 3)).card) ∧
      H 1 ∈ (clientView H (1 : (ZMod 7)ˣ) (1 : (ZMod 7)ˣ) {0} {1}).response.serverBlinded ∧
      H 1 ∉ (clientView H (1 : (ZMod 7)ˣ) (1 : (ZMod 7)ˣ) {0} {2}).response.serverBlinded := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [clientView, serverRound2, clientRound1, blindSet]
  · simp [clientView, serverRound2, clientRound1, blindSet, hne]

/-- Negative boundary witness (`decide`): cross-set hash collision
`collHash11 0 = collHash11 3` induces false positives in both `clientOutput` and `serverOutput`. -/
theorem negative_boundary_witnesses :
    clientOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} = {0} ∧
      serverOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} = {3} ∧
      clientOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} ≠
        ({0, 1} : Finset (Fin 4)) ∩ {2, 3} := by
  decide

/-- Nonzero hash hypothesis `H x ≠ 0` is necessary for `map_clientRound1_singleton`: in `ZMod 11`,
`clientRound1` on constant `0` puts positive probability on `{0}`, whereas `{0}` never appears when
hashing to constant `1`. -/
theorem zero_hash_breaks_uniformity :
    ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α =>
        clientRound1 (fun _ : Unit => (0 : ZMod 11)) α {()}) ≠
      (PMF.uniformOfFintype (ZMod 11)ˣ).map fun α =>
        clientRound1 (fun _ : Unit => (1 : ZMod 11)) α {()} := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro heq
  have hmem : ({0} : Finset (ZMod 11)) ∈
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α =>
        clientRound1 (fun _ : Unit => (0 : ZMod 11)) α {()}).support := by
    simp only [PMF.mem_support_map_iff]
    exact ⟨1, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply],
      by simp [clientRound1, blindSet]⟩
  rw [heq] at hmem
  simp only [PMF.mem_support_map_iff, clientRound1, blindSet, Finset.image_singleton,
    Finset.singleton_inj, Units.smul_def, smul_eq_mul, mul_one] at hmem
  obtain ⟨α, -, hα⟩ := hmem
  exact Units.ne_zero α hα

end CslibFrontierTests.Crypto.DHPSI
