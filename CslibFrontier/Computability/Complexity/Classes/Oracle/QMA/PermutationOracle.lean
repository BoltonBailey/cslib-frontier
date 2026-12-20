/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# In-Place Permutation Oracles, Forward-Only Queries, and Distributional Permutation Oracles

This module defines **in-place permutation oracles** on `Cslib.Quantum.UnitaryOracle` and
formalizes the exact distinction between **forward-only** (`q.inv = false`, querying `P_σ`
without `P_σ⁻¹`) and **bidirectional** (`P_σ` and `P_σ⁻¹`) query access, following
[Fefferman and Kimmel][FeffermanKimmel2018].

* `Cslib.Quantum.IsPermutationOracle U` states that every arity `U k` is a pure `0`–`1`
  permutation matrix `Gate.ofPerm (σ k)` (`|x⟩ ↦ |σ k x⟩`) with no complex phases or
  Householder reflection amplitudes. Every classical language oracle
  `Cslib.Quantum.languageUnitaryOracle A` satisfies `IsPermutationOracle` and is involutive
  (`U k⁻¹ = U k`).
* `Cslib.Quantum.UnitaryOracleCircuit.IsForwardOnly` and
  `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.IsForwardOnly` restrict circuits to forward
  oracle calls (`q.inv = false`, optionally controlled). On any involutive unitary oracle—in
  particular on every classical language oracle `languageUnitaryOracle A`—stripping the inverse
  flag preserves exact acceptance probabilities, so forward-only and bidirectional `QMA` / `QCMA`
  coincide (`Cslib.Complexity.ForwardQMAWithUnitaryOracle_eq_QMAWithUnitaryOracle_of_involutive`,
  `Cslib.Complexity.ForwardQCMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle_of_involutive`).
* `Cslib.Quantum.DistPermOracle` models a **distributional (randomized) in-place permutation
  oracle** assigning to each arity `k` a finite nonempty uniform family of permutations
  `perms k : Finset (Equiv.Perm (Fin k → Bool))`, adapted from the randomized oracles of
  [Fefferman and Kimmel][FeffermanKimmel2018]. Every sampled realization satisfies
  `IsPermutationOracle`, and `UniformUnitaryOracleVerifierFamily.expectedAcceptProb` averages the
  exact unitary-oracle acceptance probability over all arities up to `maxQueryArity`. This is a
  per-run model: one permutation per arity is sampled for the whole verifier run and reused on
  every query of that arity, whereas [FeffermanKimmel2018] §3.3 applies the uniform mixture as a
  channel at each oracle call. The two differ on multi-query verifiers (two forward queries to the
  family `{I, X}` on `|0⟩` return `|0⟩` with probability `1` here and `1/2` per-query), so results
  stated over `DistPermOracle` are not the per-query channel-model results (#12498).

## Main definitions

* `Cslib.Quantum.IsPermutationOracle`: predicate that every `U k` is a `0`–`1` permutation gate.
* `Cslib.Quantum.ofPermFamily`, `Cslib.Quantum.plantPerm`: permutation-family and single-arity
  planted permutation oracles.
* `Cslib.Quantum.UnitaryOracleCircuit.IsForwardOnly`,
  `Cslib.Quantum.UnitaryOracleCircuit.IsForwardOnlyAt`,
  `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.IsForwardOnly`: forward-only query
  restrictions on unitary-oracle circuits and uniform verifier families.
* `Cslib.Quantum.DistPermOracle`, `Cslib.Quantum.DistPermOracle.Sample`,
  `Cslib.Quantum.DistPermOracle.realize`,
  `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.expectedAcceptProb`: distributional in-place
  permutation oracles and expected acceptance probability.
* `Cslib.Complexity.ForwardQMAWithUnitaryOracle`,
  `Cslib.Complexity.ForwardQCMAWithUnitaryOracle`: forward-only unitary-oracle complexity classes.
* `Cslib.Complexity.ForwardQMAWithDistPermOracle`,
  `Cslib.Complexity.ForwardQCMAWithDistPermOracle`: forward-only distributional
  permutation-oracle `QMA` and `QCMA`.

## Main results

* `Cslib.Quantum.isPermutationOracle_languageUnitaryOracle`: every classical language oracle
  `languageUnitaryOracle A` is a permutation oracle.
* `Cslib.Quantum.UniformUnitaryOracleVerifierFamily.expectedAcceptProb_plant_eq_avg`:
  factorization of `expectedAcceptProb` across a planted arity `n` and the remaining arities.
* `Cslib.Complexity.ForwardQCMAWithUnitaryOracle_subset_ForwardQMAWithUnitaryOracle`,
  `Cslib.Complexity.ForwardQCMAWithDistPermOracle_subset_ForwardQMAWithDistPermOracle`:
  witness-decoherence inclusions preserving forward-only query access.
* `Cslib.Complexity.ForwardQMAWithUnitaryOracle_eq_QMAWithUnitaryOracle_of_involutive`,
  `Cslib.Complexity.ForwardQCMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle_of_involutive`:
  bidirectional queries add no power over involutive (including classical language) oracles.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### In-place permutation oracles -/

/-- A unitary oracle `U` is a **permutation oracle** when every arity `U k` is a pure `0`–`1`
in-place permutation matrix `Gate.ofPerm (σ k)` mapping `|x⟩ ↦ |σ k x⟩`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
@[expose] def IsPermutationOracle (U : UnitaryOracle) : Prop :=
  ∀ k : ℕ, ∃ σ : Equiv.Perm (Fin k → Bool), U k = Gate.ofPerm σ

/-- Build a unitary oracle from a length-indexed family of permutations. -/
@[expose] noncomputable def ofPermFamily
    (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool)) : UnitaryOracle :=
  fun k => Gate.ofPerm (σ k)

@[simp] theorem ofPermFamily_apply (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool)) (k : ℕ) :
    ofPermFamily σ k = Gate.ofPerm (σ k) :=
  rfl

theorem isPermutationOracle_ofPermFamily (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool)) :
    IsPermutationOracle (ofPermFamily σ) :=
  fun k => ⟨σ k, rfl⟩

/-- Replace arity `n` of a unitary oracle `U` by the in-place permutation gate `Gate.ofPerm σ`. -/
@[expose] noncomputable def plantPerm (U : UnitaryOracle) (n : ℕ)
    (σ : Equiv.Perm (Fin n → Bool)) : UnitaryOracle :=
  fun k => if h : k = n then h ▸ Gate.ofPerm σ else U k

@[simp] theorem plantPerm_self (U : UnitaryOracle) (n : ℕ)
    (σ : Equiv.Perm (Fin n → Bool)) :
    plantPerm U n σ n = Gate.ofPerm σ := by
  simp only [plantPerm, ↓reduceDIte]

theorem plantPerm_ne (U : UnitaryOracle) {n k : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (h : k ≠ n) : plantPerm U n σ k = U k := by
  simp only [plantPerm, h, ↓reduceDIte]

theorem isPermutationOracle_plantPerm {U : UnitaryOracle} (hU : IsPermutationOracle U)
    (n : ℕ) (σ : Equiv.Perm (Fin n → Bool)) :
    IsPermutationOracle (plantPerm U n σ) := by
  intro k
  by_cases hk : k = n
  · subst hk
    exact ⟨σ, plantPerm_self U k σ⟩
  · rw [plantPerm_ne U σ hk]
    exact hU k

/-- Every classical language oracle `languageUnitaryOracle A` is a permutation oracle. -/
theorem isPermutationOracle_languageUnitaryOracle (A : Set (List Bool)) :
    IsPermutationOracle (languageUnitaryOracle A) :=
  fun k => ⟨languageUnitaryPerm A k, languageUnitaryOracle_apply A k⟩

/-! ### Forward-only vs bidirectional unitary-oracle query interface -/

namespace UnitaryOracleQueryCode

/-- Replace any inverse flag by `false`, converting a query to a forward-only query. -/
private def stripInv (q : UnitaryOracleQueryCode) : UnitaryOracleQueryCode :=
  { inv := false, ctrl := q.ctrl, wires := q.wires }

private theorem toPlacedGate_stripInv_of_involutive {m : ℕ} {U : UnitaryOracle}
    (hU : ∀ k, (U k)⁻¹ = U k) (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) :
    q.stripInv.toPlacedGate U hq = q.toPlacedGate U hq := by
  rcases q with ⟨inv, ctrl, wires⟩
  cases inv <;> cases ctrl <;> simp [stripInv, toPlacedGate, targetEmb, controlledEmb, hU]

end UnitaryOracleQueryCode

namespace UnitaryOracleGateCode

/-- Replace any query inverse flag by `false`, leaving elementary phase gates unchanged. -/
private def stripInv : UnitaryOracleGateCode → UnitaryOracleGateCode
  | .gate c => .gate c
  | .query q => .query q.stripInv

private theorem wellFormed_stripInv {m : ℕ} {g : UnitaryOracleGateCode} :
    g.stripInv.WellFormed m ↔ g.WellFormed m := by
  cases g <;> rfl

private theorem toPlacedGate?_stripInv_of_involutive {m : ℕ} {U : UnitaryOracle}
    (hU : ∀ k, (U k)⁻¹ = U k) (g : UnitaryOracleGateCode) :
    g.stripInv.toPlacedGate? m U = g.toPlacedGate? m U := by
  cases g with
  | gate _ => rfl
  | query q =>
    by_cases hq : q.WellFormed m
    · have hq' : q.stripInv.WellFormed m := hq
      simp only [stripInv, toPlacedGate?, hq, hq', ↓reduceDIte]
      exact congrArg some (q.toPlacedGate_stripInv_of_involutive hU hq)
    · have hq' : ¬q.stripInv.WellFormed m := hq
      simp only [stripInv, toPlacedGate?, hq, hq', ↓reduceDIte]

end UnitaryOracleGateCode

namespace UnitaryOracleCircuit

/-- A unitary-oracle circuit is **forward-only** when every oracle query has `inv = false`
(no inverse oracle calls `(U k)⁻¹`). -/
@[expose] def IsForwardOnly (codes : UnitaryOracleCircuit) : Prop :=
  ∀ q, UnitaryOracleGateCode.query q ∈ codes → q.inv = false

/-- A unitary-oracle circuit is **forward-only at arity `n`** when every arity-`n` oracle query
has `inv = false`. -/
@[expose] def IsForwardOnlyAt (n : ℕ) (codes : UnitaryOracleCircuit) : Prop :=
  ∀ q, UnitaryOracleGateCode.query q ∈ codes → q.wires.length = n → q.inv = false

/-- Strip the inverse flag from every oracle query in `codes`. -/
private def stripInv (codes : UnitaryOracleCircuit) : UnitaryOracleCircuit :=
  codes.map UnitaryOracleGateCode.stripInv

private theorem isForwardOnly_stripInv (codes : UnitaryOracleCircuit) :
    IsForwardOnly (stripInv codes) := by
  intro q hq
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hq
  cases g with
  | gate _ => cases hg
  | query q' =>
    simp only [UnitaryOracleGateCode.stripInv, UnitaryOracleGateCode.query.injEq] at hg
    rw [← hg]
    rfl

private theorem toCircuit_stripInv_of_involutive {m : ℕ} {U : UnitaryOracle}
    (hU : ∀ k, (U k)⁻¹ = U k) (codes : UnitaryOracleCircuit) :
    toCircuit m U (stripInv codes) = toCircuit m U codes := by
  simp only [toCircuit, stripInv, List.filterMap_map]
  refine List.filterMap_congr rfl fun g _ => ?_
  exact g.toPlacedGate?_stripInv_of_involutive hU

end UnitaryOracleCircuit

namespace UniformUnitaryOracleVerifierFamily

/-- A uniform unitary-oracle verifier family is **forward-only** when every generated circuit
makes only forward oracle calls (`inv = false`). -/
@[expose] def IsForwardOnly (V : UniformUnitaryOracleVerifierFamily) : Prop :=
  ∀ ℓ : ℕ, UnitaryOracleCircuit.IsForwardOnly (V.description ℓ).instructions

private abbrev toForwardOnlyDesc (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    UnitaryOracleCircuitDescription :=
  { width := (V.description ℓ).width
    witnessLength := (V.description ℓ).witnessLength
    instructions := UnitaryOracleCircuit.stripInv (V.description ℓ).instructions }

open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
private theorem computableInPolyTime_toForwardOnlyDesc (V : UniformUnitaryOracleVerifierFamily) :
    ComputableInPolyTime (toForwardOnlyDesc V) encUnary encUnitaryOracleCircuitDescription := by
  have hd := V.computableInPolyTime_description
  have hqstrip : ComputableInPolyTime UnitaryOracleQueryCode.stripInv
      encUnitaryOracleQueryCode encUnitaryOracleQueryCode := by
    unfold UnitaryOracleQueryCode.stripInv
    fun_prop
  have hsum : ComputableInPolyTime
      (fun g : UnitaryOracleGateCode => match g with
        | .gate c => Sum.inl c
        | .query q => Sum.inr q)
      encUnitaryOracleGateCode (encSum encPhaseGateCode encUnitaryOracleQueryCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have hgstrip : ComputableInPolyTime UnitaryOracleGateCode.stripInv
      encUnitaryOracleGateCode encUnitaryOracleGateCode := by
    have helim : ComputableInPolyTime
        (fun s : PhaseGateCode ⊕ UnitaryOracleQueryCode =>
          s.elim UnitaryOracleGateCode.gate
            (fun q => UnitaryOracleGateCode.query q.stripInv))
        (encSum encPhaseGateCode encUnitaryOracleQueryCode) encUnitaryOracleGateCode :=
      ComputableInPolyTime.sumElim (by fun_prop) (by fun_prop)
    exact (helim.comp hsum).of_enc_eq fun g => by cases g <;> rfl
  have hinst : ComputableInPolyTime
      (fun ℓ => UnitaryOracleCircuit.stripInv (V.description ℓ).instructions)
      encUnary (encList encUnitaryOracleGateCode) := by
    unfold UnitaryOracleCircuit.stripInv
    fun_prop
  unfold toForwardOnlyDesc
  fun_prop

private theorem wellFormed_toForwardOnlyDesc (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    (toForwardOnlyDesc V ℓ).WellFormed ℓ := by
  have hwf := V.wellFormed ℓ
  refine ⟨hwf.width_pos, hwf.input_le, fun g hg => ?_⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact UnitaryOracleGateCode.wellFormed_stripInv.mpr (hwf.instructions g' hg')

/-- Strip inverse flags from every oracle call in `V`, preserving polynomial-time uniformity. -/
private def toForwardOnly (V : UniformUnitaryOracleVerifierFamily) :
    UniformUnitaryOracleVerifierFamily where
  description := toForwardOnlyDesc V
  computableInPolyTime_description := computableInPolyTime_toForwardOnlyDesc V
  wellFormed := wellFormed_toForwardOnlyDesc V

private theorem isForwardOnly_toForwardOnly (V : UniformUnitaryOracleVerifierFamily) :
    V.toForwardOnly.IsForwardOnly :=
  fun _ => UnitaryOracleCircuit.isForwardOnly_stripInv _

private theorem acceptProb_toForwardOnly_of_involutive (V : UniformUnitaryOracleVerifierFamily)
    {U : UnitaryOracle} (hU : ∀ k, (U k)⁻¹ = U k) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.toForwardOnly.acceptProb U x ψ = V.acceptProb U x ψ := by
  unfold acceptProb run toForwardOnly
  dsimp only
  rw [UnitaryOracleCircuit.toCircuit_stripInv_of_involutive hU]
  rfl

/-- Witness decoherence (`V.decohereWitness`) prepends only elementary CNOT gates and therefore
preserves `IsForwardOnly`. -/
theorem isForwardOnly_decohereWitness {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.IsForwardOnly) : V.decohereWitness.IsForwardOnly :=
  fun ℓ q hq => hV ℓ q (V.mem_instructions_decohereWitness_query hq)

end UniformUnitaryOracleVerifierFamily

/-! ### Distributional (randomized) in-place permutation oracles -/

/-- A **distributional in-place permutation oracle** assigns to each arity `k : ℕ` a finite
nonempty uniform family of permutations `perms k : Finset (Equiv.Perm (Fin k → Bool))`, adapted
from [Fefferman and Kimmel][FeffermanKimmel2018]. Every sampled realization is a
deterministic `0`–`1` permutation oracle (`IsPermutationOracle`). One permutation per arity is
sampled per verifier run and reused on every query, unlike the per-query channel of
[FeffermanKimmel2018] §3.3 (#12498). -/
structure DistPermOracle where
  /-- Uniformly sampled finite support of permutations at each arity `k`. -/
  perms : (k : ℕ) → Finset (Equiv.Perm (Fin k → Bool))
  /-- Nonemptiness of the support at every arity. -/
  nonempty : ∀ k, (perms k).Nonempty

namespace DistPermOracle

/-- Embed a deterministic permutation family as a singleton `DistPermOracle`. -/
@[expose] def singleton (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool)) : DistPermOracle where
  perms k := {σ k}
  nonempty k := Finset.singleton_nonempty (σ k)

/-- Replace arity `n` of a distributional permutation oracle `D` by a nonempty finite set `S`
of `n`-qubit permutations. -/
@[expose] def plant (D : DistPermOracle) (n : ℕ) (S : Finset (Equiv.Perm (Fin n → Bool)))
    (hS : S.Nonempty) : DistPermOracle where
  perms k := if h : k = n then h ▸ S else D.perms k
  nonempty k := by
    by_cases hk : k = n
    · subst hk; simpa only [↓reduceDIte] using hS
    · simpa only [hk, ↓reduceDIte] using D.nonempty k

@[simp] theorem plant_perms_self (D : DistPermOracle) (n : ℕ)
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty) :
    (D.plant n S hS).perms n = S := by
  simp only [plant, ↓reduceDIte]

theorem plant_perms_ne (D : DistPermOracle) {n k : ℕ}
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty) (h : k ≠ n) :
    (D.plant n S hS).perms k = D.perms k := by
  simp only [plant, h, ↓reduceDIte]

/-- Finite product sample space of permutations at all arities `0, …, B`. -/
abbrev Sample (D : DistPermOracle) (B : ℕ) : Type :=
  (k : Fin (B + 1)) → {σ : Equiv.Perm (Fin k.val → Bool) // σ ∈ D.perms k.val}

/-- Nonemptiness of `D.Sample B`. -/
instance sampleNonempty (D : DistPermOracle) (B : ℕ) : Nonempty (D.Sample B) :=
  ⟨fun k => ⟨(D.nonempty k.val).choose, (D.nonempty k.val).choose_spec⟩⟩

/-- Realize a finite sample `s : D.Sample B` as a full `UnitaryOracle` (identity above `B`). -/
@[expose] noncomputable def realize (D : DistPermOracle) (B : ℕ) (s : D.Sample B) :
    UnitaryOracle :=
  fun k => if h : k ≤ B then Gate.ofPerm (s ⟨k, Nat.lt_succ_of_le h⟩).val else 1

theorem isPermutationOracle_realize (D : DistPermOracle) (B : ℕ) (s : D.Sample B) :
    IsPermutationOracle (D.realize B s) := by
  intro k
  by_cases h : k ≤ B
  · exact ⟨(s ⟨k, Nat.lt_succ_of_le h⟩).val, by simp only [realize, h, ↓reduceDIte]⟩
  · exact ⟨Equiv.refl _, by simp only [realize, h, ↓reduceDIte, Gate.ofPerm_one]⟩

/-- Finite product sample space of all arities `≤ B` except `n`. -/
abbrev SampleOther (D : DistPermOracle) (B n : ℕ) : Type :=
  (k : {i : Fin (B + 1) // i.val ≠ n}) →
    {σ : Equiv.Perm (Fin k.val.val → Bool) // σ ∈ D.perms k.val.val}

instance sampleOtherNonempty (D : DistPermOracle) (B n : ℕ) : Nonempty (D.SampleOther B n) :=
  ⟨fun k => ⟨(D.nonempty k.val.val).choose, (D.nonempty k.val.val).choose_spec⟩⟩

/-- Realize an off-arity sample `s : D.SampleOther B n` as a base `UnitaryOracle` (identity at
arity `n` and above `B`). -/
@[expose] noncomputable def realizeOther (D : DistPermOracle) (B n : ℕ)
    (s : D.SampleOther B n) : UnitaryOracle :=
  fun k =>
    if h : k ≤ B then
      if hne : k = n then 1
      else Gate.ofPerm (s ⟨⟨k, Nat.lt_succ_of_le h⟩, hne⟩).val
    else 1

/-- Splitting equivalence between `Sample (D.plant n S hS) B` and `SampleOther D B n × S` when
`n ≤ B`. -/
private def samplePlantEquiv (D : DistPermOracle) {B n : ℕ} (hn : n ≤ B)
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty) :
    (D.plant n S hS).Sample B ≃ D.SampleOther B n × {σ : Equiv.Perm (Fin n → Bool) // σ ∈ S} where
  toFun s :=
    (fun k =>
      ⟨(s k.val).val, by simpa only [plant_perms_ne D S hS k.property] using (s k.val).property⟩,
     ⟨(s ⟨n, Nat.lt_succ_of_le hn⟩).val,
        by simpa only [plant_perms_self] using (s ⟨n, Nat.lt_succ_of_le hn⟩).property⟩)
  invFun p k :=
    if hk : k.val = n then
      ⟨hk ▸ p.2.val, by
        cases k with | mk kv hkv =>
          dsimp only at hk; subst hk
          simpa only [plant_perms_self] using p.2.property⟩
    else
      ⟨(p.1 ⟨k, hk⟩).val, by
        rw [plant_perms_ne D S hS hk]
        exact (p.1 ⟨k, hk⟩).property⟩
  left_inv s := by
    funext k
    by_cases hk : k.val = n
    · cases k with | mk kv hkv =>
        dsimp only at hk; subst hk
        simp only [↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
  right_inv p := by
    apply Prod.ext
    · funext k
      apply Subtype.ext
      simp only [k.property, ↓reduceDIte]
    · apply Subtype.ext
      simp only [↓reduceDIte]

private theorem realize_samplePlantEquiv_symm (D : DistPermOracle) {B n : ℕ} (hn : n ≤ B)
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty)
    (so : D.SampleOther B n) (σ : {τ : Equiv.Perm (Fin n → Bool) // τ ∈ S}) :
    (D.plant n S hS).realize B ((D.samplePlantEquiv hn S hS).symm (so, σ)) =
      plantPerm (D.realizeOther B n so) n σ.val := by
  funext k
  by_cases hkn : k = n
  · subst hkn
    simp only [realize, hn, ↓reduceDIte, samplePlantEquiv, Equiv.coe_fn_symm_mk, plantPerm_self]
  · rw [plantPerm_ne _ _ hkn]
    by_cases hkB : k ≤ B
    · simp only [realize, realizeOther, hkB, hkn, ↓reduceDIte, samplePlantEquiv,
        Equiv.coe_fn_symm_mk]
    · simp only [realize, realizeOther, hkB, ↓reduceDIte]

end DistPermOracle

namespace UniformUnitaryOracleVerifierFamily

/-- Expected acceptance probability of a unitary-oracle verifier `V` against a distributional
in-place permutation oracle `D`, averaging uniformly over `D.Sample maxQueryArity`. -/
@[expose] noncomputable def expectedAcceptProb (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) : ℝ :=
  let B := (V.description x.length).instructions.maxQueryArity
  (Fintype.card (D.Sample B) : ℝ)⁻¹ *
    ∑ s : D.Sample B, V.acceptProb (D.realize B s) x ψ

theorem expectedAcceptProb_nonneg (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    0 ≤ V.expectedAcceptProb D x ψ := by
  unfold expectedAcceptProb
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun s _ => V.acceptProb_nonneg _ _ _

theorem expectedAcceptProb_le_of_forall_le (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) {c : ℝ}
    (h : ∀ s : D.Sample (V.description x.length).instructions.maxQueryArity,
      V.acceptProb (D.realize _ s) x ψ ≤ c) :
    V.expectedAcceptProb D x ψ ≤ c := by
  let B := (V.description x.length).instructions.maxQueryArity
  have hcard : (0 : ℝ) < Fintype.card (D.Sample B) := Nat.cast_pos.mpr Fintype.card_pos
  unfold expectedAcceptProb
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h s)
    (inv_nonneg.mpr hcard.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

theorem expectedAcceptProb_ge_of_forall_ge (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) {c : ℝ}
    (h : ∀ s : D.Sample (V.description x.length).instructions.maxQueryArity,
      c ≤ V.acceptProb (D.realize _ s) x ψ) :
    c ≤ V.expectedAcceptProb D x ψ := by
  let B := (V.description x.length).instructions.maxQueryArity
  have hcard : (0 : ℝ) < Fintype.card (D.Sample B) := Nat.cast_pos.mpr Fintype.card_pos
  unfold expectedAcceptProb
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h s)
    (inv_nonneg.mpr hcard.le))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

theorem expectedAcceptProb_eq_of_forall_eq (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) {c : ℝ}
    (h : ∀ s : D.Sample (V.description x.length).instructions.maxQueryArity,
      V.acceptProb (D.realize _ s) x ψ = c) :
    V.expectedAcceptProb D x ψ = c :=
  le_antisymm (V.expectedAcceptProb_le_of_forall_le D x ψ fun s => (h s).le)
    (V.expectedAcceptProb_ge_of_forall_ge D x ψ fun s => (h s).ge)

theorem expectedAcceptProb_congr (V : UniformUnitaryOracleVerifierFamily)
    {D₁ D₂ : DistPermOracle} (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength)
    (h : ∀ k ≤ (V.description x.length).instructions.maxQueryArity, D₁.perms k = D₂.perms k) :
    V.expectedAcceptProb D₁ x ψ = V.expectedAcceptProb D₂ x ψ := by
  unfold expectedAcceptProb
  dsimp only
  set B := (V.description x.length).instructions.maxQueryArity
  let eqv : D₁.Sample B ≃ D₂.Sample B :=
    { toFun := fun s k => ⟨(s k).val, (h k.val (Nat.le_of_lt_succ k.isLt)) ▸ (s k).property⟩
      invFun := fun s k => ⟨(s k).val, (h k.val (Nat.le_of_lt_succ k.isLt)).symm ▸ (s k).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card (D₁.Sample B) = Fintype.card (D₂.Sample B) := Fintype.card_congr eqv
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv eqv _ _ fun s => ?_
  refine V.acceptProb_congr_of_oracle_eq x ψ fun k _ => rfl

theorem expectedAcceptProb_singleton (V : UniformUnitaryOracleVerifierFamily)
    (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool)) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.expectedAcceptProb (DistPermOracle.singleton σ) x ψ =
      V.acceptProb (ofPermFamily σ) x ψ := by
  refine V.expectedAcceptProb_eq_of_forall_eq (DistPermOracle.singleton σ) x ψ fun s => ?_
  refine V.acceptProb_congr_of_oracle_eq x ψ fun k hk => ?_
  have hmem : (s ⟨k, Nat.lt_succ_of_le hk⟩).val = σ k :=
    Finset.mem_singleton.mp (s ⟨k, Nat.lt_succ_of_le hk⟩).property
  simp only [DistPermOracle.realize, hk, ↓reduceDIte, hmem, ofPermFamily_apply]

/-- Factorization of `expectedAcceptProb` across a planted arity `n ≤ maxQueryArity` and the
remaining arities `≠ n`. -/
theorem expectedAcceptProb_plant_eq_avg (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) {n : ℕ} (x : List Bool)
    (hn : n ≤ (V.description x.length).instructions.maxQueryArity)
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty)
    (ψ : Qubits (V.description x.length).witnessLength) :
    let B := (V.description x.length).instructions.maxQueryArity
    V.expectedAcceptProb (D.plant n S hS) x ψ =
      (Fintype.card (D.SampleOther B n) : ℝ)⁻¹ *
        ∑ so : D.SampleOther B n,
          (S.card : ℝ)⁻¹ *
            ∑ σ ∈ S, V.acceptProb (plantPerm (D.realizeOther B n so) n σ) x ψ := by
  intro B
  unfold expectedAcceptProb
  dsimp only [B]
  let eqv := D.samplePlantEquiv hn S hS
  rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_inv,
    Fintype.sum_equiv eqv _ (fun p =>
      V.acceptProb ((D.plant n S hS).realize B (eqv.symm p)) x ψ)
      (fun s => by rw [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun so _ => congrArg _ ?_)
  exact (Finset.sum_congr rfl fun σ _ =>
      congrArg (fun U => V.acceptProb U x ψ)
        (DistPermOracle.realize_samplePlantEquiv_symm D hn S hS so σ)).trans
    (Finset.sum_coe_sort S fun σ => V.acceptProb (plantPerm (D.realizeOther B n so) n σ) x ψ)

/-- When `n > maxQueryArity`, planting at arity `n` does not affect `expectedAcceptProb`. -/
theorem expectedAcceptProb_plant_of_gt (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) {n : ℕ} (x : List Bool)
    (hn : (V.description x.length).instructions.maxQueryArity < n)
    (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.expectedAcceptProb (D.plant n S hS) x ψ = V.expectedAcceptProb D x ψ :=
  V.expectedAcceptProb_congr x ψ fun k hk => D.plant_perms_ne S hS (by omega)

theorem expectedAcceptProb_decohereWitness (V : UniformUnitaryOracleVerifierFamily)
    (D : DistPermOracle) (x : List Bool)
    (ψ : Qubits (V.decohereWitness.description x.length).witnessLength) :
    V.decohereWitness.expectedAcceptProb D x ψ =
      ∑ y : Fin (V.description x.length).witnessLength → Bool,
        ‖ψ.ofLp (y ∘ Fin.cast (V.witnessLength_decohereWitness x.length))‖ ^ 2 *
          V.expectedAcceptProb D x (ket y) := by
  unfold expectedAcceptProb
  dsimp only
  rw [V.maxQueryArity_decohereWitness x.length]
  simp_rw [V.acceptProb_decohereWitness]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  ring

end UniformUnitaryOracleVerifierFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Forward-only unitary-oracle complexity classes -/

/-- **Forward-only `QMA^U`**: languages verified by a polynomial-time uniform **forward-only**
(`inv = false`) unitary-oracle quantum verifier with completeness `2 / 3` and soundness `1 / 3`. -/
@[expose] def ForwardQMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, V.IsForwardOnly ∧ ∀ a,
    (a ∈ L → ∃ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 ∧ 2 / 3 ≤ V.acceptProb U (enc a) ψ) ∧
    (a ∉ L → ∀ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 → V.acceptProb U (enc a) ψ ≤ 1 / 3)}

/-- **Forward-only `QCMA^U`**: languages verified by a polynomial-time uniform **forward-only**
(`inv = false`) unitary-oracle quantum verifier restricted to classical bitstring witnesses. -/
@[expose] def ForwardQCMAWithUnitaryOracle (U : UnitaryOracle) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, V.IsForwardOnly ∧ ∀ a,
    (a ∈ L → ∃ y : Fin (V.description (enc a).length).witnessLength → Bool,
        2 / 3 ≤ V.acceptProb U (enc a) (ket y)) ∧
    (a ∉ L → ∀ y : Fin (V.description (enc a).length).witnessLength → Bool,
        V.acceptProb U (enc a) (ket y) ≤ 1 / 3)}

theorem ForwardQMAWithUnitaryOracle_subset_QMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    ForwardQMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc :=
  fun _ ⟨V, _, hV⟩ => ⟨V, hV⟩

theorem ForwardQCMAWithUnitaryOracle_subset_QCMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    ForwardQCMAWithUnitaryOracle U enc ⊆ QCMAWithUnitaryOracle U enc :=
  fun _ ⟨V, _, hV⟩ => ⟨V, hV⟩

/-- **`ForwardQCMA^U ⊆ ForwardQMA^U`**: CNOT witness decoherence uses no oracle queries, so it
preserves forward-only query access. -/
theorem ForwardQCMAWithUnitaryOracle_subset_ForwardQMAWithUnitaryOracle (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    ForwardQCMAWithUnitaryOracle U enc ⊆ ForwardQMAWithUnitaryOracle U enc := by
  rintro L ⟨V, hfwd, hV⟩
  exact ⟨V.decohereWitness, V.isForwardOnly_decohereWitness hfwd, fun a =>
    decohereWitness_mixture_bounds (V.acceptProb_decohereWitness U (enc a)) (hV a)⟩

/-- Over any involutive unitary oracle (`(U k)⁻¹ = U k`), forward-only and bidirectional `QMA^U`
coincide (in particular for every classical language oracle `languageUnitaryOracle A`). -/
theorem ForwardQMAWithUnitaryOracle_eq_QMAWithUnitaryOracle_of_involutive
    {U : UnitaryOracle} (hU : ∀ k, (U k)⁻¹ = U k) (enc : α ↪ List Bool) :
    ForwardQMAWithUnitaryOracle U enc = QMAWithUnitaryOracle U enc := by
  refine Set.Subset.antisymm (ForwardQMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U enc) ?_
  rintro L ⟨V, hV⟩
  refine ⟨V.toForwardOnly, V.isForwardOnly_toForwardOnly,
    fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    exact ⟨ψ, hψ, (V.acceptProb_toForwardOnly_of_involutive hU (enc a) ψ).symm ▸ hacc⟩
  · exact (V.acceptProb_toForwardOnly_of_involutive hU (enc a) ψ).trans_le ((hV a).2 ha ψ hψ)

/-- Over any involutive unitary oracle (`(U k)⁻¹ = U k`), forward-only and bidirectional `QCMA^U`
coincide (in particular for every classical language oracle `languageUnitaryOracle A`). -/
theorem ForwardQCMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle_of_involutive
    {U : UnitaryOracle} (hU : ∀ k, (U k)⁻¹ = U k) (enc : α ↪ List Bool) :
    ForwardQCMAWithUnitaryOracle U enc = QCMAWithUnitaryOracle U enc := by
  refine Set.Subset.antisymm (ForwardQCMAWithUnitaryOracle_subset_QCMAWithUnitaryOracle U enc) ?_
  rintro L ⟨V, hV⟩
  refine ⟨V.toForwardOnly, V.isForwardOnly_toForwardOnly, fun a => ⟨fun ha => ?_, fun ha y => ?_⟩⟩
  · obtain ⟨y, hacc⟩ := (hV a).1 ha
    exact ⟨y, (V.acceptProb_toForwardOnly_of_involutive hU (enc a) (ket y)).symm ▸ hacc⟩
  · exact (V.acceptProb_toForwardOnly_of_involutive hU (enc a) (ket y)).trans_le ((hV a).2 ha y)

/-! ### Forward-only distributional in-place permutation-oracle classes -/

/-- **Forward-only distributional permutation-oracle `QMA`**: languages verified by a
polynomial-time uniform forward-only (`inv = false`) quantum verifier whose expected acceptance
probability over `D : DistPermOracle` achieves completeness `2 / 3` (via a single quantum witness
independent of the sampled permutation) and soundness `1 / 3`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
@[expose] def ForwardQMAWithDistPermOracle (D : DistPermOracle) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, V.IsForwardOnly ∧ ∀ a,
    (a ∈ L → ∃ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 ∧ 2 / 3 ≤ V.expectedAcceptProb D (enc a) ψ) ∧
    (a ∉ L → ∀ ψ : Qubits (V.description (enc a).length).witnessLength,
        ‖ψ‖ = 1 → V.expectedAcceptProb D (enc a) ψ ≤ 1 / 3)}

/-- **Forward-only distributional permutation-oracle `QCMA`**: languages verified by a
polynomial-time uniform forward-only (`inv = false`) quantum verifier restricted to classical
bitstring witnesses whose expected acceptance probability over `D : DistPermOracle` achieves
completeness `2 / 3` and soundness `1 / 3` [Fefferman and Kimmel][FeffermanKimmel2018]. -/
@[expose] def ForwardQCMAWithDistPermOracle (D : DistPermOracle) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily, V.IsForwardOnly ∧ ∀ a,
    (a ∈ L → ∃ y : Fin (V.description (enc a).length).witnessLength → Bool,
        2 / 3 ≤ V.expectedAcceptProb D (enc a) (ket y)) ∧
    (a ∉ L → ∀ y : Fin (V.description (enc a).length).witnessLength → Bool,
        V.expectedAcceptProb D (enc a) (ket y) ≤ 1 / 3)}

/-- **`ForwardQCMA^D ⊆ ForwardQMA^D`** for every distributional in-place permutation oracle `D`. -/
theorem ForwardQCMAWithDistPermOracle_subset_ForwardQMAWithDistPermOracle
    (D : DistPermOracle) (enc : α ↪ List Bool) :
    ForwardQCMAWithDistPermOracle D enc ⊆ ForwardQMAWithDistPermOracle D enc := by
  rintro L ⟨V, hfwd, hV⟩
  exact ⟨V.decohereWitness, V.isForwardOnly_decohereWitness hfwd, fun a =>
    decohereWitness_mixture_bounds (V.expectedAcceptProb_decohereWitness D (enc a)) (hV a)⟩

end Cslib.Complexity
