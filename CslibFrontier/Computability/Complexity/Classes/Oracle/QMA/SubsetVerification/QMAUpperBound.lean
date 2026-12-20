/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.VerifierCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.CopySemantics

/-!
# Four-Copy Verifier Analysis for the `QMA` Upper Bound

Develops the four-copy tensor-product witness `fourCopyWitness`, prefix-circuit invariants,
inter-copy witness-slice preservation, final-AND measurement bounds, four-copy product soundness
(`(3 / 4)^4 = 81 / 256`), and malformed-input rejection lemmas backing the headline `QMA` upper
bound theorems in `SubsetVerification.lean` [Fefferman and Kimmel][FeffermanKimmel2018].

## Main definitions

* `Cslib.Quantum.fourCopyWitness`: four-copy tensor-product witness `|S⟩^{⊗ 4} : Qubits (4 * n)`.
* `Cslib.Quantum.evalFourCopies`: sequential evaluation of the four disjoint verifier copies.

## Main results

* `Cslib.Quantum.preimageFinalAnd_measureProb_eq_one`: exact acceptance `= 1` after the final AND
  when all four copy outputs and the all-true flag are supported on `true`.
* `Cslib.Quantum.evalFourCopies_soundness_norm_sq`: four-copy product contraction `≤ 81 / 256` on
  any NO permutation, even on arbitrarily entangled witnesses.
* `Cslib.Quantum.preimageVerifier_acceptProb_nil`, `preimageVerifier_acceptProb_small`,
  `preimageVerifier_acceptProb_not_all_true_ge`: exact rejection (`= 0`) on malformed inputs.

## Implementation notes

This module is imported privately by `SubsetVerification.lean` so internal four-copy invariants and
projection bounds stay encapsulated behind the public verifier family and registered headline
theorems.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Four-copy witness, prefix invariants, and slice preservation -/

/-- 4-copy tensor-product witness state `|S⟩^{⊗ 4} : Qubits (4 * n)`. -/
noncomputable def fourCopyWitness {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits (4 * n) :=
  WithLp.toLp 2 fun z =>
    ∏ r : Fin 4, (subsetState S).ofLp (fun i : Fin n => z ⟨r.val * n + i.val, by
      have : r.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega⟩)

theorem norm_fourCopyWitness {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) :
    ‖fourCopyWitness S‖ = 1 := by
  let eqv : (Fin (4 * n) → Bool) ≃ (Fin 4 → Fin n → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin 4) (Fin n) Bool)
  have hsq : ‖fourCopyWitness S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,
      Fintype.sum_equiv eqv _
        (fun f : Fin 4 → Fin n → Bool => ∏ r : Fin 4, ‖(subsetState S).ofLp (f r)‖ ^ 2)
        (fun z => by
          simp only [fourCopyWitness, norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun r _ =>
            congrArg (fun v => ‖(subsetState S).ofLp v‖ ^ 2) (funext fun i =>
              congrArg z (Fin.ext (by
                change r.val * n + i.val = i.val + n * r.val
                ring)))),
      ← Fintype.prod_sum (fun (_ : Fin 4) (x : Fin n → Bool) => ‖(subsetState S).ofLp x‖ ^ 2)]
    have h1 : ∑ x : Fin n → Bool, ‖(subsetState S).ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_subsetState hS, one_pow]
    simp only [h1, Finset.prod_const_one]
  nlinarith [norm_nonneg (fourCopyWitness S)]

/-- Embedding of the `4 * n` witness qubits `[n, 5 * n)` into `10 * n + 18`. -/
def verifierWitnessEmb (n : ℕ) : Fin (4 * n) ↪ Fin (10 * n + 18) :=
  blockEmb n (by omega : n + 4 * n ≤ 10 * n + 18)

/-- Classical basis state after running the all-true input prefix `checkAllTrueCodes (5 * n) n`. -/
def verifierPrefixState (n : ℕ) (x : List Bool) : Fin (10 * n + 18) → Bool :=
  GateCode.classicalRun (GateCode.checkAllTrueCodes (5 * n) n) (inputState (10 * n + 18) x)

/-- Sequential evaluation of the four parallel verifier copies on a `10 * n + 18`-qubit state. -/
@[expose] noncomputable def evalFourCopies (n : ℕ) (U : UnitaryOracle)
    (φ : Qubits (10 * n + 18)) : Qubits (10 * n + 18) :=
  (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 3)).eval
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 2)).eval
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 1)).eval
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 0)).eval φ)))

theorem norm_evalFourCopies (n : ℕ) (U : UnitaryOracle) (φ : Qubits (10 * n + 18)) :
    ‖evalFourCopies n U φ‖ = ‖φ‖ := by
  unfold evalFourCopies
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem preimageVerifier_witnessLength_eq {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) {n : ℕ} (hn : 6 ≤ n) :
    (V.description n).witnessLength = 4 * n := by
  rw [hV]
  unfold preimageVerifierDesc
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem preimageVerifier_acceptProb_eq_of_len {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) {n : ℕ} (hn : 6 ≤ n)
    (U : UnitaryOracle) (x : List Bool) (hlen : x.length = n)
    (w : Qubits (V.description x.length).witnessLength)
    (ψ : Qubits (4 * n))
    (hwlen : (V.description x.length).witnessLength = 4 * n)
    (hψ : ∀ z : Fin (4 * n) → Bool, ψ.ofLp z = w.ofLp (z ∘ Fin.cast hwlen)) :
    V.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
          (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ))
        (accepting (10 * n + 18)) := by
  subst hlen
  have hD : V.description x.length =
      { width := 10 * x.length + 18, witnessLength := 4 * x.length,
        instructions := preimageVerifierInstructions x.length } := by
    rw [hV, preimageVerifierDesc, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [V.acceptProb_eq_of_description_eq U x _ hD w,
    show (WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (congrArg (·.witnessLength) hD))) = ψ from
      by ext z; exact (hψ z).symm]
  rfl

theorem preimagePrefix_bit_false {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (j : Fin (10 * n + 18)) (hj : 6 * n < j.val) :
    ∀ z, z j = true →
      (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ).ofLp z = 0 := by
  intro z hzj
  obtain ⟨_, _, hhigh⟩ := GateCode.classicalRun_checkAllTrueCodes
    (W := 10 * n + 18) (offset := 5 * n) (by omega) (by omega) x hx
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have h1 := hagree j fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [verifierWitnessEmb, blockEmb_apply_val] at hv
      omega
    have h2 : verifierPrefixState n x j = false := by
      simpa only [verifierPrefixState, readBit_of_lt _ j.isLt, Fin.eta] using hhigh j.val (by omega)
    rw [h1, h2] at hzj
    cases hzj
  · rfl

theorem preimagePrefix_ancZero {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (r : ℕ) :
    AncZero n r (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ) :=
  fun z j hj hzj =>
    preimagePrefix_bit_false hx ψ j (by
      have hj1 := hj.le_wire
      simp only [copyAncBase] at hj1
      omega) z hzj

theorem preimagePrefix_bit_6n {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) {b : Bool} (hb : x.all id = b) :
    ∀ z, z ⟨6 * n, by omega⟩ = !b →
      (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ).ofLp z = 0 := by
  intro z hzj
  obtain ⟨h6n_raw, _, _⟩ := GateCode.classicalRun_checkAllTrueCodes
    (W := 10 * n + 18) (offset := 5 * n) (by omega) (by omega) x hx
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have h1 := hagree ⟨6 * n, by omega⟩ fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [verifierWitnessEmb, blockEmb_apply_val] at hv
      omega
    have h6n : verifierPrefixState n x ⟨6 * n, by omega⟩ = b := by
      simpa only [verifierPrefixState, show 5 * n + n = 6 * n by omega,
        readBit_of_lt _ (by omega : 6 * n < 10 * n + 18), hb] using h6n_raw
    rw [h1, h6n] at hzj
    cases b <;> cases hzj
  · rfl

theorem not_inCopyBlock_out {n r s : ℕ} (hr : r < 4) (hrs : r ≠ s) :
    ¬InCopyBlock n r (copyAncBase n s + 1) :=
  not_inCopyBlock_of_anc_ne hr hrs ⟨by omega, by omega⟩

theorem not_inCopyBlock_6n {n r : ℕ} (hr : r < 4) : ¬InCopyBlock n r (6 * n) := by
  intro hmem
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  rcases hmem with ⟨h1, h2⟩ | hanc
  · omega
  · have h1 := hanc.le_wire
    simp only [copyAncBase] at h1
    omega

theorem not_inCopyBlock_fb {n r j : ℕ} (hr : r < 4) :
    ¬InCopyBlock n r (10 * n + 13 + j) := by
  intro hmem
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  rcases hmem with ⟨h1, h2⟩ | hanc
  · omega
  · have h2 := hanc.wire_lt
    simp only [copyAncBase] at h2
    omega

theorem preimageVerifier_eval_eq_finalAnd {n : ℕ} (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (4 * n)) :
    (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
        (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ) =
      (Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval
        (evalFourCopies n U (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ)) := by
  have hpref : (Circuit.ofCodes (10 * n + 18) (GateCode.checkAllTrueCodes (5 * n) n)).eval
      (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ) =
        embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ :=
    eval_checkAllTrueCodes_embedState (by omega) (by omega) (verifierWitnessEmb n)
      (fun i => by
        simp only [verifierWitnessEmb, blockEmb_apply_val]
        omega)
      (fun i => by
        simp only [verifierWitnessEmb, blockEmb_apply_val]
        omega)
      (inputState (10 * n + 18) x) ψ
  unfold preimageVerifierInstructions evalFourCopies
  simp only [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode, hpref]

theorem evalFourCopies_preserves_bit_false {n : ℕ} (hn : 0 < n) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : ∀ r < 4, ¬InCopyBlock n r j.val)
    {φ : Qubits (10 * n + 18)} (hφ : ∀ z, z j = true → φ.ofLp z = 0) :
    ∀ z, z j = true → (evalFourCopies n U φ).ofLp z = 0 :=
  copyCircuit_preserves_bit_false hn U j (hj 3 (by omega))
    (copyCircuit_preserves_bit_false hn U j (hj 2 (by omega))
      (copyCircuit_preserves_bit_false hn U j (hj 1 (by omega))
        (copyCircuit_preserves_bit_false hn U j (hj 0 (by omega)) hφ)))

theorem copyCircuit_preserves_bitProj_zero {n r : ℕ} (hn : 0 < n)
    (U : UnitaryOracle) (q : Fin (10 * n + 18)) (hq : ¬InCopyBlock n r q.val) (b : Bool)
    {ψ : Qubits (10 * n + 18)} (h0 : bitProj q b ψ = 0) :
    bitProj q b
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval ψ) = 0 := by
  rw [← copyCircuit_comm_bitProj hn U q hq b ψ, h0, map_zero]

/-- Every witness slice of `embedState (verifierWitnessEmb n) s₁ (fourCopyWitness S)` on copy `r`
is a scalar multiple of `preimageState σ` whenever `preimageSet σ = S`. -/
theorem fourCopyWitness_slice_eq_smul {n r : ℕ} (hr : r < 4)
    {S : Finset (Fin n → Bool)} {σ : Equiv.Perm (Fin n → Bool)} (hpre : preimageSet σ = S)
    (s₁ : Fin (10 * n + 18) → Bool) (ext : _) :
    ∃ c : ℂ,
      copyWitnessSlice hr (embedState (verifierWitnessEmb n) s₁ (fourCopyWitness S)) ext =
        c • preimageState σ := by
  let e4 := verifierWitnessEmb n
  rw [show preimageState σ = subsetState S by rw [preimageState, hpre]]
  have hlt4 (k : ℕ) (hk : k < 4) (i : Fin n) : k * n + i.val < 4 * n := by
    have : k * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hltW (k : ℕ) (hk : k < 4) (i : Fin n) : n + k * n + i.val < 10 * n + 18 := by
    have := hlt4 k hk i
    omega
  have hagree_eq (x₁ x₂ : Fin n → Bool) :
      AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x₁, ext)) s₁ ↔
        AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x₂, ext)) s₁ := by
    have hstep (a b : Fin n → Bool)
        (h : AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (a, ext)) s₁) :
        AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (b, ext)) s₁ := fun j hj => by
      have hj_not : ¬∃ i : Fin n, copyWitnessEmb n r hr i = j := by
        rintro ⟨i, rfl⟩
        exact hj ⟨r * n + i.val, hlt4 r hr i⟩
          (Fin.ext (by
            simp only [e4, verifierWitnessEmb, copyWitnessEmb, blockEmb_apply_val]
            omega))
      rw [splitEquiv_symm_apply_of_not _ _ _ j hj_not]
      simpa only [splitEquiv_symm_apply_of_not _ _ _ j hj_not] using h j hj
    exact ⟨hstep x₁ x₂, hstep x₂ x₁⟩
  by_cases hag : AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)) s₁
  · refine ⟨∏ r' ∈ (univ : Finset (Fin 4)).erase ⟨r, hr⟩,
      (subsetState S).ofLp (fun i : Fin n =>
        (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
          ⟨n + r'.val * n + i.val, hltW r'.val r'.isLt i⟩), ?_⟩
    ext x'
    have hag' : AgreeOff (verifierWitnessEmb n)
        ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := (hagree_eq x' _).mpr hag
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply,
      ite_eq_left hag', fourCopyWitness, Function.comp_apply]
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨r, hr⟩ : Fin 4)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r' hr' => congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hrne : r'.val ≠ r := fun h => (Finset.mem_erase.mp hr').1 (Fin.ext h)
      have hidx : e4 ⟨r'.val * n + i.val, hlt4 r'.val r'.isLt i⟩ =
          ⟨n + r'.val * n + i.val, hltW r'.val r'.isLt i⟩ := by
        apply Fin.ext
        simp only [e4, verifierWitnessEmb, blockEmb_apply_val]
        omega
      have hnot : ¬∃ k : Fin n, copyWitnessEmb n r hr k =
          ⟨n + r'.val * n + i.val, hltW r'.val r'.isLt i⟩ := by
        rintro ⟨k, hk⟩
        have hval := congrArg Fin.val hk
        simp only [copyWitnessEmb, blockEmb_apply_val] at hval
        have hk_lt := k.isLt
        have hi_lt := i.isLt
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have hle : (r'.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega
        · have hle : (r + 1) * n ≤ r'.val * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega
      rw [hidx, splitEquiv_symm_apply_of_not _ _ _ _ hnot,
        splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    · refine congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hidx : e4 ⟨r * n + i.val, hlt4 r hr i⟩ = copyWitnessEmb n r hr i := by
        apply Fin.ext
        simp only [e4, verifierWitnessEmb, copyWitnessEmb, blockEmb_apply_val]
        omega
      rw [hidx, splitEquiv_symm_apply_wire]
  · refine ⟨0, ?_⟩
    ext x'
    have hnag' : ¬AgreeOff (verifierWitnessEmb n)
        ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := mt (hagree_eq x' _).mp hag
    simp only [copyWitnessSlice, zero_smul, WithLp.ofLp_zero, Pi.zero_apply, embedState_apply,
      ite_eq_right hnag']

/-- A single placed gate acting disjointly from copy `r`'s witness register preserves the property
that every witness slice on copy `r` is a scalar multiple of a fixed `n`-qubit state `u`. -/
private theorem placedGate_disjoint_preserves_slice {n r : ℕ} (hr : r < 4)
    (u : Qubits n) (g : PlacedGate (10 * n + 18))
    (hg : ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k)
    {φ' : Qubits (10 * n + 18)} (hφ' : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) :
    ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (g.eval φ') ext = c • u := by
  intro ext
  choose coeff hcoeff using hφ'
  let emb := copyWitnessEmb n r hr
  refine ⟨∑ ext', (g.matrix : Matrix _ _ ℂ)
    ((splitEquiv emb).symm (fun _ => false, ext))
    ((splitEquiv emb).symm (fun _ => false, ext')) * coeff ext', ?_⟩
  ext x
  simp only [copyWitnessSlice, PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Fintype.sum_equiv (splitEquiv emb) _
    (fun p => (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
        ((splitEquiv emb).symm p) * φ'.ofLp ((splitEquiv emb).symm p))
    (fun z => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext' _ => ?_
  rw [Finset.sum_eq_single x]
  · have hcomp (e : _) : (splitEquiv emb).symm (x, e) ∘ g.wires =
        (splitEquiv emb).symm (fun _ => false, e) ∘ g.wires := funext fun i => by
      have hnot : ¬∃ k, emb k = g.wires i := fun ⟨k, hk⟩ => hg i k hk.symm
      rw [Function.comp_apply, Function.comp_apply,
        splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    have hstep (a b : Fin n → Bool)
        (hall : ∀ j, (¬∃ i, g.wires i = j) →
          (splitEquiv emb).symm (a, ext) j = (splitEquiv emb).symm (a, ext') j) :
        ∀ j, (¬∃ i, g.wires i = j) →
          (splitEquiv emb).symm (b, ext) j = (splitEquiv emb).symm (b, ext') j := fun j hj => by
      by_cases hje : ∃ k, emb k = j
      · obtain ⟨k, rfl⟩ := hje
        rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire]
      · have h := hall j hj
        rw [splitEquiv_symm_apply_of_not _ _ _ j hje,
          splitEquiv_symm_apply_of_not _ _ _ j hje] at h ⊢
        exact h
    have hmat :
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
          ((splitEquiv emb).symm (x, ext')) =
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (fun _ => false, ext))
          ((splitEquiv emb).symm (fun _ => false, ext')) := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply, hcomp ext, hcomp ext']
      exact if_congr ⟨hstep x _, hstep _ x⟩ rfl rfl
    have hval := congrArg (fun v : Qubits n => v.ofLp x) (hcoeff ext')
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
    rw [hmat, hval, mul_assoc]
  · intro x' _ hx'
    rw [PlacedGate.matrix_apply, ite_eq_right, zero_mul]
    intro hall
    exact hx' <| funext fun k => by
      have h := hall (emb k) fun ⟨i, hi⟩ => hg i k hi
      rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire] at h
      exact h.symm
  · simp

/-- Copy `r'` (`r' ≠ r`) preserves the witness-slice proportionality on copy `r`. -/
theorem copyCircuit_preserves_slice {n r' r : ℕ} (hn : 0 < n) (hr : r < 4)
    (hne : r' ≠ r) (U : UnitaryOracle) (u : Qubits n) {ψ : Qubits (10 * n + 18)}
    (hψ : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr ψ ext = c • u) :
    ∀ ext, ∃ c : ℂ,
      copyWitnessSlice hr
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r')).eval ψ) ext =
      c • u := by
  have hdisj : ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r'),
      ∀ (i : Fin g.arity) (k : Fin n), g.wires i ≠ copyWitnessEmb n r hr k := by
    intro g hg i k heq
    have h1 := copyInstructions_wires_in_block hn U g hg i
    rw [heq] at h1
    have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    rcases h1 with ⟨ha, hb⟩ | hanc
    · simp only [copyWitnessEmb, blockEmb_apply_val] at ha hb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r' + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
        have : r' * n + n ≤ r * n := by linarith
        omega
      · have : (r + 1) * n ≤ r' * n := Nat.mul_le_mul_right n (by omega)
        have : r * n + n ≤ r' * n := by linarith
        omega
    · have ha := hanc.le_wire
      simp only [copyWitnessEmb, blockEmb_apply_val, copyAncBase] at ha
      omega
  suffices hcirc : ∀ (C : Circuit (10 * n + 18)),
      (∀ g ∈ C, ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k) →
      ∀ (φ' : Qubits (10 * n + 18)),
        (∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) →
        ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (C.eval φ') ext = c • u from
    hcirc _ hdisj ψ hψ
  intro C
  induction C with
  | nil =>
    intro _ φ' hφ'
    simpa using hφ'
  | cons g gs ih =>
    intro hC φ' hφ'
    rw [Circuit.eval_cons]
    exact ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')) _
      (placedGate_disjoint_preserves_slice hr u g (hC g (List.mem_cons_self ..)) hφ')

/-! ### Exact 4-copy completeness (`= 1`) -/

/-- When every copy output qubit and the all-true flag are supported on `true` and the four
final-AND scratch ancillas are supported on `false`, `preimageFinalAndCodes` accepts with
probability `1`. -/
theorem preimageFinalAnd_measureProb_eq_one {n : ℕ}
    {φ₄ : Qubits (10 * n + 18)} (hnorm : ‖φ₄‖ = 1)
    (houts : ∀ (r : ℕ) (hr : r < 4), bitProj (copyOutFin n r hr) false φ₄ = 0)
    (h6n : bitProj ⟨6 * n, by omega⟩ false φ₄ = 0)
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
      (accepting (10 * n + 18)) = 1 := by
  let W := 10 * n + 18
  set final := (Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄
  have hcl_fin := isClassical_preimageFinalAndCodes n
  have hfrom_proj (q : Fin W) (hq : bitProj q false φ₄ = 0) (z : Fin W → Bool)
      (hzq : z q = false) : φ₄.ofLp z = 0 := by
    simpa only [bitProj_apply, hzq, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v : Qubits W => v.ofLp z) hq
  have hvanish : ∀ y ∈ (accepting W)ᶜ, final.ofLp y = 0 := by
    intro y hy
    rw [Finset.mem_compl, mem_accepting (by omega : 0 < W)] at hy
    have hy0 : y ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hy
    simp only [final]
    rw [Circuit.eval_ofCodes_apply hcl_fin]
    set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
    have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
      GateCode.classicalRun_classicalUnrun hcl_fin y
    by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero z hfbz
      rw [hrun, hy0] at h0
      have hread_out (r : ℕ) (hr : r < 4) :
          readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
        simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
      by_cases hb6 : readBit z (6 * n) = true
      · by_cases hall : ∀ r < 4, readBit z (copyAncBase n r + 1) = true
        · simp [hb6, hall 0 (by omega), hall 1 (by omega), hall 2 (by omega),
            hall 3 (by omega)] at h0
        · push Not at hall
          obtain ⟨r, hr, hrf⟩ := hall
          exact hfrom_proj (copyOutFin n r hr) (houts r hr) z
            ((hread_out r hr).symm.trans (Bool.eq_false_iff.mpr hrf))
      · exact hfrom_proj ⟨6 * n, by omega⟩ h6n z
          ((readBit_of_lt z (by omega : 6 * n < W)).symm.trans (Bool.eq_false_iff.mpr hb6))
    · push Not at hfbz
      obtain ⟨j, hj, hzj⟩ := hfbz
      exact hfb j hj z ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
  have hcompl0 : measureProb final (accepting W)ᶜ = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [hvanish y hy, norm_zero, zero_pow two_ne_zero]
  have hsum1 : measureProb final (accepting W) + measureProb final (accepting W)ᶜ = 1 := by
    rw [measureProb_compl,
      show ‖final‖ = 1 by simp only [final, LinearIsometryEquiv.norm_map, hnorm], one_pow]
    ring
  linarith

/-! ### Four-copy soundness (`≤ 81 / 256`) and malformed-input rejection (`= 0`) -/

/-- When the four final-AND scratch ancillas are supported on `false`, the acceptance probability
after `preimageFinalAndCodes` is bounded above by the squared norm of the projection onto all four
copy output qubits being `true`. -/
theorem preimageFinalAnd_measureProb_le_proj {n : ℕ}
    (φ₄ : Qubits (10 * n + 18))
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
        (accepting (10 * n + 18)) ≤
      ‖bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true φ₄)))‖ ^ 2 := by
  let W := 10 * n + 18
  have hcl_fin := isClassical_preimageFinalAndCodes n
  unfold measureProb
  rw [EuclideanSpace.norm_sq_eq]
  have hre :
      ∑ y ∈ accepting W, ‖((Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄).ofLp y‖ ^ 2 =
      ∑ z : Fin W → Bool,
        if (GateCode.classicalRun (preimageFinalAndCodes n) z) ⟨0, by omega⟩ = true then
          ‖φ₄.ofLp z‖ ^ 2 else 0 := by
    rw [← Finset.univ_inter (accepting W), ← Finset.sum_ite_mem]
    refine Fintype.sum_equiv
      ⟨GateCode.classicalUnrun (preimageFinalAndCodes n),
       GateCode.classicalRun (preimageFinalAndCodes n),
       GateCode.classicalRun_classicalUnrun hcl_fin,
       GateCode.classicalUnrun_classicalRun hcl_fin⟩ _ _ fun y => ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [Circuit.eval_ofCodes_apply hcl_fin, GateCode.classicalRun_classicalUnrun hcl_fin]
    exact if_congr (mem_accepting (by omega : 0 < W)) rfl rfl
  rw [hre]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
  · rw [readBit_preimageFinalAndCodes_zero z hfbz]
    have hread_out (r : ℕ) (hr : r < 4) :
        readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
      simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
    rw [hread_out 0 (by omega), hread_out 1 (by omega), hread_out 2 (by omega),
      hread_out 3 (by omega)]
    simp only [bitProj_apply]
    cases z (copyOutFin n 0 (by omega)) <;> cases z (copyOutFin n 1 (by omega)) <;>
      cases z (copyOutFin n 2 (by omega)) <;> cases z (copyOutFin n 3 (by omega)) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        norm_zero, zero_pow two_ne_zero]
    all_goals first
      | exact le_rfl
      | (split_ifs <;> linarith [sq_nonneg ‖φ₄.ofLp z‖])
  · push Not at hfbz
    obtain ⟨j, hj, hzj⟩ := hfbz
    have hφ0 : φ₄.ofLp z = 0 := hfb j hj z
      ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
    rw [hφ0]
    simp only [bitProj_apply, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> simp

/-- Four-copy product soundness bound: on a NO permutation `σ`, projecting all four copy output
qubits onto `true` after `evalFourCopies` reduces squared norm by at least `(3 / 4) ^ 4 = 81 / 256`,
even on arbitrarily entangled witnesses. -/
theorem evalFourCopies_soundness_norm_sq {n : ℕ} (hn : 6 ≤ n)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ₀ : Qubits (10 * n + 18)}
    (hanc : ∀ r < 4, AncZero n r φ₀) :
    ‖bitProj (copyOutFin n 3 (by omega)) true
      (bitProj (copyOutFin n 2 (by omega)) true
        (bitProj (copyOutFin n 1 (by omega)) true
          (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀))))‖ ^ 2 ≤
      (81 / 256 : ℝ) * ‖φ₀‖ ^ 2 := by
  let W := 10 * n + 18
  let C (r : ℕ) := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval
  have hn0 : 0 < n := by omega
  have hcomm_all :
      bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀)))) =
      bitProj (copyOutFin n 3 (by omega)) true
        (C 3 (bitProj (copyOutFin n 2 (by omega)) true
          (C 2 (bitProj (copyOutFin n 1 (by omega)) true
            (C 1 (bitProj (copyOutFin n 0 (by omega)) true (C 0 φ₀))))))) := by
    simp only [evalFourCopies, C]
    rw [← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 2 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true]
  have hstep (r : ℕ) (hr : r < 4) (ψ : Qubits W) (hψ : ∀ s, r ≤ s → s < 4 → AncZero n s ψ) :
      ‖bitProj (copyOutFin n r hr) true (C r ψ)‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ‖ ^ 2 ∧
        ∀ s, r + 1 ≤ s → s < 4 → AncZero n s (bitProj (copyOutFin n r hr) true (C r ψ)) :=
    ⟨copyCircuit_soundness_norm_sq hn hr hUn hno (hψ r le_rfl hr),
      fun s hs1 hs2 z j hj hzj => by
        simp only [bitProj_apply]
        split_ifs
        · exact copyCircuit_preserves_ancZero hn0 hr (by omega) U (hψ s (by omega) hs2) z j hj hzj
        · rfl⟩
  obtain ⟨hb0, ha1⟩ := hstep 0 (by omega) φ₀ (fun s _ hs => hanc s hs)
  obtain ⟨hb1, ha2⟩ := hstep 1 (by omega) _ ha1
  obtain ⟨hb2, ha3⟩ := hstep 2 (by omega) _ ha2
  obtain ⟨hb3, _⟩ := hstep 3 (by omega) _ ha3
  rw [hcomm_all]
  linarith

/-- Exact rejection on the empty input for any verifier family with `preimageVerifierDesc`. -/
theorem preimageVerifier_acceptProb_nil {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle)
    (w : Qubits (V.description 0).witnessLength) :
    V.acceptProb U [] w = 0 :=
  V.acceptProb_nil_of_description_eq U (by rw [hV]; rfl) w

/-- Exact rejection on short inputs `0 < |x| < 6` for any verifier with `preimageVerifierDesc`. -/
theorem preimageVerifier_acceptProb_small {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle) (x : List Bool)
    (h0 : x.length ≠ 0) (hlt6 : x.length < 6)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x w = 0 := by
  have hD : V.description x.length =
      { width := x.length + 1, witnessLength := 0,
        instructions := (GateCode.swapWireCodes 0 x.length).map fun g =>
          UnitaryOracleGateCode.gate ⟨false, g⟩ } := by
    rw [hV, preimageVerifierDesc, ite_eq_right h0, ite_eq_left hlt6]
  rw [V.acceptProb_eq_of_description_eq U x _ hD w, UnitaryOracleCircuit.toCircuit_map_gateCode]
  have hcl : GateCode.IsClassical (x.length + 1) (GateCode.swapWireCodes 0 x.length) :=
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Circuit.eval_ofCodes_apply hcl, embedState_apply]
  have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < x.length + 1)).mp hy
  have hdis : ¬AgreeOff
      (blockEmb x.length (by simpa only [hD] using (V.wellFormed x.length).input_le))
      (GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y)
      (inputState (x.length + 1) x) := by
    intro hagree
    set u := GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y
    have hsw := GateCode.readBit_classicalRun_swapWireCodes (width := x.length + 1)
      (by omega : 0 ≠ x.length) (by omega : 0 < x.length + 1)
      (by omega : x.length < x.length + 1) u
    rw [GateCode.classicalRun_classicalUnrun hcl, readBit_of_lt _ (by omega : 0 < x.length + 1),
      hy0, readBit_of_lt _ (by omega : x.length < x.length + 1)] at hsw
    have hu_ell := hagree ⟨x.length, by omega⟩ fun i => Fin.elim0 i
    have hinp_ell : inputState (x.length + 1) x ⟨x.length, by omega⟩ = false := by
      simpa only [readBit_of_lt _ (by omega : x.length < x.length + 1)] using
        readBit_inputState_of_le (x := x) (m := x.length + 1) le_rfl
    rw [hu_ell, hinp_ell] at hsw
    cases hsw
  rw [ite_eq_right hdis, norm_zero, zero_pow two_ne_zero]

/-- Exact rejection on inputs of length `≥ 6` containing a `false` bit. -/
theorem preimageVerifier_acceptProb_not_all_true_ge {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle)
    (x : List Bool) (hge6 : 6 ≤ x.length) (hfalse : x.all id = false)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x w = 0 := by
  let n := x.length
  let W := 10 * n + 18
  have hwlen : (V.description n).witnessLength = 4 * n := preimageVerifier_witnessLength_eq hV hge6
  let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
  rw [preimageVerifier_acceptProb_eq_of_len hV hge6 U x rfl w ψ hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set φ₀ : Qubits W := embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ
  set φ₄ := evalFourCopies n U φ₀
  have h6n_4 : ∀ z, z ⟨6 * n, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false (by omega) U ⟨6 * n, by omega⟩
      (fun r hr => not_inCopyBlock_6n hr) (preimagePrefix_bit_6n rfl ψ hfalse)
  have hfb_4 (j : ℕ) (hj : j < 4) :
      ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false (by omega) U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr)
      (preimagePrefix_bit_false rfl ψ ⟨10 * n + 13 + j, by omega⟩ (by
        dsimp only
        omega))
  have hcl_fin := isClassical_preimageFinalAndCodes n
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Circuit.eval_ofCodes_apply hcl_fin]
  set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
  have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
    GateCode.classicalRun_classicalUnrun hcl_fin y
  have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < W)).mp hy
  have hφz : φ₄.ofLp z = 0 := by
    by_cases hfb : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero z hfb
      rw [hrun, hy0] at h0
      by_cases hb6 : readBit z (6 * n) = true
      · exact h6n_4 z (by rwa [← readBit_of_lt z (by omega : 6 * n < W)])
      · rw [Bool.eq_false_iff.mpr hb6, Bool.false_and] at h0
        cases h0
    · push Not at hfb
      obtain ⟨j, hj, hzj⟩ := hfb
      exact hfb_4 j hj z (by
        rw [← readBit_of_lt z (by omega : 10 * n + 13 + j < W)]
        exact Bool.eq_true_of_not_eq_false hzj)
  rw [hφz, norm_zero, zero_pow two_ne_zero]

end Cslib.Quantum
