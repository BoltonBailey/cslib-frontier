/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.PauliStoneVonNeumann
import Mathlib.Tactic.NormNum

/-!
# Symplectic Clifford Normal Form for Hyperbolic Pauli Pairs

This module proves the symplectic Clifford normal form for families of `K` pairwise-commuting
hyperbolic Pauli pairs on `n` qubits: every such family `(P₁, P₂)` satisfies `K ≤ n` and admits
a Clifford unitary `U : unitaryGroup (Fin n → Bool) ℂ` mapping `(hermPauliOp (P₁ i), hermPauliOp
(P₂ i))` with **exact `+1` unsigned signs** to either canonical single-qubit `(X_i, Z_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XZ`) or canonical single-qubit `(X_i, Y_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XY`) on the first `K` qubits.

## Proof overview

1. **Symplectic basis completion (`Cslib.Quantum.exists_symplectic_basis_extension`):**
   Using the isotropic centralizer dimension bound (`K ≤ n`) and `𝔽₂`-linear symplectic projection,
   any `K` pairwise-commuting hyperbolic pairs in `(PauliVec n, pauliSymp)` extend to a full
   symplectic basis `(Xvec, Zvec) : Fin n → PauliVec n`.
2. **Clifford unitary via Pauli Stone–von Neumann:**
   Given a full symplectic basis `(Xvec, Zvec)` and signed Hermitian Pauli generators
   `A_j = ± hermPauliOp (Xvec j)`, `B_j = ± hermPauliOp (Zvec j)`, their ordered products
   (`pauliListProd`) form a `PauliRep (Fin n) (Fin n → Bool)`. Applying
   `PauliRep.exists_unitary_eq_pauli` yields a multiplicity-1 unitary `U` conjugating `A_j ↦ X_j`
   and `B_j ↦ Z_j` with exact `+1` signs. Because `(Xvec, Zvec)` spans `PauliVec n`, every Pauli
   operator is conjugated to a signed Pauli operator, certifying `IsCliffordUnitary U`.
3. **Canonical `(X, Z)` and `(X, Y)` normal forms:**
   Setting `A_j = hermPauliOp (Xvec j)` and `B_j = hermPauliOp (Zvec j)` yields
   `exists_clifford_hyperbolic_XZ`; replacing the first `K` generators `B_i` with
   `(-i) • (hermPauliOp (P₁ i) * hermPauliOp (P₂ i))` yields `exists_clifford_hyperbolic_XY`.

## Main results

* `Cslib.Quantum.exists_symplectic_basis_extension`:
  symplectic basis completion for `K` pairwise-commuting hyperbolic pairs in `PauliVec n`.
* `Cslib.Quantum.exists_clifford_hyperbolic_XZ`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Z_i)` with `+1`
  signs on the first `K` qubits.
* `Cslib.Quantum.exists_clifford_hyperbolic_XY`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Y_i)` with `+1`
  signs on the first `K` qubits.
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker

/-! ### 1. Symplectic bilinear form helpers and basis completion -/

/-- A linear combination of Paulis symplectic-orthogonal to `w` is symplectic-orthogonal to `w`. -/
theorem pauliSymp_sum_smul_eq_zero {n m : ℕ} (c : Fin m → ZMod 2)
    (V : Fin m → PauliVec n) (w : PauliVec n) (hw : ∀ i, pauliSymp (V i) w = 0) :
    pauliSymp (∑ i : Fin m, c i • V i) w = 0 := by
  simpa only [pauliSymp_sum_left, pauliSymp_smul_left, hw, mul_zero] using Finset.sum_const_zero

/-- Symplectic pairing of a linear combination `∑ i, c i • V i` with a dual vector `w` pairing
nontrivially only with `V j` extracts the `j`-th coefficient `c j`. -/
theorem pauliSymp_sum_smul_eq_single {n m : ℕ} (c : Fin m → ZMod 2)
    (V : Fin m → PauliVec n) (j : Fin m) (w : PauliVec n)
    (h1 : pauliSymp (V j) w = 1) (h0 : ∀ i, i ≠ j → pauliSymp (V i) w = 0) :
    pauliSymp (∑ i : Fin m, c i • V i) w = c j := by
  rw [pauliSymp_sum_left, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => by
    rw [pauliSymp_smul_left, h0 i hij, mul_zero], pauliSymp_smul_left, h1, mul_one]

private lemma hyperbolic_card_le {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    K ≤ n := by
  simpa [finrank_bot] using isotropic_centralizer_dim_le P₁ P₂ hpair
    (fun i j hij => ⟨(hcomm i j hij).1, (hcomm i j hij).2.1⟩) ⊥
    (by simp) Finset.univ (by simp)

private lemma exists_nonzero_symp_orth {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n) :
    ∃ u : PauliVec n, u ≠ 0 ∧ ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 := by
  let Φ : PauliVec n →ₗ[ZMod 2] (Fin K → ZMod 2) × (Fin K → ZMod 2) :=
    ⟨⟨fun p => (fun i => pauliSymp p (P₁ i), fun i => pauliSymp p (P₂ i)),
      fun _ _ => by ext <;> simp [pauliSymp_add_left]⟩,
      fun _ _ => by ext <;> simp [pauliSymp_smul_left]⟩
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, finrank_pauliVec] at hrk
    have hle : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * K :=
      (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_prod, two_mul])
    omega
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have h0 := LinearMap.mem_ker.mp hu
  exact ⟨u, hne, fun i => ⟨congrFun (congrArg Prod.fst h0) i, congrFun (congrArg Prod.snd h0) i⟩⟩

private lemma exists_hyperbolic_step {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ u v : PauliVec n, pauliSymp u v = 1 ∧
      ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 ∧
        pauliSymp v (P₁ i) = 0 ∧ pauliSymp v (P₂ i) = 0 := by
  obtain ⟨u, hu_ne, hu_orth⟩ := exists_nonzero_symp_orth hKlt P₁ P₂
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : PauliVec n, pauliSymp u v₀ = 1 := by
    by_contra hall
    exact hu_ne (pauliSymp_nondeg fun q => ZMod.ne_one_iff_eq_zero.mp (not_exists.mp hall q))
  let v : PauliVec n :=
    v₀ + (∑ i : Fin K, pauliSymp v₀ (P₂ i) • P₁ i) + ∑ i : Fin K, pauliSymp v₀ (P₁ i) • P₂ i
  refine ⟨u, v, ?_, fun j => ⟨(hu_orth j).1, (hu_orth j).2, ?_, ?_⟩⟩
  · simp [v, pauliSymp_add_right, pauliSymp_comm u (∑ _, _), hv₀,
      pauliSymp_sum_smul_eq_zero _ P₁ u fun i => by rw [pauliSymp_comm, (hu_orth i).1],
      pauliSymp_sum_smul_eq_zero _ P₂ u fun i => by rw [pauliSymp_comm, (hu_orth i).2]]
  · simp [v, pauliSymp_add_left, CharTwo.add_self_eq_zero,
      pauliSymp_sum_smul_eq_zero _ P₁ (P₁ j) fun i =>
        if h : i = j then h ▸ pauliSymp_self _ else (hcomm i j h).1,
      pauliSymp_sum_smul_eq_single _ P₂ j (P₁ j) (by rw [pauliSymp_comm, hpair j])
        fun i h => by rw [pauliSymp_comm, (hcomm j i h.symm).2.1]]
  · simp [v, pauliSymp_add_left, CharTwo.add_self_eq_zero,
      pauliSymp_sum_smul_eq_single _ P₁ j (P₂ j) (hpair j) fun i h => (hcomm i j h).2.1,
      pauliSymp_sum_smul_eq_zero _ P₂ (P₂ j) fun i =>
        if h : i = j then h ▸ pauliSymp_self _ else (hcomm i j h).2.2]

private lemma exists_symplectic_basis_aux {n : ℕ} :
    ∀ d K : ℕ, ∀ (hK : K + d = n) (P₁ P₂ : Fin K → PauliVec n),
      (∀ i, pauliSymp (P₁ i) (P₂ i) = 1) →
      (∀ i j, i ≠ j →
        pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) →
      ∃ (Xvec Zvec : Fin n → PauliVec n),
        (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₁ i ∧
          Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₂ i) ∧
        (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
        (∀ j k : Fin n, j ≠ k →
          pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
            pauliSymp (Zvec j) (Zvec k) = 0)
  | 0, K, hK, P₁, P₂, hpair, hcomm => by
    obtain rfl : K = n := by omega
    exact ⟨P₁, P₂, fun _ => ⟨rfl, rfl⟩, hpair, hcomm⟩
  | d + 1, K, hK, P₁, P₂, hpair, hcomm => by
    obtain ⟨u, v, huv, horth⟩ := exists_hyperbolic_step (by omega : K < n) P₁ P₂ hpair hcomm
    let P₁' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₁ ⟨i.val, h⟩ else u
    let P₂' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₂ ⟨i.val, h⟩ else v
    have hpair' (i : Fin (K + 1)) : pauliSymp (P₁' i) (P₂' i) = 1 := by
      by_cases h : i.val < K <;> simp [P₁', P₂', h, hpair, huv]
    have hcomm' (i j : Fin (K + 1)) (hij : i ≠ j) :
        pauliSymp (P₁' i) (P₁' j) = 0 ∧ pauliSymp (P₁' i) (P₂' j) = 0 ∧
          pauliSymp (P₂' i) (P₂' j) = 0 := by
      by_cases hi : i.val < K <;> by_cases hj : j.val < K
      · simpa [P₁', P₂', hi, hj] using
          hcomm ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun h => hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      · simpa [P₁', P₂', hi, hj, pauliSymp_comm _ u, pauliSymp_comm _ v] using
          ⟨(horth ⟨i.val, hi⟩).1, (horth ⟨i.val, hi⟩).2.2.1, (horth ⟨i.val, hi⟩).2.2.2⟩
      · simpa [P₁', P₂', hi, hj] using
          ⟨(horth ⟨j.val, hj⟩).1, (horth ⟨j.val, hj⟩).2.1, (horth ⟨j.val, hj⟩).2.2.2⟩
      · exact absurd (Fin.ext (by omega)) hij
    obtain ⟨Xvec, Zvec, hext, hbp, hbc⟩ :=
      exists_symplectic_basis_aux d (K + 1) (by omega) P₁' P₂' hpair' hcomm'
    exact ⟨Xvec, Zvec, fun i => by simpa [P₁', P₂', i.isLt] using hext ⟨i.val, by omega⟩, hbp, hbc⟩

/-- **Symplectic Basis Completion:** Every family of `K` pairwise-commuting hyperbolic Pauli pairs
on `n` qubits satisfies `K ≤ n` and extends to a full symplectic basis `(Xvec, Zvec)` of
`PauliVec n`. -/
theorem exists_symplectic_basis_extension {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (Xvec Zvec : Fin n → PauliVec n),
      (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₁ i ∧
        Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₂ i) ∧
      (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
      (∀ j k : Fin n, j ≠ k →
        pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
          pauliSymp (Zvec j) (Zvec k) = 0) :=
  have hKn : K ≤ n := hyperbolic_card_le P₁ P₂ hpair hcomm
  let ⟨Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_aux (n - K) K (by omega) P₁ P₂ hpair hcomm
  ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩

/-! ### 2. Ordered Pauli products and Clifford unitary from a symplectic Pauli representation -/

private lemma unitary_conj_mul {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    U.val * (M * N) * U.valᴴ = (U.val * M * U.valᴴ) * (U.val * N * U.valᴴ) := by
  have hU1 : U.valᴴ * U.val = 1 := by simpa [star_eq_conjTranspose] using U.property.1
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hU1, Matrix.one_mul]

private lemma pauliListProd_eq_one_of_forall_false {n : ℕ}
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : Fin n → Bool) : ∀ l : List (Fin n), (∀ j ∈ l, a j = false) → pauliListProd M a l = 1
  | [], _ => rfl
  | j :: js, ha => by
    simp [pauliListProd, ha j List.mem_cons_self,
      pauliListProd_eq_one_of_forall_false M a js fun k hk => ha k (List.mem_cons_of_mem j hk)]

private lemma pauliListProd_isHermitian {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : ∀ j, (M j).IsHermitian) (hC : ∀ j k, M j * M k = M k * M j)
    (a : Fin n → Bool) : ∀ l : List (Fin n), (pauliListProd M a l).IsHermitian
  | [] => Matrix.isHermitian_one
  | j :: js => by
    rw [pauliListProd, IsHermitian, conjTranspose_mul, (pauliListProd_isHermitian hH hC a js).eq]
    cases a j
    · simp
    · simpa [(hH j).eq] using (pauliListProd_comm a js fun k _ => hC j k).symm

private lemma pauliListProd_single {n : ℕ}
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (k : Fin n) : ∀ l : List (Fin n), l.Nodup → k ∈ l →
    pauliListProd M (Pi.single k true) l = M k
  | [], _, hk => absurd hk List.not_mem_nil
  | j :: js, hnodup, hk => by
    rw [List.nodup_cons] at hnodup
    rcases eq_or_ne j k with rfl | hjk
    · simpa [pauliListProd] using congrArg (M j * ·)
        (pauliListProd_eq_one_of_forall_false M (Pi.single j true) js fun r hr =>
          Pi.single_eq_of_ne (M := fun _ => Bool) (fun h : r = j => hnodup.1 (h ▸ hr)) true)
    · simpa [pauliListProd, Pi.single_eq_of_ne (M := fun _ => Bool) hjk true] using
        pauliListProd_single M k js hnodup.2 ((List.mem_cons.mp hk).resolve_left (Ne.symm hjk))

private lemma mul_pauliListProd_sign {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {s : Fin n → Bool}
    (hcomm : ∀ j, N * M j = (signVal (s j) : ℂ) • (M j * N))
    (a : Fin n → Bool) : ∀ l : List (Fin n),
    N * pauliListProd M a l =
      (signVal (l.map fun j => a j * s j).sum : ℂ) • (pauliListProd M a l * N)
  | [] => by simp [pauliListProd, Bool.zero_eq_false, signVal_false]
  | j :: js => by
    have hstep : N * (if a j then M j else 1) =
        (signVal (a j * s j) : ℂ) • ((if a j then M j else 1) * N) := by
      cases a j <;> simp [Bool.mul_eq_and, signVal_false, hcomm j]
    simp only [pauliListProd, List.map_cons, List.sum_cons]
    rw [← Matrix.mul_assoc, hstep, Matrix.smul_mul, Matrix.mul_assoc,
      mul_pauliListProd_sign hcomm a js, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    exact_mod_cast (signVal_xor (a j * s j) _).symm

private lemma pauliListProd_mul_pauliListProd_sign {n : ℕ}
    {A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hanti : ∀ k j, B k * A j = (signVal (decide (j = k)) : ℂ) • (A j * B k))
    (a b : Fin n → Bool) :
    pauliListProd B b (List.finRange n) * pauliListProd A a (List.finRange n) =
      (signVal (a ⬝ᵥ b) : ℂ) •
        (pauliListProd A a (List.finRange n) * pauliListProd B b (List.finRange n)) := by
  have hflip {s : Bool} {X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
      (h : X = (signVal s : ℂ) • Y) : Y = (signVal s : ℂ) • X := by
    rw [h, smul_smul, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul]
  have hA (k : Fin n) : pauliListProd A a (List.finRange n) * B k =
      (signVal (a k) : ℂ) • (B k * pauliListProd A a (List.finRange n)) := hflip <| by
    have h := mul_pauliListProd_sign (hanti k) a (List.finRange n)
    rw [← Fin.sum_univ_def, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      fun j _ hjk => by simp [hjk, Bool.mul_eq_and, Bool.zero_eq_false]] at h
    simpa [Bool.mul_eq_and] using h
  exact hflip <| by
    simpa [← Fin.sum_univ_def, show (∑ j : Fin n, b j * a j) = a ⬝ᵥ b from dotProduct_comm b a]
      using mul_pauliListProd_sign hA b (List.finRange n)

private lemma pauliMulPhase_ne_zero {n : ℕ} (p q : PauliVec n) : pauliMulPhase p q ≠ 0 := by
  rcases pauliMulPhase_mem p q with h | h | h | h <;> rw [h] <;> norm_num [Complex.I_ne_zero]

private lemma pauliListProd_exists_pauli_phase {n : ℕ}
    (v : Fin n → PauliVec n) (s : Fin n → Bool) (a : Fin n → Bool) : ∀ l : List (Fin n),
    ∃ c : ℂ, c ≠ 0 ∧ pauliListProd (fun j => (signVal (s j) : ℂ) • hermPauliOp (v j)) a l =
        c • hermPauliOp (l.map fun j => if a j then v j else 0).sum
  | [] => ⟨1, one_ne_zero, by simp [pauliListProd]⟩
  | j :: js => by
    obtain ⟨c₂, hc₂, hjs⟩ := pauliListProd_exists_pauli_phase v s a js
    cases haj : a j
    · exact ⟨c₂, hc₂, by simpa [pauliListProd, haj] using hjs⟩
    · set q := (js.map fun j => if a j then v j else 0).sum
      refine ⟨c₂ * ((signVal (s j) : ℂ) * pauliMulPhase (v j) q),
        mul_ne_zero hc₂ (mul_ne_zero (by cases s j <;> simp [signVal]) (pauliMulPhase_ne_zero _ _)),
        by simp only [pauliListProd, haj, ↓reduceIte, hjs, Matrix.smul_mul, Matrix.mul_smul,
          hermPauliOp_mul, smul_smul, List.map_cons, List.sum_cons, q]⟩

private lemma pauliVec_symplectic_decomp {n : ℕ} (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (p : PauliVec n) :
    let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
    let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
    p = ((List.finRange n).map fun j => if a j then Xvec j else 0).sum +
        ((List.finRange n).map fun j => if b j then Zvec j else 0).sum := by
  intro a b
  let S (x : PauliVec n) : PauliVec n := (∑ j, x.1 j • Xvec j) + ∑ j, x.2 j • Zvec j
  let Ψ (q : PauliVec n) : PauliVec n :=
    (fun j => pauliSymp q (Zvec j), fun j => pauliSymp q (Xvec j))
  have hΨS (x : PauliVec n) : Ψ (S x) = x := Prod.ext
    (funext fun k => by
      simp [Ψ, S, pauliSymp_add_left,
        pauliSymp_sum_smul_eq_single _ Xvec k _ (hbp k) fun j h => (hbc j k h).2.1,
        pauliSymp_sum_smul_eq_zero _ Zvec _ fun j =>
          if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).2.2])
    (funext fun k => by
      simp [Ψ, S, pauliSymp_add_left,
        pauliSymp_sum_smul_eq_zero _ Xvec _ fun j =>
          if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).1,
        pauliSymp_sum_smul_eq_single _ Zvec k _ (by rw [pauliSymp_comm, hbp k])
          fun j h => by rw [pauliSymp_comm, (hbc k j h.symm).2.1]])
  have hite (c : ZMod 2) (v : PauliVec n) : (if c = 0 then 0 else v) = c • v := by
    rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp
  simpa [S, Ψ, ← Fin.sum_univ_def, a, b, hite] using
    (Finite.injective_iff_surjective.mpr fun x => ⟨S x, hΨS x⟩) (hΨS (Ψ p)).symm

private lemma exists_sign_of_smul_hermPauliOp_sq_one {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {c : ℂ} {q : PauliVec n}
    (hM : M = c • hermPauliOp q) (hsq : M * M = 1) :
    ∃ s : Bool, M = (if s then (-1 : ℂ) else 1) • hermPauliOp q := by
  rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self] at hsq
  have h00 : c ^ 2 = 1 := by simpa [sq] using congrFun (congrFun hsq 0) 0
  rcases sq_eq_one_iff.mp h00 with rfl | rfl
  · exact ⟨false, by simpa using hM⟩
  · exact ⟨true, by simpa using hM⟩

private lemma exists_unitary_of_pauliRep_fin {n : ℕ} (R : PauliRep (Fin n) (Fin n → Bool)) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ,
      (∀ a : Fin n → Bool, U.val * R.X a * U.valᴴ = pauliXPow a) ∧
      (∀ b : Fin n → Bool, U.val * R.Z b * U.valᴴ = pauliZPow b) := by
  obtain ⟨L, Φ, hΦ1, hΦ2, hRX, hRZ⟩ := R.exists_unitary_eq_pauli
  have hLcard : L.card = 1 := by
    have htr := Matrix.trace_mul_comm Φ Φᴴ
    simp only [hΦ2, hΦ1, Matrix.trace_one, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at htr
    have hnat : 2 ^ n = 2 ^ n * L.card := Nat.cast_injective (by exact_mod_cast htr)
    exact (Nat.mul_right_inj (pow_ne_zero n two_ne_zero)).mp (by omega)
  obtain ⟨l₀_val, hL_eq⟩ := Finset.card_eq_one.mp hLcard
  let l₀ : L := ⟨l₀_val, hL_eq ▸ Finset.mem_singleton_self l₀_val⟩
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y => Φ x (y, l₀)
  have hVhV : Vᴴ * V = 1 := Matrix.ext fun x y => by
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Prod.mk.injEq,
      and_true] using congrFun (congrFun hΦ1 (x, l₀)) (y, l₀)
  let U : unitaryGroup (Fin n → Bool) ℂ :=
    ⟨Vᴴ, Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using hVhV)⟩
  have hsumL {f : L → ℂ} : ∑ l : L, f l = f l₀ :=
    Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ l₀) fun l _ hl =>
      absurd (Subtype.ext (Finset.mem_singleton.mp (hL_eq ▸ l.property))) hl
  have hconj (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (hM : M = Φ * (N ⊗ₖ (1 : Matrix L L ℂ)) * Φᴴ) : U.val * M * U.valᴴ = N := by
    have hMV : M = V * N * Vᴴ := hM.trans <| Matrix.ext fun x y => by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.conjTranspose_apply, hsumL, ↓reduceIte, mul_one]
      rfl
    simp [U, hMV, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVhV]
  exact ⟨U, fun a => hconj _ _ (hRX a), fun b => hconj _ _ (hRZ b)⟩

private lemma isCliffordUnitary_of_symplectic_pauliRep {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n) (s : Fin n → Bool)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    {U : unitaryGroup (Fin n → Bool) ℂ}
    (hUX : ∀ a : Fin n → Bool,
      U.val * pauliListProd (fun j => hermPauliOp (Xvec j)) a (List.finRange n) * U.valᴴ =
        pauliXPow a)
    (hUZ : ∀ b : Fin n → Bool,
      U.val * pauliListProd (fun j => (signVal (s j) : ℂ) • hermPauliOp (Zvec j)) b
        (List.finRange n) * U.valᴴ = pauliZPow b) :
    IsCliffordUnitary U := by
  intro p
  let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
  let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
  obtain ⟨c₁, hc₁, hXa⟩ :=
    pauliListProd_exists_pauli_phase Xvec (fun _ => false) a (List.finRange n)
  obtain ⟨c₂, hc₂, hZb⟩ := pauliListProd_exists_pauli_phase Zvec s b (List.finRange n)
  simp only [signVal_false, Complex.ofReal_one, one_smul] at hXa
  set px := ((List.finRange n).map fun j => if a j then Xvec j else 0).sum
  set pz := ((List.finRange n).map fun j => if b j then Zvec j else 0).sum
  let q : PauliVec n := (toZModSpace (Fin n) a, toZModSpace (Fin n) b)
  have hUprod : U.val * (pauliListProd (fun j => hermPauliOp (Xvec j)) a (List.finRange n) *
      pauliListProd (fun j => (signVal (s j) : ℂ) • hermPauliOp (Zvec j)) b (List.finRange n)) *
      U.valᴴ = (-Complex.I) ^ yCount q • hermPauliOp q := by
    rw [unitary_conj_mul U, hUX a, hUZ b, hermPauliOp, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, smul_smul, ← mul_pow]
    simp
  simp only [hXa, hZb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul] at hUprod
  rw [← pauliVec_symplectic_decomp Xvec Zvec hbp hbc p] at hUprod
  have hc_ne : c₂ * (c₁ * pauliMulPhase px pz) ≠ 0 :=
    mul_ne_zero hc₂ (mul_ne_zero hc₁ (pauliMulPhase_ne_zero px pz))
  refine ⟨q, exists_sign_of_smul_hermPauliOp_sq_one
    (c := (c₂ * (c₁ * pauliMulPhase px pz))⁻¹ * (-Complex.I) ^ yCount q) ?_ ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] using
      congrArg ((c₂ * (c₁ * pauliMulPhase px pz))⁻¹ • ·) hUprod
  · simpa [← unitary_conj_mul U, hermPauliOp_mul_self, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp U.property

private lemma exists_clifford_of_symplectic_paulis {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n) (s : Fin n → Bool)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ j : Fin n,
        U.val * hermPauliOp (Xvec j) * U.valᴴ = hermPauliOp (Pi.single j 1, 0) ∧
        U.val * ((signVal (s j) : ℂ) • hermPauliOp (Zvec j)) * U.valᴴ =
          hermPauliOp (0, Pi.single j 1) := by
  let A (j : Fin n) := hermPauliOp (Xvec j)
  let B (j : Fin n) := (signVal (s j) : ℂ) • hermPauliOp (Zvec j)
  have hAC (j k : Fin n) : A j * A k = A k * A j := by
    rw [show A j * A k = _ from hermPauliOp_mul_comm_iff (Xvec j) (Xvec k)]
    simp [A, if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).1]
  have hBC (j k : Fin n) : B j * B k = B k * B j := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hermPauliOp_mul_comm_iff]
    simp [if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).2.2, mul_comm]
  have hBA (k j : Fin n) : B k * A j = (signVal (decide (j = k)) : ℂ) • (A j * B k) := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hermPauliOp_mul_comm_iff, pauliSymp_comm]
    rcases eq_or_ne j k with rfl | hjk
    · simp [hbp, signVal_true]
    · simp [(hbc j k hjk).2.1, hjk, signVal_false]
  obtain ⟨U, hUX, hUZ⟩ := exists_unitary_of_pauliRep_fin
    ⟨fun a => pauliListProd A a (List.finRange n), fun b => pauliListProd B b (List.finRange n),
     fun a => pauliListProd_isHermitian (fun j => hermPauliOp_isHermitian (Xvec j)) hAC a _,
     fun b => pauliListProd_isHermitian
       (fun j => by simp [B, IsHermitian, (hermPauliOp_isHermitian _).eq]) hBC b _,
     fun a a' => pauliListProd_mul a a' _ (fun i _ j _ => hAC i j)
       fun i _ => hermPauliOp_mul_self _,
     fun b b' => pauliListProd_mul b b' _ (fun i _ j _ => hBC i j) fun i _ => by
       simp [B, smul_smul, signVal_mul_self, hermPauliOp_mul_self],
     pauliListProd_eq_one_of_forall_false A 0 _ fun _ _ => rfl,
     pauliListProd_eq_one_of_forall_false B 0 _ fun _ _ => rfl,
     fun a b => pauliListProd_mul_pauliListProd_sign hBA a b⟩
  dsimp only at hUX hUZ
  refine ⟨U, isCliffordUnitary_of_symplectic_pauliRep Xvec Zvec s hbp hbc hUX hUZ, fun j => ?_⟩
  change U.val * A j * U.valᴴ = _ ∧ U.val * B j * U.valᴴ = _
  rw [← pauliListProd_single A j _ (List.nodup_finRange n) (List.mem_finRange j),
    ← pauliListProd_single B j _ (List.nodup_finRange n) (List.mem_finRange j),
    hUX, hUZ, ← bitEquiv_symm_true, ← toZModSpace_single j true, hermPauliOp_of_X, hermPauliOp_of_Z]
  exact ⟨rfl, rfl⟩

/-! ### 3. Canonical `(X, Z)` and `(X, Y)` Clifford normal forms -/

/-- **Symplectic Clifford Normal Form `(X, Z)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Z_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XZ {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ = hermPauliOp (0, Pi.single ⟨i.val, by omega⟩ 1) := by
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ := exists_symplectic_basis_extension P₁ P₂ hpair hcomm
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec (fun _ => false) hbp hbc
  exact ⟨hKn, U, hU, fun i => by
    simpa [(hext i).1, (hext i).2, signVal_false] using hact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩⟩

private lemma negI_mul_anticomm_pauli_signed {n : ℕ} {p q : PauliVec n}
    (hpq : pauliSymp p q = 1) :
    ∃ s : Bool, (-Complex.I) • (hermPauliOp p * hermPauliOp q) =
      (signVal s : ℂ) • hermPauliOp (p + q) := by
  have hanti : hermPauliOp q * hermPauliOp p = -(hermPauliOp p * hermPauliOp q) := by
    rw [hermPauliOp_mul_comm_iff, pauliSymp_comm, hpq]
    simp
  obtain ⟨s, hs⟩ := exists_sign_of_smul_hermPauliOp_sq_one (by rw [hermPauliOp_mul, smul_smul]) <|
    calc ((-Complex.I) • (hermPauliOp p * hermPauliOp q)) *
          ((-Complex.I) • (hermPauliOp p * hermPauliOp q))
        = -(hermPauliOp p * (hermPauliOp q * hermPauliOp p) * hermPauliOp q) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
              neg_one_smul, Matrix.mul_assoc]
      _ = 1 := by simp [hanti, ← Matrix.mul_assoc, hermPauliOp_mul_self]
  exact ⟨s, by cases s <;> simpa [signVal] using hs⟩

/-- **Symplectic Clifford Normal Form `(X, Y)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Y_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XY {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ =
          hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, Pi.single ⟨i.val, by omega⟩ 1) := by
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ := exists_symplectic_basis_extension P₁ (P₁ + P₂)
    (fun i => by simp [pauliSymp_add_right, pauliSymp_self, hpair i])
    (fun i j hij => ⟨(hcomm i j hij).1,
      by simp [pauliSymp_add_right, (hcomm i j hij).1, (hcomm i j hij).2.1],
      by simp [pauliSymp_add_left, pauliSymp_add_right, (hcomm i j hij).1, (hcomm i j hij).2.1,
          pauliSymp_comm (P₂ i) (P₁ j), (hcomm j i hij.symm).2.1, (hcomm i j hij).2.2]⟩)
  choose s hs using fun i : Fin K => negI_mul_anticomm_pauli_signed (hpair i)
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec
    (fun j => if h : j.val < K then s ⟨j.val, h⟩ else false) hbp hbc
  refine ⟨hKn, U, hU, fun i => ?_⟩
  let i' : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
  obtain ⟨hAi, hBi⟩ := hact i'
  rw [(hext i).1] at hAi
  rw [(hext i).2, dite_eq_left i.isLt, Pi.add_apply, ← hs i] at hBi
  have hP2 : hermPauliOp (P₂ i) = Complex.I •
      (hermPauliOp (P₁ i) * ((-Complex.I) • (hermPauliOp (P₁ i) * hermPauliOp (P₂ i)))) := by
    simp [smul_smul, ← Matrix.mul_assoc, hermPauliOp_mul_self]
  refine ⟨hAi, ?_⟩
  rw [hP2, Matrix.mul_smul, Matrix.smul_mul, unitary_conj_mul U, hAi, hBi,
    ← bitEquiv_symm_true, ← toZModSpace_single i' true, hermPauliOp_of_X, hermPauliOp_of_Z,
    ← pauliXWithY, ← hermPauliOp_eq_pauliXWithY (Pi.single_eq_same (M := fun _ => Bool) i' true),
    toZModSpace_single, bitEquiv_symm_true]

end Cslib.Quantum
