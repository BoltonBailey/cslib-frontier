/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.LocalHamiltonian
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CSS quantum error-correcting codes, coset clusters, and energy-syndrome bounds

A binary **Calderbank-Shor-Steane (CSS) code** ([CalderbankShor1996], [Steane1996]) on `n` qubits
is specified by a pair of binary parity-check matrices `hx : Matrix (Fin mX) (Fin n) Bool` and
`hz : Matrix (Fin mZ) (Fin n) Bool` whose rows are pairwise orthogonal over `𝔽₂`
(`Cslib.Quantum.CSSCode`). Its `X`- and `Z`-codes `codeX = ker hx` and `codeZ = ker hz` contain
the dual stabilizer row spaces `stabZ = codeZ⊥ ≤ codeX` and `stabX = codeX⊥ ≤ codeZ`, yielding
logical dimension `logicalDim = dim codeZ - dim stabX = dim codeX - dim stabZ ≥ n - mX - mZ` and
stabilizer cardinality identity `|stabX| · |stabZ| · 2^k = 2^n`.

To connect CSS codes with low-energy quantum states and clustering arguments
([EldarHarrow2017, §4, Cor. 43]; [AnshuBreuckmannNirkhe2023, §2]), this module develops four
tightly linked layers:

1. **CSS subspaces, distances, locality, and soundness** (`CSSCode.codeX`, `CSSCode.codeZ`,
   `CSSCode.stabX`, `CSSCode.stabZ`, `CSSCode.logicalDim`, `CSSCode.HasDistanceZ`,
   `CSSCode.HasDistanceX`, `CSSCode.IsLocal`, `codeDist`, `CSSCode.HasSoundnessZ`,
   `CSSCode.HasSoundnessX`): algebraic duality via `Cslib.Code.parityCheckCode` and
   `Cslib.BitString.orthogonal`, minimum Hamming distance to a binary subspace, and linear
   soundness (local testability) bounds relating syndrome weight to code distance.
2. **Coset clusters** (`CSSCode.clusterZ`, `CSSCode.clusterX`): `r`-fattened stabilizer cosets
   `{z | ∃ u ∈ stabX, d(z, c + u) ≤ r}`. Each cluster has cardinality at most
   `|stabX| · |B_H(n, r)|`; distinct logical cosets stay separated by at least `dZ - 2r` when
   `2r < dZ`; and a complete family of `2^k` logical coset representatives partitions the
   `r`-neighborhood `{z | codeDist codeZ z ≤ r}` into pairwise disjoint clusters.
3. **Computational/`X`-basis marginals** (`diagProbZ`, `diagProbX`): reusing the canonical
   `n`-qubit Hadamard matrix `Cslib.Quantum.hadamardN` from `HadamardTransform`, defines the
   probability distributions `p_Z(z) = ρ_{z,z}` and `p_X(x) = (H^{⊗n} ρ H^{⊗n})_{x,x}` of a
   density matrix `ρ`.
4. **CSS check Hamiltonians and Markov clustering** (`CSSCode.toCheckHamiltonian`,
   `CSSCode.energy_eq_expected_syndrome`, `CSSCode.markov_codeDistZ_gt_le`,
   `CSSCode.markov_codeDistX_gt_le`, `CSSCode.markov_notMem_codeZ_le`,
   `CSSCode.markov_notMem_codeX_le`): every CSS code defines a commuting, frustration-free
   `CheckHamiltonian` whose unnormalized energy equals the sum of expected `X`- and `Z`-syndrome
   weights; combined with soundness, Markov's inequality concentrates `p_Z` and `p_X` on the
   `r`-neighborhoods of `codeZ` and `codeX`.

## Main definitions

* `Cslib.Quantum.CSSCode`: a binary CSS code `(hx, hz)` with pairwise orthogonal rows.
* `Cslib.Quantum.CSSCode.dual`: the `X ↔ Z` dual CSS code.
* `Cslib.Quantum.CSSCode.codeX`, `Cslib.Quantum.CSSCode.codeZ`,
  `Cslib.Quantum.CSSCode.stabX`, `Cslib.Quantum.CSSCode.stabZ`,
  `Cslib.Quantum.CSSCode.logicalDim`: CSS subspaces and number of logical qubits.
* `Cslib.Quantum.CSSCode.HasDistanceZ`, `Cslib.Quantum.CSSCode.HasDistanceX`,
  `Cslib.Quantum.CSSCode.IsLocal`, `Cslib.Quantum.codeDist`,
  `Cslib.Quantum.CSSCode.HasSoundnessZ`, `Cslib.Quantum.CSSCode.HasSoundnessX`:
  quantum distances, check locality, Hamming distance to a subspace, and soundness.
* `Cslib.Quantum.CSSCode.clusterZ`, `Cslib.Quantum.CSSCode.clusterX`:
  `r`-fattened stabilizer cosets in the `Z`- and `X`-bases.
* `Cslib.Quantum.diagProbZ`, `Cslib.Quantum.diagProbX`:
  `Z`- and `X`-basis diagonal measurement distributions of a state.
* `Cslib.Quantum.CSSCode.toCheckHamiltonian`: the CSS stabilizer check Hamiltonian.

## Main results

* `Cslib.Quantum.CSSCode.stabX_le_codeZ`, `Cslib.Quantum.CSSCode.stabZ_le_codeX`,
  `Cslib.Quantum.CSSCode.logicalDim_eq_X`, `Cslib.Quantum.CSSCode.n_sub_mX_sub_mZ_le_logicalDim`,
  `Cslib.Quantum.CSSCode.card_stabX_mul_card_stabZ`: CSS duality and dimension/cardinality laws.
* `Cslib.Quantum.CSSCode.card_clusterZ_le`, `Cslib.Quantum.CSSCode.clusterZ_separated`,
  `Cslib.Quantum.CSSCode.exists_cosetRepsZ`, `Cslib.Quantum.CSSCode.biUnion_clusterZ_eq` (and
  their `X`-duals): size, separation, and covering properties of `r`-fattened coset clusters.
* `Cslib.Quantum.CSSCode.toCheckHamiltonian_commuting`,
  `Cslib.Quantum.CSSCode.toCheckHamiltonian_frustrationFree`,
  `Cslib.Quantum.CSSCode.energy_eq_expected_syndrome`: commutativity, frustration-freeness, and
  the exact energy-syndrome identity.
* `Cslib.Quantum.CSSCode.markov_codeDistZ_gt_le`, `Cslib.Quantum.CSSCode.markov_codeDistX_gt_le`,
  `Cslib.Quantum.CSSCode.markov_notMem_codeZ_le`, `Cslib.Quantum.CSSCode.markov_notMem_codeX_le`:
  Markov concentration of `Z`- and `X`-basis distributions onto low-distance code neighborhoods.

## References

* [A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
* [L. Eldar and A. W. Harrow, *Local Hamiltonians Whose Ground States Are Hard to Approximate*]
  [EldarHarrow2017], §4, Cor. 43
* [A. Anshu, N. P. Breuckmann, and C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*]
  [AnshuBreuckmannNirkhe2023], §2
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-! ### 1. CSS codes, subspaces, distances, locality, and soundness -/

/-- A binary **CSS quantum error-correcting code** ([CalderbankShor1996], [Steane1996]) on `n`
qubits with `mX` `X`-checks and `mZ` `Z`-checks whose binary parity-check rows are pairwise
orthogonal over `𝔽₂`. -/
structure CSSCode (n mX mZ : ℕ) where
  /-- Parity-check matrix whose rows define the `X`-stabilizer checks. -/
  hx : Matrix (Fin mX) (Fin n) Bool
  /-- Parity-check matrix whose rows define the `Z`-stabilizer checks. -/
  hz : Matrix (Fin mZ) (Fin n) Bool
  /-- Every `X`-check row is orthogonal over `𝔽₂` to every `Z`-check row. -/
  orth : ∀ (i : Fin mX) (j : Fin mZ), hx i ⬝ᵥ hz j = false

namespace CSSCode

variable {n mX mZ : ℕ}

/-- Swapping the `X`- and `Z`-check matrices yields the dual CSS code. -/
@[expose] def dual (C : CSSCode n mX mZ) : CSSCode n mZ mX where
  hx := C.hz
  hz := C.hx
  orth j i := by
    rw [dotProduct_comm]
    exact C.orth i j

/-- The classical binary code `ker hx` of strings commuting with all `X`-checks. -/
@[expose] def codeX (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.Code.parityCheckCode C.hx

/-- The classical binary code `ker hz` of strings commuting with all `Z`-checks. -/
@[expose] def codeZ (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.Code.parityCheckCode C.hz

/-- The `X`-stabilizer subspace `codeX⊥` (the row space of `hx`). -/
@[expose] def stabX (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.BitString.orthogonal C.codeX

/-- The `Z`-stabilizer subspace `codeZ⊥` (the row space of `hz`). -/
@[expose] def stabZ (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.BitString.orthogonal C.codeZ

instance instDecidableMemCodeX (C : CSSCode n mX mZ) : DecidablePred (· ∈ C.codeX) :=
  Cslib.Code.instDecidableMemParityCheckCode C.hx

instance instDecidableMemCodeZ (C : CSSCode n mX mZ) : DecidablePred (· ∈ C.codeZ) :=
  Cslib.Code.instDecidableMemParityCheckCode C.hz

/-- Every `X`-check row lies in `stabX`. -/
theorem hx_row_mem_stabX (C : CSSCode n mX mZ) (i : Fin mX) : C.hx i ∈ C.stabX :=
  Cslib.BitString.mem_orthogonal.mpr fun _ hx =>
    (dotProduct_comm _ _).trans (Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hx i)

/-- Every `Z`-check row lies in `stabZ`. -/
theorem hz_row_mem_stabZ (C : CSSCode n mX mZ) (j : Fin mZ) : C.hz j ∈ C.stabZ :=
  C.dual.hx_row_mem_stabX j

/-- Every `Z`-check row lies in `codeX`. -/
theorem hz_row_mem_codeX (C : CSSCode n mX mZ) (j : Fin mZ) : C.hz j ∈ C.codeX :=
  Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mpr fun i => C.orth i j

/-- Every `X`-check row lies in `codeZ`. -/
theorem hx_row_mem_codeZ (C : CSSCode n mX mZ) (i : Fin mX) : C.hx i ∈ C.codeZ :=
  C.dual.hz_row_mem_codeX i

/-- Orthogonality of `hx` and `hz` implies `stabX ≤ codeZ`. -/
theorem stabX_le_codeZ (C : CSSCode n mX mZ) : C.stabX ≤ C.codeZ := fun _ hz =>
  Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mpr fun j =>
    Cslib.BitString.mem_orthogonal.mp hz _ (C.hz_row_mem_codeX j)

/-- Orthogonality of `hx` and `hz` implies `stabZ ≤ codeX`. -/
theorem stabZ_le_codeX (C : CSSCode n mX mZ) : C.stabZ ≤ C.codeX :=
  C.dual.stabX_le_codeZ

/-- Dimension duality for the `X` sector: `dim stabX + dim codeX = n`. -/
theorem finrank_stabX_add_codeX (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabX + Module.finrank Bool C.codeX = n := by
  rw [stabX]
  simpa only [Fintype.card_fin] using
    Cslib.BitString.finrank_orthogonal_add_finrank_bool C.codeX

/-- Dimension duality for the `Z` sector: `dim stabZ + dim codeZ = n`. -/
theorem finrank_stabZ_add_codeZ (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabZ + Module.finrank Bool C.codeZ = n :=
  C.dual.finrank_stabX_add_codeX

private theorem finrank_mono_bool {U V : Submodule Bool (Fin n → Bool)} (hUV : U ≤ V) :
    Module.finrank Bool U ≤ Module.finrank Bool V := by
  rw [← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) U,
    ← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) V]
  exact Submodule.finrank_mono ((Cslib.BitString.submoduleZModIso (Fin n)).monotone hUV)

/-- `dim stabX ≤ dim codeZ`. -/
theorem finrank_stabX_le_codeZ (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabX ≤ Module.finrank Bool C.codeZ :=
  finrank_mono_bool C.stabX_le_codeZ

/-- `dim stabZ ≤ dim codeX`. -/
theorem finrank_stabZ_le_codeX (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabZ ≤ Module.finrank Bool C.codeX :=
  C.dual.finrank_stabX_le_codeZ

/-- The number of logical qubits `k = dim codeZ - dim stabX` encoded by `C`. -/
@[expose] noncomputable def logicalDim (C : CSSCode n mX mZ) : ℕ :=
  Module.finrank Bool C.codeZ - Module.finrank Bool C.stabX

/-- The logical dimension is symmetric between `X` and `Z`: `k = dim codeX - dim stabZ`. -/
theorem logicalDim_eq_X (C : CSSCode n mX mZ) :
    C.logicalDim = Module.finrank Bool C.codeX - Module.finrank Bool C.stabZ := by
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨C.finrank_stabX_add_codeX, C.finrank_stabZ_add_codeZ,
      C.finrank_stabX_le_codeZ, C.finrank_stabZ_le_codeX⟩
  rw [logicalDim]
  omega

/-- The dual CSS code has the same logical dimension. -/
theorem logicalDim_dual (C : CSSCode n mX mZ) : C.dual.logicalDim = C.logicalDim :=
  C.logicalDim_eq_X.symm

/-- The `X`-stabilizer dimension is at most `mX`. -/
theorem finrank_stabX_le_mX (C : CSSCode n mX mZ) : Module.finrank Bool C.stabX ≤ mX := by
  have h1 := C.finrank_stabX_add_codeX
  have h2 := Cslib.Code.finrank_parityCheckCode_bool_add_rank C.hx
  have h3 := Matrix.rank_le_card_height (C.hx.map Cslib.BitString.bitEquiv.symm)
  simp only [Fintype.card_fin] at h2 h3
  change _ + Module.finrank Bool C.codeX = n at h2
  omega

/-- The `Z`-stabilizer dimension is at most `mZ`. -/
theorem finrank_stabZ_le_mZ (C : CSSCode n mX mZ) : Module.finrank Bool C.stabZ ≤ mZ :=
  C.dual.finrank_stabX_le_mX

/-- Singleton-style lower bound on logical qubits: `n - mX - mZ ≤ logicalDim`. -/
theorem n_sub_mX_sub_mZ_le_logicalDim (C : CSSCode n mX mZ) :
    n - mX - mZ ≤ C.logicalDim := by
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ :=
    ⟨C.finrank_stabZ_add_codeZ, C.finrank_stabX_le_mX, C.finrank_stabZ_le_mZ⟩
  rw [logicalDim]
  omega

/-- Cardinality of `stabX` is `2 ^ dim stabX`. -/
theorem card_stabX_eq (C : CSSCode n mX mZ) :
    Nat.card C.stabX = 2 ^ Module.finrank Bool C.stabX :=
  Cslib.BitString.natCard_submodule_bool C.stabX

/-- Cardinality of `stabZ` is `2 ^ dim stabZ`. -/
theorem card_stabZ_eq (C : CSSCode n mX mZ) :
    Nat.card C.stabZ = 2 ^ Module.finrank Bool C.stabZ :=
  Cslib.BitString.natCard_submodule_bool C.stabZ

/-- Exact CSS cardinality identity: `|stabX| · |stabZ| · 2^k = 2^n`. -/
theorem card_stabX_mul_card_stabZ (C : CSSCode n mX mZ) :
    Nat.card C.stabX * Nat.card C.stabZ * 2 ^ C.logicalDim = 2 ^ n := by
  rw [C.card_stabX_eq, C.card_stabZ_eq, ← pow_add, ← pow_add]
  congr 1
  have ⟨_, _⟩ : _ ∧ _ := ⟨C.finrank_stabZ_add_codeZ, C.finrank_stabX_le_codeZ⟩
  rw [logicalDim]
  omega

/-- `C` has `Z`-basis coset separation (quantum `X`-operator distance) at least `dZ` if every
nontrivial `Z`-basis coset difference `z ∈ codeZ \ stabX` (corresponding to a nontrivial logical
`X`-operator `X^z`) has Hamming weight at least `dZ`. -/
@[expose] def HasDistanceZ (C : CSSCode n mX mZ) (dZ : ℕ) : Prop :=
  ∀ z ∈ C.codeZ, z ∉ C.stabX → dZ ≤ hammingNorm z

/-- `C` has `X`-basis coset separation (quantum `Z`-operator distance) at least `dX` if every
nontrivial `X`-basis coset difference `x ∈ codeX \ stabZ` (corresponding to a nontrivial logical
`Z`-operator `Z^x`) has Hamming weight at least `dX`. -/
@[expose] def HasDistanceX (C : CSSCode n mX mZ) (dX : ℕ) : Prop :=
  ∀ x ∈ C.codeX, x ∉ C.stabZ → dX ≤ hammingNorm x

/-- `C` is `w`-local if every `X`-check and every `Z`-check acts on at most `w` qubits. -/
@[expose] def IsLocal (C : CSSCode n mX mZ) (w : ℕ) : Prop :=
  (∀ i, hammingNorm (C.hx i) ≤ w) ∧ (∀ j, hammingNorm (C.hz j) ≤ w)

end CSSCode

/-! ### Hamming distance to a binary subspace -/

/-- The minimum Hamming distance from `x : Fin n → Bool` to a binary linear subspace `S`. -/
@[expose] noncomputable def codeDist {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    (x : Fin n → Bool) : ℕ :=
  letI := Classical.decPred (· ∈ S)
  ((Finset.univ.filter (· ∈ S)).image (hammingDist x)).min'
    ⟨hammingDist x 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.zero_mem⟩, rfl⟩⟩

/-- `codeDist S x` is at most the Hamming distance to any codeword `c ∈ S`. -/
theorem codeDist_le {n : ℕ} (S : Submodule Bool (Fin n → Bool)) {x c : Fin n → Bool}
    (hc : c ∈ S) : codeDist S x ≤ hammingDist x c := by
  let _ := Classical.decPred (· ∈ S)
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

/-- Every word `x` has a closest codeword `c ∈ S` achieving `codeDist S x`. -/
theorem exists_mem_hammingDist_eq_codeDist {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    (x : Fin n → Bool) : ∃ c ∈ S, hammingDist x c = codeDist S x := by
  let _ := Classical.decPred (· ∈ S)
  obtain ⟨c, hc, hdist⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨hammingDist x 0,
    Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.zero_mem⟩, rfl⟩⟩)
  exact ⟨c, (Finset.mem_filter.mp hc).2, hdist⟩

/-- `codeDist S x ≤ n`. -/
theorem codeDist_le_n {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) :
    codeDist S x ≤ n :=
  ((codeDist_le S S.zero_mem).trans_eq (hammingDist_zero_right x)).trans
    (Cslib.BitString.weight_eq_hammingNorm x ▸ Cslib.BitString.weight_le_length x)

/-- `codeDist S x = 0` iff `x ∈ S`. -/
theorem codeDist_eq_zero_iff {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) :
    codeDist S x = 0 ↔ x ∈ S := by
  refine ⟨fun h0 => ?_, fun hx =>
    Nat.eq_zero_of_le_zero ((codeDist_le S hx).trans_eq (hammingDist_self x))⟩
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_codeDist S x
  exact hammingDist_eq_zero.mp (hdist.trans h0) ▸ hc

/-- `codeDist S x ≤ r` iff some codeword `c ∈ S` lies within Hamming distance `r` of `x`. -/
theorem codeDist_le_iff {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) (r : ℕ) :
    codeDist S x ≤ r ↔ ∃ c ∈ S, hammingDist x c ≤ r := by
  refine ⟨fun hle => ?_, fun ⟨c, hc, hle⟩ => (codeDist_le S hc).trans hle⟩
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_codeDist S x
  exact ⟨c, hc, hdist.le.trans hle⟩

namespace CSSCode

variable {n mX mZ : ℕ}

/-- `Z`-sector local-testability soundness with parameter `sZ`:
`sZ · d(z, codeZ) / n ≤ |hz *ᵥ z| / mZ`, written in denominator-free form. -/
@[expose] def HasSoundnessZ (C : CSSCode n mX mZ) (sZ : ℝ) : Prop :=
  ∀ z : Fin n → Bool,
    sZ * (codeDist C.codeZ z : ℝ) * (mZ : ℝ) ≤ (hammingNorm (C.hz *ᵥ z) : ℝ) * (n : ℝ)

/-- `X`-sector local-testability soundness with parameter `sX`:
`sX · d(x, codeX) / n ≤ |hx *ᵥ x| / mX`, written in denominator-free form. -/
@[expose] def HasSoundnessX (C : CSSCode n mX mZ) (sX : ℝ) : Prop :=
  ∀ x : Fin n → Bool,
    sX * (codeDist C.codeX x : ℝ) * (mX : ℝ) ≤ (hammingNorm (C.hx *ᵥ x) : ℝ) * (n : ℝ)

/-! ### 2. Coset clusters (`r`-fattened stabilizer cosets) -/

/-- The `r`-fattened `X`-stabilizer coset around `c`: strings within Hamming distance `r` of
`c + stabX`. -/
@[expose] noncomputable def clusterZ (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r
  Finset.univ.filter fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r

/-- The `r`-fattened `Z`-stabilizer coset around `c`: strings within Hamming distance `r` of
`c + stabZ`. -/
@[expose] noncomputable def clusterX (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun x => ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r
  Finset.univ.filter fun x => ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r

/-- Membership characterization for `clusterZ`. -/
theorem mem_clusterZ (C : CSSCode n mX mZ) (r : ℕ) (c z : Fin n → Bool) :
    z ∈ C.clusterZ r c ↔ ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r := by
  let _ := Classical.decPred fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r
  simp only [clusterZ, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `clusterX`. -/
theorem mem_clusterX (C : CSSCode n mX mZ) (r : ℕ) (c x : Fin n → Bool) :
    x ∈ C.clusterX r c ↔ ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r :=
  C.dual.mem_clusterZ r c x

/-- Every `r`-fattened `Z`-cluster has cardinality at most `|stabX| · |B_H(n, r)|`. -/
theorem card_clusterZ_le (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    #(C.clusterZ r c) ≤ Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r} := by
  classical
  let S := Finset.univ.filter (· ∈ C.stabX)
  let B := Finset.univ.filter fun e : Fin n → Bool => hammingNorm e ≤ r
  have hsub : C.clusterZ r c ⊆ (S ×ˢ B).image fun p => c + p.1 + p.2 := fun z hz => by
    obtain ⟨u, hu, hdist⟩ := (C.mem_clusterZ r c z).mp hz
    refine Finset.mem_image.mpr ⟨(u, z + (c + u)), ?_,
      by rw [add_comm z, BitString.add_cancel_left]⟩
    simp [S, B, hu, ← hammingDist_eq_hammingNorm_add, hdist]
  calc #(C.clusterZ r c) ≤ #((S ×ˢ B).image _) := Finset.card_le_card hsub
    _ ≤ #S * #B := Finset.card_image_le.trans_eq (Finset.card_product S B)
    _ = Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every `r`-fattened `X`-cluster has cardinality at most `|stabZ| · |B_H(n, r)|`. -/
theorem card_clusterX_le (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    #(C.clusterX r c) ≤ Nat.card C.stabZ * #{e : Fin n → Bool | hammingNorm e ≤ r} :=
  C.dual.card_clusterZ_le r c

/-- Distinct `Z`-basis cosets remain separated by at least `dZ - 2r` after `r`-fattening. -/
theorem clusterZ_separated (C : CSSCode n mX mZ) {dZ r : ℕ}
    (hD : C.HasDistanceZ dZ)
    {c₁ c₂ z₁ z₂ : Fin n → Bool}
    (hc₁ : c₁ ∈ C.codeZ) (hc₂ : c₂ ∈ C.codeZ) (hne : c₁ + c₂ ∉ C.stabX)
    (hz₁ : z₁ ∈ C.clusterZ r c₁) (hz₂ : z₂ ∈ C.clusterZ r c₂) :
    dZ - 2 * r ≤ hammingDist z₁ z₂ := by
  obtain ⟨u₁, hu₁, hd₁⟩ := (C.mem_clusterZ r c₁ z₁).mp hz₁
  obtain ⟨u₂, hu₂, hd₂⟩ := (C.mem_clusterZ r c₂ z₂).mp hz₂
  have hw_code : (c₁ + u₁) + (c₂ + u₂) ∈ C.codeZ :=
    C.codeZ.add_mem (C.codeZ.add_mem hc₁ (C.stabX_le_codeZ hu₁))
      (C.codeZ.add_mem hc₂ (C.stabX_le_codeZ hu₂))
  have hw_notStab : (c₁ + u₁) + (c₂ + u₂) ∉ C.stabX := fun hmem => by
    have hsum : c₁ + c₂ = (c₁ + u₁) + (c₂ + u₂) + (u₁ + u₂) := by
      rw [show (c₁ + u₁) + (c₂ + u₂) + (u₁ + u₂) = (c₁ + c₂) + ((u₁ + u₂) + (u₁ + u₂)) by abel,
        BitString.add_self, add_zero]
    exact hne (hsum ▸ C.stabX.add_mem hmem (C.stabX.add_mem hu₁ hu₂))
  have hnorm := hammingDist_eq_hammingNorm_add (c₁ + u₁) (c₂ + u₂) ▸ hD _ hw_code hw_notStab
  have h1 := hammingDist_comm (c₁ + u₁) z₁ ▸ hammingDist_triangle (c₁ + u₁) z₁ (c₂ + u₂)
  have h2 := hammingDist_triangle z₁ z₂ (c₂ + u₂)
  omega

/-- Distinct `X`-basis cosets remain separated by at least `dX - 2r` after `r`-fattening. -/
theorem clusterX_separated (C : CSSCode n mX mZ) {dX r : ℕ}
    (hD : C.HasDistanceX dX)
    {c₁ c₂ x₁ x₂ : Fin n → Bool}
    (hc₁ : c₁ ∈ C.codeX) (hc₂ : c₂ ∈ C.codeX) (hne : c₁ + c₂ ∉ C.stabZ)
    (hx₁ : x₁ ∈ C.clusterX r c₁) (hx₂ : x₂ ∈ C.clusterX r c₂) :
    dX - 2 * r ≤ hammingDist x₁ x₂ :=
  C.dual.clusterZ_separated hD hc₁ hc₂ hne hx₁ hx₂

/-- When `2r < dZ`, `r`-fattened clusters of distinct `Z`-basis cosets are disjoint. -/
theorem clusterZ_disjoint (C : CSSCode n mX mZ) {dZ r : ℕ}
    (hD : C.HasDistanceZ dZ) (hr : 2 * r < dZ)
    {c₁ c₂ : Fin n → Bool} (hc₁ : c₁ ∈ C.codeZ) (hc₂ : c₂ ∈ C.codeZ)
    (hne : c₁ + c₂ ∉ C.stabX) :
    Disjoint (C.clusterZ r c₁) (C.clusterZ r c₂) :=
  Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
    have hsep := C.clusterZ_separated hD hc₁ hc₂ hne hz₁ hz₂
    rw [hammingDist_self] at hsep
    omega

/-- When `2r < dX`, `r`-fattened clusters of distinct logical `X`-cosets are disjoint. -/
theorem clusterX_disjoint (C : CSSCode n mX mZ) {dX r : ℕ}
    (hD : C.HasDistanceX dX) (hr : 2 * r < dX)
    {c₁ c₂ : Fin n → Bool} (hc₁ : c₁ ∈ C.codeX) (hc₂ : c₂ ∈ C.codeX)
    (hne : c₁ + c₂ ∉ C.stabZ) :
    Disjoint (C.clusterX r c₁) (C.clusterX r c₂) :=
  C.dual.clusterZ_disjoint hD hr hc₁ hc₂ hne

private theorem exists_cosetReps_of_le {S T : Submodule Bool (Fin n → Bool)} (hST : S ≤ T) :
    ∃ reps : Fin (2 ^ (Module.finrank Bool T - Module.finrank Bool S)) → Fin n → Bool,
      (∀ i, reps i ∈ T) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ S) ∧
      (∀ c ∈ T, ∃ i, c + reps i ∈ S) := by
  classical
  obtain ⟨U, hU_le, hU_inf, hU_sup⟩ := Cslib.BitString.exists_isCompl_submodule_bool hST
  have hmod := Cslib.BitString.finrank_sup_add_finrank_inf_bool U S
  have hbot : Module.finrank Bool (⊥ : Submodule Bool (Fin n → Bool)) = 0 := by
    rw [← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) ⊥, map_bot, finrank_bot]
  have hcardU : Fintype.card U = 2 ^ (Module.finrank Bool T - Module.finrank Bool S) := by
    rw [← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool]
    congr 1
    rw [hU_sup, hU_inf, hbot, add_zero] at hmod
    omega
  let e := (Fintype.equivFinOfCardEq hcardU).symm
  refine ⟨fun i => (e i).val, fun i => hU_le (e i).property, fun i j hij hmem => ?_, fun c hc => ?_⟩
  · have hinf : (e i).val + (e j).val = 0 := (Submodule.mem_bot Bool).mp <|
      hU_inf ▸ (⟨U.add_mem (e i).property (e j).property, hmem⟩ : _ ∈ U ⊓ S)
    exact hij (e.injective (Subtype.ext (by
      simpa only [BitString.add_cancel_right, zero_add] using congrArg (· + (e j).val) hinf)))
  · obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.mp (hU_sup.symm ▸ hc)
    refine ⟨e.symm ⟨u, hu⟩, ?_⟩
    simpa [add_comm u s, BitString.add_cancel_right] using hs

/-- There exist `2^k` logical `Z`-coset representatives in `codeZ` covering all cosets of
`stabX`. -/
theorem exists_cosetRepsZ (C : CSSCode n mX mZ) :
    ∃ reps : Fin (2 ^ C.logicalDim) → Fin n → Bool,
      (∀ i, reps i ∈ C.codeZ) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ C.stabX) ∧
      (∀ c ∈ C.codeZ, ∃ i, c + reps i ∈ C.stabX) :=
  exists_cosetReps_of_le C.stabX_le_codeZ

/-- There exist `2^k` logical `X`-coset representatives in `codeX` covering all cosets of
`stabZ`. -/
theorem exists_cosetRepsX (C : CSSCode n mX mZ) :
    ∃ reps : Fin (2 ^ C.logicalDim) → Fin n → Bool,
      (∀ i, reps i ∈ C.codeX) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ C.stabZ) ∧
      (∀ c ∈ C.codeX, ∃ i, c + reps i ∈ C.stabZ) := by
  rw [← C.logicalDim_dual]
  exact C.dual.exists_cosetRepsZ

/-- The union of `r`-fattened clusters over any complete family of logical `Z`-coset
representatives is precisely the `r`-neighborhood `{z | codeDist codeZ z ≤ r}`. -/
theorem biUnion_clusterZ_eq (C : CSSCode n mX mZ) (r : ℕ)
    (reps : Fin (2 ^ C.logicalDim) → Fin n → Bool)
    (hmem : ∀ i, reps i ∈ C.codeZ)
    (hcov : ∀ c ∈ C.codeZ, ∃ i, c + reps i ∈ C.stabX) :
    (Finset.univ.biUnion fun i => C.clusterZ r (reps i)) =
      Finset.univ.filter fun z => codeDist C.codeZ z ≤ r := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_clusterZ, Finset.mem_filter,
    codeDist_le_iff]
  refine ⟨fun ⟨i, u, hu, hd⟩ => ⟨reps i + u, C.codeZ.add_mem (hmem i) (C.stabX_le_codeZ hu), hd⟩,
    fun ⟨c, hc, hd⟩ => ?_⟩
  obtain ⟨i, hi⟩ := hcov c hc
  exact ⟨i, c + reps i, hi, by rwa [add_comm c, BitString.add_cancel_left]⟩

/-- The union of `r`-fattened clusters over any complete family of logical `X`-coset
representatives is precisely the `r`-neighborhood `{x | codeDist codeX x ≤ r}`. -/
theorem biUnion_clusterX_eq (C : CSSCode n mX mZ) (r : ℕ)
    (reps : Fin (2 ^ C.logicalDim) → Fin n → Bool)
    (hmem : ∀ i, reps i ∈ C.codeX)
    (hcov : ∀ c ∈ C.codeX, ∃ i, c + reps i ∈ C.stabZ) :
    (Finset.univ.biUnion fun i => C.clusterX r (reps i)) =
      Finset.univ.filter fun x => codeDist C.codeX x ≤ r := by
  revert reps hmem hcov
  rw [← C.logicalDim_dual]
  exact C.dual.biUnion_clusterZ_eq r

end CSSCode

/-! ### 3. `Z`/`X` diagonal distributions -/

/-- Computational (`Z`-basis) diagonal measurement probability `p_Z(z) = Re(ρ_{z,z})`. -/
@[expose] noncomputable def diagProbZ {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (z : Fin n → Bool) : ℝ :=
  (ρ z z).re

/-- Hadamard (`X`-basis) diagonal measurement probability `p_X(x) = Re((H^{⊗n} ρ H^{⊗n})_{x,x})`.
-/
@[expose] noncomputable def diagProbX {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Bool) : ℝ :=
  ((hadamardN n * ρ * hadamardN n) x x).re

/-- The Hadamard-rotated state `H^{⊗n} ρ H^{⊗n}` of a density matrix is a density matrix. -/
theorem isDensityMatrix_hadamardN_conj {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (hadamardN n * ρ * hadamardN n) := by
  have h := hρ.conj_unitary (hadamardN_mem_unitaryGroup n)
  rwa [(hadamardN_isHermitian n).eq] at h

/-- Computational-basis probabilities of a density matrix are nonnegative. -/
theorem diagProbZ_nonneg {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (z : Fin n → Bool) : 0 ≤ diagProbZ ρ z :=
  (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1

/-- Computational-basis probabilities of a density matrix sum to `1`. -/
theorem sum_diagProbZ_eq_one {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ z : Fin n → Bool, diagProbZ ρ z = 1 := by
  rw [show (∑ z, diagProbZ ρ z) = ρ.trace.re from (Complex.re_sum _ _).symm,
    hρ.trace_eq_one, Complex.one_re]

/-- Hadamard-basis probabilities of a density matrix are nonnegative. -/
theorem diagProbX_nonneg {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (x : Fin n → Bool) : 0 ≤ diagProbX ρ x :=
  diagProbZ_nonneg (isDensityMatrix_hadamardN_conj hρ) x

/-- Hadamard-basis probabilities of a density matrix sum to `1`. -/
theorem sum_diagProbX_eq_one {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ x : Fin n → Bool, diagProbX ρ x = 1 :=
  sum_diagProbZ_eq_one (isDensityMatrix_hadamardN_conj hρ)

/-! ### 4. CSS check Hamiltonian, energy-syndrome identity, and Markov clustering -/

/-- The check defect of a `Z`-type Pauli string `Z^b` on a density matrix `ρ` equals the expected
parity violation `∑ z, p_Z(z) · (b · z)`. -/
theorem checkDefect_pauliZPow {n : ℕ} (b : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    checkDefect (pauliZPow b) ρ =
      ∑ z : Fin n → Bool, diagProbZ ρ z * ((b ⬝ᵥ z).toNat : ℝ) := by
  rw [checkDefect_eq hρ]
  have htr : (pauliZPow b * ρ).trace.re = ∑ z, signVal (b ⬝ᵥ z) * diagProbZ ρ z := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_eq_single z (fun _ _ h => by simp [pauliZPow_apply, Ne.symm h]) (by simp)]
    simp [pauliZPow_apply, diagProbZ]
  rw [htr, ← sum_diagProbZ_eq_one hρ, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases b ⬝ᵥ z <;> simp [signVal_false, signVal_true]

/-- Conjugating an `X`-type Pauli string `pauliXPow a` by the `n`-qubit Hadamard transform
yields the `Z`-type Pauli string `pauliZPow a`. -/
theorem hadamardN_conj_pauliXPow {n : ℕ} (a : Fin n → Bool) :
    hadamardN n * pauliXPow a * hadamardN n = pauliZPow a := by
  have hcomm : pauliXPow a * hadamardN n = hadamardN n * pauliZPow a := by
    ext x y
    rw [Matrix.mul_apply,
      Finset.sum_eq_single (x + a) (fun _ _ h => by simp [pauliXPow_apply, h]) (by simp),
      Matrix.mul_apply,
      Finset.sum_eq_single y (fun _ _ h => by simp [pauliZPow_apply, h]) (by simp)]
    simp only [pauliXPow_apply, pauliZPow_apply, ↓reduceIte, one_mul, hadamardN_apply,
      add_dotProduct, Bool.add_eq_xor, signVal_xor, Complex.ofReal_mul]
    ring
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hadamardN_mul_self, Matrix.one_mul]

/-- The check defect of an `X`-type Pauli string `X^a` on a density matrix `ρ` equals the expected
parity violation in the Hadamard basis `∑ x, p_X(x) · (a · x)`. -/
theorem checkDefect_pauliXPow {n : ℕ} (a : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    checkDefect (pauliXPow a) ρ =
      ∑ x : Fin n → Bool, diagProbX ρ x * ((a ⬝ᵥ x).toNat : ℝ) := by
  have htr : (pauliXPow a * ρ).trace = (pauliZPow a * (hadamardN n * ρ * hadamardN n)).trace := by
    rw [← hadamardN_conj_pauliXPow, Matrix.mul_assoc (hadamardN n * pauliXPow a),
      ← Matrix.mul_assoc (hadamardN n) (hadamardN n * ρ),
      ← Matrix.mul_assoc (hadamardN n) (hadamardN n) ρ, hadamardN_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hadamardN_mul_self,
      Matrix.one_mul]
  rw [checkDefect_eq hρ, htr, ← checkDefect_eq (isDensityMatrix_hadamardN_conj hρ),
    checkDefect_pauliZPow a (isDensityMatrix_hadamardN_conj hρ)]
  rfl

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The CSS stabilizer check Hamiltonian on `n` qubits with `mX + mZ` checks: first the `mX`
`X`-checks `pauliXPow (C.hx i)`, followed by the `mZ` `Z`-checks `pauliZPow (C.hz j)`. -/
@[expose] noncomputable def toCheckHamiltonian (C : CSSCode n mX mZ) :
    CheckHamiltonian n (mX + mZ) where
  checks j :=
    if h : j.val < mX then
      pauliXPow (C.hx ⟨j.val, h⟩)
    else
      pauliZPow (C.hz ⟨j.val - mX, by have := j.isLt; omega⟩)
  isHermitian j := by
    split_ifs
    · exact pauliXPow_isHermitian _
    · exact pauliZPow_isHermitian _
  sq_eq_one j := by
    split_ifs
    · exact pauliXPow_mul_self _
    · exact pauliZPow_mul_self _

/-- Evaluation of `toCheckHamiltonian` on an `X`-check index `Fin.castAdd mZ i`. -/
theorem toCheckHamiltonian_checks_X (C : CSSCode n mX mZ) (i : Fin mX) :
    C.toCheckHamiltonian.checks (Fin.castAdd mZ i) = pauliXPow (C.hx i) := by
  simp [toCheckHamiltonian, i.isLt]

/-- Evaluation of `toCheckHamiltonian` on a `Z`-check index `Fin.natAdd mX j`. -/
theorem toCheckHamiltonian_checks_Z (C : CSSCode n mX mZ) (j : Fin mZ) :
    C.toCheckHamiltonian.checks (Fin.natAdd mX j) = pauliZPow (C.hz j) := by
  simp only [toCheckHamiltonian, Fin.val_natAdd, show ¬ mX + j.val < mX by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left, Fin.eta]

/-- All checks of a CSS check Hamiltonian pairwise commute. -/
theorem toCheckHamiltonian_commuting (C : CSSCode n mX mZ) :
    C.toCheckHamiltonian.IsCommuting := by
  intro a b
  have hXZ (i : Fin mX) (j : Fin mZ) :
      pauliZPow (C.hz j) * pauliXPow (C.hx i) = pauliXPow (C.hx i) * pauliZPow (C.hz j) := by
    simp [pauliZPow_mul_pauliXPow, C.orth i j, signVal_false]
  dsimp only [toCheckHamiltonian]
  split_ifs
  · exact pauliXPow_comm _ _
  · exact (hXZ _ _).symm
  · exact hXZ _ _
  · rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Every CSS check Hamiltonian is frustration-free, witnessed by the normalized uniform
superposition over `stabX`. -/
theorem toCheckHamiltonian_frustrationFree (C : CSSCode n mX mZ) :
    C.toCheckHamiltonian.IsFrustrationFree := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ C.stabX)
  let φ : Qubits n := ∑ u ∈ S, ket u
  have hφ_ne : φ ≠ 0 := fun h0 => by
    have h1 : (1 : ℝ) ≤ (φ.ofLp 0).re := by
      simp only [φ, WithLp.ofLp_sum, Finset.sum_apply, Complex.re_sum]
      simpa [ket_apply] using Finset.single_le_sum
        (f := fun u : Fin n → Bool => ((ket u).ofLp 0).re)
        (fun u _ => by rw [ket_apply]; split_ifs <;> norm_num)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.stabX.zero_mem⟩)
    linarith [show (φ.ofLp 0).re = 0 by simp [h0]]
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  have hX_fix (i : Fin mX) : pauliXPow (C.hx i) *ᵥ φ.ofLp = φ.ofLp := by
    simp only [φ, WithLp.ofLp_sum, Matrix.mulVec_sum, pauliXPow_mulVec_ket]
    refine Finset.sum_equiv (Equiv.addRight (C.hx i)) (fun u => ?_) fun _ _ => rfl
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
    exact ⟨fun hu => C.stabX.add_mem hu (C.hx_row_mem_stabX i), fun hu => by
      simpa [BitString.add_cancel_right] using C.stabX.add_mem hu (C.hx_row_mem_stabX i)⟩
  have hZ_fix (j : Fin mZ) : pauliZPow (C.hz j) *ᵥ φ.ofLp = φ.ofLp := by
    simp only [φ, WithLp.ofLp_sum, Matrix.mulVec_sum, pauliZPow_mulVec_ket]
    exact Finset.sum_congr rfl fun u hu => by
      simp [Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp
        (C.stabX_le_codeZ (Finset.mem_filter.mp hu).2) j, Bool.zero_eq_false, signVal_false]
  refine ⟨((‖φ‖⁻¹ : ℝ) : ℂ) • φ, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne'], fun k => ?_⟩
  dsimp only [toCheckHamiltonian]
  split_ifs <;> simp [Matrix.mulVec_smul, hX_fix, hZ_fix]

private lemma sum_dotProduct_toNat_eq_hammingNorm {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (v : Fin n → Bool) :
    (∑ i : Fin m, ((H i ⬝ᵥ v).toNat : ℝ)) = (hammingNorm (H *ᵥ v) : ℝ) := by
  simp [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat, Matrix.mulVec]

private theorem sum_expected_parity_eq_expected_hammingNorm {m : ℕ}
    (H : Matrix (Fin m) (Fin n) Bool) (p : (Fin n → Bool) → ℝ) :
    (∑ i : Fin m, ∑ x : Fin n → Bool, p x * ((H i ⬝ᵥ x).toNat : ℝ)) =
      ∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ) := by
  sum_ring [← sum_dotProduct_toNat_eq_hammingNorm]

/-- **Exact CSS energy-syndrome identity**: the unnormalized energy `(mX + mZ) · Tr(H ρ)` of any
density matrix `ρ` equals the sum of the expected `X`-syndrome weight in the Hadamard basis and
the expected `Z`-syndrome weight in the computational basis. -/
theorem energy_eq_expected_syndrome (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ =
      (∑ x : Fin n → Bool, diagProbX ρ x * (hammingNorm (C.hx *ᵥ x) : ℝ)) +
      (∑ z : Fin n → Bool, diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ)) := by
  rcases eq_or_ne (mX + mZ) 0 with hm | hm
  · rcases Nat.add_eq_zero_iff.mp hm with ⟨rfl, rfl⟩
    simp [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
  · rw [CheckHamiltonian.energy_eq_avg_checkDefect, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm),
      Fin.sum_univ_add]
    simp_rw [C.toCheckHamiltonian_checks_X, C.toCheckHamiltonian_checks_Z,
      checkDefect_pauliXPow _ hρ, checkDefect_pauliZPow _ hρ]
    rw [sum_expected_parity_eq_expected_hammingNorm, sum_expected_parity_eq_expected_hammingNorm]

/-- Passing to the dual CSS code and rotating the state by `H^{⊗n}` preserves the check
Hamiltonian energy. -/
theorem energy_dual_hadamardN_conj (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    C.dual.toCheckHamiltonian.energy (hadamardN n * ρ * hadamardN n) =
      C.toCheckHamiltonian.energy ρ := by
  rcases eq_or_ne (mX + mZ) 0 with hm | hm
  · rcases Nat.add_eq_zero_iff.mp hm with ⟨rfl, rfl⟩
    simp [CheckHamiltonian.energy, CheckHamiltonian.operator]
  · have hXconj : diagProbX (hadamardN n * ρ * hadamardN n) = diagProbZ ρ := by
      ext z
      have hH : hadamardN n * (hadamardN n * ρ * hadamardN n) * hadamardN n = ρ := by
        rw [Matrix.mul_assoc (hadamardN n), Matrix.mul_assoc (hadamardN n * ρ), hadamardN_mul_self,
          Matrix.mul_one, ← Matrix.mul_assoc, hadamardN_mul_self, Matrix.one_mul]
      simp only [diagProbX, diagProbZ, hH]
    refine mul_left_cancel₀ (a := ((mZ + mX : ℕ) : ℝ)) (Nat.cast_ne_zero.mpr (by omega)) ?_
    rw [C.dual.energy_eq_expected_syndrome (isDensityMatrix_hadamardN_conj hρ),
      Nat.add_comm mZ mX, C.energy_eq_expected_syndrome hρ, hXconj, add_comm]
    rfl

private theorem markov_codeDist_gt_le_aux {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) {s : ℝ} {r : ℕ}
    (hS : ∀ x, s * (codeDist (Cslib.Code.parityCheckCode H) x : ℝ) * (m : ℝ) ≤
      (hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ))
    (hs : 0 < s) (hr : 0 < r) (hm : 0 < m) :
    ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x), p x ≤
      (n : ℝ) * (∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ)) /
        (s * (r : ℝ) * (m : ℝ)) := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x),
          p x * (s * (r : ℝ) * (m : ℝ))
      ≤ ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x),
          p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_filter.mp hx).2.le) hs.le)
          (Nat.cast_nonneg m)).trans (hS x)) (hp x)
    _ ≤ ∑ x, p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => by have := hp x; positivity
    _ = (n : ℝ) * ∑ x, p x * (hammingNorm (H *ᵥ x) : ℝ) := by sum_ring

private theorem markov_notMem_code_le_aux {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ Cslib.Code.parityCheckCode H), p x ≤
      ∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ) := by
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hp x) (Nat.cast_nonneg _))
  have h1 : (1 : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ) := by
    exact_mod_cast hammingNorm_pos_iff.mpr fun h0 =>
      (Finset.mem_filter.mp hx).2 (Cslib.Code.mem_parityCheckCode.mpr h0)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (hp x)

/-- **Markov clustering bound (`Z`-basis)**: under `Z`-soundness `sZ > 0`, the computational-basis
weight outside the `r`-neighborhood of `codeZ` is bounded by
`n · (mX + mZ) · Tr(H ρ) / (sZ · r · mZ)`. -/
theorem markov_codeDistZ_gt_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sZ : ℝ} {r : ℕ} (hS : C.HasSoundnessZ sZ) (hsZ : 0 < sZ) (hr : 0 < r) (hmZ : 0 < mZ) :
    ∑ z ∈ Finset.univ.filter (fun z => r < codeDist C.codeZ z), diagProbZ ρ z ≤
      (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sZ * (r : ℝ) * (mZ : ℝ)) := by
  refine (markov_codeDist_gt_le_aux C.hz (diagProbZ ρ) (diagProbZ_nonneg hρ) hS hsZ hr hmZ).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc, C.energy_eq_expected_syndrome hρ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left <|
    Finset.sum_nonneg fun x _ => mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _))
    (Nat.cast_nonneg n)

/-- **Markov clustering bound (`X`-basis)**: under `X`-soundness `sX > 0`, the Hadamard-basis
weight outside the `r`-neighborhood of `codeX` is bounded by
`n · (mX + mZ) · Tr(H ρ) / (sX · r · mX)`. -/
theorem markov_codeDistX_gt_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sX : ℝ} {r : ℕ} (hS : C.HasSoundnessX sX) (hsX : 0 < sX) (hr : 0 < r) (hmX : 0 < mX) :
    ∑ x ∈ Finset.univ.filter (fun x => r < codeDist C.codeX x), diagProbX ρ x ≤
      (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sX * (r : ℝ) * (mX : ℝ)) := by
  have h := C.dual.markov_codeDistZ_gt_le (isDensityMatrix_hadamardN_conj hρ) hS hsX hr hmX
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- **Zero-distance Markov bound (`Z`-basis)**: the computational-basis probability outside `codeZ`
is at most the unnormalized energy `(mX + mZ) · Tr(H ρ)`. -/
theorem markov_notMem_codeZ_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ z ∈ Finset.univ.filter (fun z => z ∉ C.codeZ), diagProbZ ρ z ≤
      ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
  rw [C.energy_eq_expected_syndrome hρ]
  exact (markov_notMem_code_le_aux C.hz (diagProbZ ρ) (diagProbZ_nonneg hρ)).trans
    (le_add_of_nonneg_left <|
      Finset.sum_nonneg fun x _ => mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _))

/-- **Zero-distance Markov bound (`X`-basis)**: the Hadamard-basis probability outside `codeX`
is at most the unnormalized energy `(mX + mZ) · Tr(H ρ)`. -/
theorem markov_notMem_codeX_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ C.codeX), diagProbX ρ x ≤
      ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
  have h := C.dual.markov_notMem_codeZ_le (isDensityMatrix_hadamardN_conj hρ)
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- Complementary form of `markov_codeDistZ_gt_le`: lower bound on the computational-basis mass
inside the `r`-neighborhood `{z | codeDist codeZ z ≤ r}`. -/
theorem one_sub_le_sum_diagProbZ_codeDistZ_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sZ : ℝ} {r : ℕ} (hS : C.HasSoundnessZ sZ) (hsZ : 0 < sZ) (hr : 0 < r) (hmZ : 0 < mZ) :
    1 - (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sZ * (r : ℝ) * (mZ : ℝ)) ≤
      ∑ z ∈ Finset.univ.filter (fun z => codeDist C.codeZ z ≤ r), diagProbZ ρ z := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun z => codeDist C.codeZ z ≤ r) (diagProbZ ρ)
  rw [sum_diagProbZ_eq_one hρ, Finset.filter_congr fun _ _ => Nat.not_le] at hsplit
  linarith [C.markov_codeDistZ_gt_le hρ hS hsZ hr hmZ]

/-- Complementary form of `markov_codeDistX_gt_le`: lower bound on the Hadamard-basis mass
inside the `r`-neighborhood `{x | codeDist codeX x ≤ r}`. -/
theorem one_sub_le_sum_diagProbX_codeDistX_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sX : ℝ} {r : ℕ} (hS : C.HasSoundnessX sX) (hsX : 0 < sX) (hr : 0 < r) (hmX : 0 < mX) :
    1 - (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sX * (r : ℝ) * (mX : ℝ)) ≤
      ∑ x ∈ Finset.univ.filter (fun x => codeDist C.codeX x ≤ r), diagProbX ρ x := by
  have h := C.dual.one_sub_le_sum_diagProbZ_codeDistZ_le
    (isDensityMatrix_hadamardN_conj hρ) hS hsX hr hmX
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

end CSSCode

end Cslib.Quantum
