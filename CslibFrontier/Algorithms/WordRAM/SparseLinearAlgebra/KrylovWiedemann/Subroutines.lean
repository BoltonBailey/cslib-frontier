/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Algebra
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Interface

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic

/-!
# Core Word-RAM Memory Predicates and Linear-Algebra Subroutines

Internal building blocks for `Cslib.Algorithms.WordRAM.SparseLinearAlgebra`: memory
representation predicates (`HoldsVec`, `HoldsPoly`, `HoldsSeq`, `HoldsCSR`), frame and
initial-memory decoding lemmas, `ZMod p` arithmetic helpers, and the core Word-RAM subroutines
for modular inversion (`modInvCode`), CSR sparse matrix-vector multiplication (`spmvCode`),
modular dot product (`dotProdCode`), and vector operations (`vecCopyCode`, `vecZeroCode`,
`vecAxpyCode`, `vecScaleCode`, `vecEqCode`, `findNonzeroCode`).

Imported privately by `BerlekampMassey`, `PolyEval`, `ProjectedStep`, and `AdaptiveSolver` so
none of these internal declarations enter `KrylovWiedemann`'s public API.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.HoldsVec`, `HoldsPoly`, `HoldsSeq`,
  `HoldsCSR`: memory representation predicates for vectors, polynomials, scalar sequences, and
  CSR matrices.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.modInvCode`, `spmvCode`, `dotProdCode`,
  `vecCopyCode`, `vecZeroCode`, `vecAxpyCode`, `vecScaleCode`, `vecEqCode`, `findNonzeroCode`:
  verified `Basis.standard` Word-RAM subroutines.

## Implementation notes

* `HoldsCSR` and `HoldsPoly` are `Prop`-valued `structure`s with named fields (`dim`, `offset`,
  `target`, `weight`; `natDegree_le`, `coeff_mem`), avoiding positional projection chains.
* Internal `Code` definitions are marked `@[expose]` so kernel reduction (`decide +kernel`) in
  `ProjectedStep` and `AdaptiveSolver` can verify `¬ReadsWidth` and `IsRandFree`.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## Memory representation predicates and frame lemmas -/

/-- Memory slice `[base, base + n)` stores the canonical `ZMod p` residues of `v : Fin n → ZMod p`.
-/
@[expose]
def HoldsVec (base n p : ℕ) (mem : ℕ → ℕ) (v : Fin n → ZMod p) : Prop :=
  ∀ i : Fin n, mem (base + i.val) = (v i).val

/-- Memory slice `[base, base + d]` stores the canonical `ZMod p` coefficients of a polynomial `f`
of degree at most `d`. -/
structure HoldsPoly (base d p : ℕ) (mem : ℕ → ℕ) (f : Polynomial (ZMod p)) : Prop where
  /-- Degree bound `f.natDegree ≤ d`. -/
  natDegree_le : f.natDegree ≤ d
  /-- Every coefficient `j ≤ d` is stored canonically at `base + j`. -/
  coeff_mem : ∀ j ≤ d, mem (base + j) = (f.coeff j).val

/-- Memory slice `[base, base + len)` stores the first `len` terms of `s : ℕ → ZMod p`. -/
@[expose]
def HoldsSeq (base len p : ℕ) (mem : ℕ → ℕ) (s : ℕ → ZMod p) : Prop :=
  ∀ k < len, mem (base + k) = (s k).val

/-- Memory prefix `[1, CSR.dbase S.dim S.rows)` stores the CSR header, row offsets, column
indices, and reduced entry weights of `S`. -/
structure HoldsCSR (S : SparseModPSystem) (mem : ℕ → ℕ) : Prop where
  /-- Address `1` stores the matrix dimension `S.dim`. -/
  dim : mem 1 = S.dim
  /-- Addresses `3 .. S.dim + 3` store `CSR.offset S.dim S.rows u`. -/
  offset : ∀ u ≤ S.dim, mem (u + 3) = CSR.offset S.dim S.rows u
  /-- Column index word of the `i`-th entry in row `u`. -/
  target : ∀ (u : Fin S.dim) (i : ℕ) (hi : i < (S.rows u).length),
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4) = ((S.rows u)[i].fst : ℕ)
  /-- Reduced weight word of the `i`-th entry in row `u`. -/
  weight : ∀ (u : Fin S.dim) (i : ℕ) (hi : i < (S.rows u).length),
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5) = (S.rows u)[i].snd % S.modulus

/-- Frame lemma preserving `HoldsVec` across disjoint memory writes. -/
theorem holdsVec_frame {base n p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {v : Fin n → ZMod p} (h : HoldsVec base n p m v)
    (hdisj : ∀ a ∈ F, a < base ∨ base + n ≤ a) (hmod : Modifies F m m') :
    HoldsVec base n p m' v := fun i => by
  rw [hmod _ fun hm => by have := hdisj _ hm; omega, h i]

/-- Frame lemma preserving `HoldsPoly` across disjoint memory writes. -/
theorem holdsPoly_frame {base d p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {f : Polynomial (ZMod p)} (h : HoldsPoly base d p m f)
    (hdisj : ∀ a ∈ F, a < base ∨ base + (d + 1) ≤ a) (hmod : Modifies F m m') :
    HoldsPoly base d p m' f :=
  ⟨h.natDegree_le, fun j hj => by
    rw [hmod _ fun hm => by have := hdisj _ hm; omega, h.coeff_mem j hj]⟩

/-- Frame lemma preserving `HoldsSeq` across disjoint memory writes. -/
theorem holdsSeq_frame {base len p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {s : ℕ → ZMod p} (h : HoldsSeq base len p m s)
    (hdisj : ∀ a ∈ F, a < base ∨ base + len ≤ a) (hmod : Modifies F m m') :
    HoldsSeq base len p m' s := fun k hk => by
  rw [hmod _ fun hm => by have := hdisj _ hm; omega, h k hk]

/-- Frame lemma preserving `HoldsCSR` across writes at or above `CSR.dbase S.dim S.rows`. -/
theorem holdsCSR_frame {S : SparseModPSystem} {F : Finset ℕ} {m m' : ℕ → ℕ}
    (h : HoldsCSR S m) (hdisj : ∀ a ∈ F, CSR.dbase S.dim S.rows ≤ a)
    (hmod : Modifies F m m') : HoldsCSR S m' := by
  have hlt : ∀ a < CSR.dbase S.dim S.rows, m' a = m a := fun a ha =>
    hmod a fun hm => by have := hdisj a hm; omega
  have hdb : CSR.dbase S.dim S.rows = 2 * CSR.m S.dim S.rows + S.dim + 4 := by
    unfold CSR.dbase; omega
  refine ⟨(hlt 1 (by omega)).trans h.dim, fun u hu => (hlt _ (by omega)).trans (h.offset u hu),
    fun u i hi => (hlt _ (by have := CSR.offset_add_lt_m S.dim S.rows u hi; omega)).trans
      (h.target u i hi),
    fun u i hi => (hlt _ (by have := CSR.offset_add_lt_m S.dim S.rows u hi; omega)).trans
      (h.weight u i hi)⟩

/-! ## `ZMod p` arithmetic, word-width layout, and initial-memory helpers -/

/-- Every prime `p` satisfies `1 ≤ Nat.log 2 p`. -/
theorem prime_one_le_log2 {p : ℕ} [Fact p.Prime] : 1 ≤ Nat.log 2 p :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using (Fact.out : p.Prime).two_le)

/-- Modular fused multiply-add in `ℕ` equals `(a + b * c).val`. -/
theorem zmod_val_add_mul {p : ℕ} [Fact p.Prime] (a b c : ZMod p) :
    (a.val + b.val * c.val) % p = (a + b * c).val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.val_natCast]; simp

/-- Modular product in `ℕ` equals `(a * b).val`. -/
theorem zmod_val_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (a.val * b.val) % p = (a * b).val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.val_natCast]; simp

/-- Modular fused multiply-add with a reduced `ℕ` weight equals `(a + (b : ZMod p) * c).val`. -/
private theorem zmod_val_add_mod_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) (b : ℕ) (c : ZMod p) :
    (a.val + (b % p) * c.val) % p = (a + (b : ZMod p) * c).val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.val_natCast (n := p) b]
  exact zmod_val_add_mul a (b : ZMod p) c

/-- Basic positivity and word-width fits extracted from `Fits w (p * p + p + 4)`. -/
theorem fits_mod_p_basics {w p : ℕ} [Fact p.Prime] (hmod : Fits w (p * p + p + 4)) :
    0 < p ∧ Fits w p ∧ Fits w 1 :=
  ⟨(Fact.out : p.Prime).pos, hmod.of_le (by omega), hmod.of_le (by omega)⟩

/-- Additive negation of a nonzero `a : ZMod p` has canonical residue `p - a.val`. -/
private theorem zmod_sub_val_eq_neg_val {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    p - a.val = (-a).val := by
  have ha_lt : a.val < p := ZMod.val_lt a
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    rw [Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Negation residue, word-width fit, and nonzeroness for nonzero `a : ZMod p`. -/
theorem zmod_neg_fits {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) :
    p - a.val = (-a).val ∧ Fits w (p - a.val) ∧ -a ≠ 0 :=
  ⟨zmod_sub_val_eq_neg_val ha, hmod.of_le (by omega), neg_ne_zero.mpr ha⟩

/-- Derived scratch-address fits and arithmetic identities for the `dbase + 10 * n + 24` workspace.
-/
theorem layout_fits_10n {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + n) ∧ Fits w (dbase + n + n) ∧ Fits w (dbase + 2 * n + n) ∧
    Fits w (dbase + 3 * n + n) ∧ Fits w (dbase + 4 * n + n) ∧ Fits w (dbase + 4 * n + n + n) ∧
    Fits w (dbase + 6 * n + n) ∧ Fits w (dbase + 6 * n + n + 1) ∧
    Fits w (dbase + 7 * n + 1 + n) ∧ Fits w (dbase + 7 * n + 1 + n + 1) ∧
    Fits w (dbase + 8 * n + 2 + n) ∧ Fits w (dbase + 8 * n + 2 + n + 1) ∧
    dbase + n + n = dbase + 2 * n ∧ dbase + 2 * n + n = dbase + 3 * n ∧
    dbase + 3 * n + n = dbase + 4 * n ∧ dbase + 4 * n + n + n = dbase + 6 * n ∧
    dbase + 6 * n + n + 1 = dbase + 7 * n + 1 ∧
    dbase + 7 * n + 1 + n + 1 = dbase + 8 * n + 2 ∧
    dbase + 8 * n + 2 + n + 1 = dbase + 9 * n + 3 :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Derived CSR header word-width fits and `CSR.dbase` decoding identities. -/
theorem csr_dbase_layout {w : ℕ} (S : SparseModPSystem)
    {mem : ℕ → ℕ} (hcsr : HoldsCSR S mem)
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
    mem 1 = S.dim ∧ mem (S.dim + 3) = CSR.m S.dim S.rows ∧
    CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim + 4 = CSR.dbase S.dim S.rows ∧
    Fits w (S.dim + 3) ∧ Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows) ∧
    Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim) ∧
    Fits w (CSR.dbase S.dim S.rows) :=
  ⟨hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega),
   hspace.of_le (by omega), hcsr.dim, by rw [hcsr.offset S.dim le_rfl, CSR.offset_n],
   by unfold CSR.dbase; omega, hspace.of_le (by unfold CSR.dbase; omega),
   hspace.of_le (by unfold CSR.dbase; omega), hspace.of_le (by unfold CSR.dbase; omega),
   hspace.of_le (by omega)⟩

/-- Stepwise `dbase + 2 * n + n + n + n + n = dbase + 6 * n` address-chain fits. -/
theorem layout_fits_6n_chain {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + 2 * n + n) ∧ Fits w (dbase + 2 * n + n + n) ∧
    Fits w (dbase + 2 * n + n + n + n) ∧ Fits w (dbase + 2 * n + n + n + n + n) ∧
    dbase + 2 * n + n + n + n + n = dbase + 6 * n :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), by omega⟩

/-- Bounds and disjointness for a pair of ping-pong vector buffers `[base, base + n)` and
`[base + n, base + 2 * n)`. -/
theorem pingPong_bounds {w base n r1 r2 bF lF : ℕ}
    (h : (r1 = base ∧ r2 = base + n) ∨ (r1 = base + n ∧ r2 = base))
    (hf2 : Fits w (base + n + n))
    (hF1 : bF ≤ base) (hF2 : base + 2 * n ≤ bF + lF) :
    Fits w (r1 + n) ∧ Fits w (r2 + n) ∧ (r2 + n ≤ r1 ∨ r1 + n ≤ r2) ∧
    base ≤ r2 ∧ (Block.mk r2 n).footprint ⊆ (Block.mk bF lF).footprint ∧
    ((r2 = base ∧ r1 = base + n) ∨ (r2 = base + n ∧ r1 = base)) := by
  have hf1 : Fits w (base + n) := hf2.of_le (Nat.le_add_right _ _)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by assumption, by assumption, by first | exact Or.inr le_rfl | exact Or.inl le_rfl,
      by omega, Block.footprint_subset (by omega) (by omega),
      by first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩⟩

/-- Decoding `decodeVec` from a state satisfying `HoldsVec` recovers `v`. -/
theorem decodeVec_eq_of_holdsVec {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {v : Fin S.dim → ZMod S.modulus}
    (hv : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem v) :
    decodeVec S y = v := by
  ext i
  simp only [decodeVec, hv i, ZMod.natCast_zmod_val]

/-- Decoding `decodePoly` from a state satisfying `HoldsPoly` and `rDeg = f.natDegree` recovers
`f`. -/
theorem decodePoly_eq_of_holdsPoly {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {f : Polynomial (ZMod S.modulus)} (hdeg : y.regs rDeg = f.natDegree)
    (hf : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus y.mem f) :
    decodePoly S y = f := by
  unfold decodePoly
  rw [hdeg]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hf.coeff_mem k hkle, ZMod.natCast_zmod_val, Polynomial.C_mul_X_pow_eq_monomial]

private def csrPrefix (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      (List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd])

private theorem encodeAdaptiveInput_eq_csrPrefix_append (S : SparseModPSystem) :
    encodeAdaptiveInput S = csrPrefix S ++ (List.finRange S.dim).map S.rhs := by
  simp only [encodeAdaptiveInput, csrPrefix, List.cons_append, List.append_assoc]

private theorem length_csrPrefix (S : SparseModPSystem) :
    (csrPrefix S).length = S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  by_cases h : 0 < S.dim
  · have hlen := CSR.encode_length S.dim ⟨0, h⟩ S.rows id
    simpa only [csrPrefix, CSR.encode, id_eq, List.length_cons] using hlen
  · have hdim : S.dim = 0 := by omega
    cases S with
    | mk dim modulus rows rhs =>
      dsimp only at hdim
      subst hdim
      simp [csrPrefix, CSR.m]

private theorem holdsCSR_init_csrPrefix (S : SparseModPSystem) (hcan : S.IsCanonical)
    (tail : List ℕ) :
    HoldsCSR S (Data.init (csrPrefix S ++ tail) : Data 32).mem := by
  have hget : ∀ k < (csrPrefix S).length,
      (Data.init (csrPrefix S ++ tail) : Data 32).mem (k + 1) = (csrPrefix S).getD k 0 :=
    fun k hk => by rw [Data.init_mem_succ, List.getD_append _ _ _ _ hk]
  have hlen := length_csrPrefix S
  have hcsr_get (hpos : 0 < S.dim) {a : ℕ} (ha3 : 3 ≤ a) (hale : a ≤ (csrPrefix S).length) :
      (Data.init (csrPrefix S ++ tail) : Data 32).mem a =
        (Data.init (CSR.encode S.dim ⟨0, hpos⟩ S.rows id) : Data 32).mem a := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
    rw [hget (k + 2) (by omega), Data.init_mem_succ]
    simp only [csrPrefix, CSR.encode, id_eq, List.getD_cons_succ]
  refine ⟨(hget 0 (by omega)).trans rfl, fun u hu => ?_, fun u i hi => ?_, fun u i hi => ?_⟩
  · by_cases h : 0 < S.dim
    · exact (hcsr_get h (by omega) (by omega)).trans
        (CSR.init_offset (r := 32) S.dim ⟨0, h⟩ S.rows id hu)
    · obtain rfl : u = 0 := by omega
      exact (hget 2 (by omega)).trans (by simp [csrPrefix, CSR.offset])
  · have := CSR.offset_add_lt_m S.dim S.rows u hi
    exact (hcsr_get u.pos (by omega) (by omega)).trans
      (CSR.init_target (r := 32) S.dim ⟨0, u.pos⟩ S.rows id u hi)
  · have := CSR.offset_add_lt_m S.dim S.rows u hi
    rw [hcsr_get u.pos (by omega) (by omega),
      Nat.mod_eq_of_lt (hcan.rows_lt u _ (List.getElem_mem hi))]
    exact CSR.init_weight (r := 32) S.dim ⟨0, u.pos⟩ S.rows id u hi

/-- `Data.init (encodeAdaptiveInput S)` satisfies `HoldsCSR S`. -/
theorem holdsCSR_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeAdaptiveInput S) : Data 32).mem := by
  rw [encodeAdaptiveInput_eq_csrPrefix_append]
  exact holdsCSR_init_csrPrefix S hcan _

/-- `Data.init (encodeProjectedKrylovInput S u)` satisfies `HoldsCSR S`. -/
theorem holdsCSR_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem := by
  rw [encodeProjectedKrylovInput, encodeAdaptiveInput_eq_csrPrefix_append, List.append_assoc]
  exact holdsCSR_init_csrPrefix S hcan _

/-- Address `2` of `Data.init (encodeAdaptiveInput S)` stores `S.modulus`. -/
theorem mem_two_init_adaptive (S : SparseModPSystem) :
    (Data.init (encodeAdaptiveInput S) : Data 32).mem 2 = S.modulus := rfl

/-- Address `2` of `Data.init (encodeProjectedKrylovInput S u)` stores `S.modulus`. -/
theorem mem_two_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ) :
    (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem 2 = S.modulus := rfl

/-- `Data.init (encodeAdaptiveInput S)` stores `S.toRhs` starting at `CSR.dbase S.dim S.rows`. -/
theorem holdsVec_rhs_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeAdaptiveInput S) : Data 32).mem S.toRhs := fun i => by
  have haddr : CSR.dbase S.dim S.rows + i.val = (csrPrefix S).length + i.val + 1 := by
    rw [length_csrPrefix]; unfold CSR.dbase; omega
  rw [encodeAdaptiveInput_eq_csrPrefix_append, haddr, Data.init_mem_succ,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp [SparseModPSystem.toRhs, ZMod.val_natCast, Nat.mod_eq_of_lt (hcan.rhs_lt i)]

/-- `Data.init (encodeProjectedKrylovInput S u)` stores `S.toRhs` starting at
`CSR.dbase S.dim S.rows`. -/
theorem holdsVec_rhs_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem S.toRhs := fun i => by
  have haddr : CSR.dbase S.dim S.rows + i.val =
      (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 := by unfold CSR.dbase; omega
  rw [encodeProjectedKrylovInput, haddr, Data.init_mem_succ,
    List.getD_append _ _ _ _ (by rw [encodeAdaptiveInput_length]; omega), ← Data.init_mem_succ,
    ← haddr]
  exact holdsVec_rhs_init_adaptive S hcan i

/-- `Data.init (encodeProjectedKrylovInput S u)` stores the projection vector `u` starting at
`CSR.dbase S.dim S.rows + S.dim`. -/
theorem holdsVec_u_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hu_lt : ∀ i : Fin S.dim, u i < S.modulus) :
    HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus
      (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem
      (fun i => (u i : ZMod S.modulus)) := fun i => by
  have haddr : CSR.dbase S.dim S.rows + S.dim + i.val =
      (encodeAdaptiveInput S).length + i.val + 1 := by
    rw [encodeAdaptiveInput_length]; unfold CSR.dbase; omega
  rw [encodeProjectedKrylovInput, haddr, Data.init_mem_succ,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hu_lt i)]

/-! ## Core Word-RAM Subroutines -/

/-! ### 1. Modular inversion modulo prime `p` via binary exponentiation `a ^ (p - 2) % p` -/

/-- Loop body of binary exponentiation for `modInvCode`. -/
@[expose]
def modInvBody : Code .standard 7 :=
  let rBase : Fin 7 := 0
  let rP : Fin 7 := 1
  let rRes : Fin 7 := 2
  let rExp : Fin 7 := 3
  let rOne : Fin 7 := 4
  let rTmp : Fin 7 := 6
  ram[
    rTmp ← rExp &&& rOne;
    if rTmp = rOne then [ rRes ← rRes * rBase; rRes ← rRes % rP ] else [ rTmp ← #0 ];
    rBase ← rBase * rBase; rBase ← rBase % rP; rExp ← rExp >>> rOne
  ]

/-- Word-RAM subroutine computing `a⁻¹ mod p` via `a ^ (p - 2) % p` in `O(log p)` instructions. -/
@[expose]
def modInvCode : Code .standard 7 :=
  let rP : Fin 7 := 1
  let rRes : Fin 7 := 2
  let rExp : Fin 7 := 3
  let rOne : Fin 7 := 4
  let rZero : Fin 7 := 5
  let rTmp : Fin 7 := 6
  ram[
    rRes ← #1; rOne ← #1; rZero ← #0; rTmp ← #2; rExp ← rP - rTmp;
    while rZero < rExp do [ ⟪modInvBody⟫ ]
  ]

/-- Execution specification for `modInvCode`: computes `a⁻¹.val` in register `2` in at most
`9 * Nat.log 2 p + 16` steps without modifying memory. -/
theorem modInvCode_exec {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) (x : Data 7)
    (ha_reg : x.regs 0 = a.val) (hp_reg : x.regs 1 = p) :
    ∃ y, ExecWithin w modInvCode x y (9 * Nat.log 2 p + 16) ∧
      y.regs 2 = a⁻¹.val ∧ y.regs 1 = p ∧ y.mem = x.mem := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hp_pos, -, -⟩ := fits_mod_p_basics hmod
  have ha_lt : a.val < p := ZMod.val_lt a
  have hinv_pow : a ^ (p - 2) = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  wram_exec * [modInvCode]
  let I (y : Data 7) : Prop :=
    y.regs 0 < p ∧ y.regs 2 < p ∧ y.regs 3 ≤ p ∧
    (y.regs 2 : ZMod p) * (y.regs 0 : ZMod p) ^ (y.regs 3) = a ^ (p - 2) ∧ y.mem = x.mem
  let μ (y : Data 7) : ℕ := if y.regs 3 = 0 then 0 else Nat.log 2 (y.regs 3) + 1
  wram_loop_invariant I measure μ cost 7 [ha_reg, hp_reg]
  · exact ⟨ha_lt, by omega, by omega, by simp⟩
  · rintro v m ⟨hy0, hy2, hy3, hyinv, hym⟩ hc
    have hband : (v 3 &&& 1) = v 3 % 2 := Nat.and_one_is_mod (v 3)
    have hshr : (v 3 >>> 1) = v 3 / 2 := by simp [Nat.shiftRight_eq_div_pow]
    have hdec : (if v 3 / 2 = 0 then 0 else Nat.log 2 (v 3 / 2) + 1) <
        (if v 3 = 0 then 0 else Nat.log 2 (v 3) + 1) := by
      split_ifs <;> try omega
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ v 3 by omega)]
      omega
    wram_exec * [modInvBody] <;>
    · dsimp only [I, μ]
      wram_simp [hym]
      refine ⟨⟨Nat.mod_lt _ hp_pos, by first | exact Nat.mod_lt _ hp_pos | exact hy2, by omega, ?_⟩,
        hshr ▸ hdec⟩
      rw [← hyinv, hshr]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [← sq, ← pow_mul, hband] at *
      first
      | rw [mul_assoc, ← pow_succ', show 2 * (v 3 / 2) + 1 = v 3 by omega]
      | rw [show 2 * (v 3 / 2) = v 3 by omega]
  · rintro v m ⟨-, hy2, -, hyinv, hym⟩ hstop
    have := Nat.log_mono_right (b := 2) (show p - 2 ≤ p by omega)
    refine ⟨by dsimp only [μ]; wram_simp; split_ifs <;> omega, ?_, hym⟩
    rw [show v 3 = 0 by omega, pow_zero, mul_one, hinv_pow] at hyinv
    rw [← hyinv, ZMod.val_natCast, Nat.mod_eq_of_lt hy2]

/-! ### 2. CSR sparse matrix-vector product `out ← A *ᵥ inp` mod `p` -/

/-- Inner edge-accumulation loop body of `spmvCode`. -/
@[expose]
def spmvInnerBody : Code .standard 14 :=
  let rP : Fin 14 := 1
  let rIn : Fin 14 := 2
  let rOne : Fin 14 := 4
  let rEdgeBase : Fin 14 := 5
  let rCur : Fin 14 := 8
  let rAcc : Fin 14 := 10
  let rAddr : Fin 14 := 11
  let rCol : Fin 14 := 12
  let rVal : Fin 14 := 13
  ram[
    rAddr ← rCur + rCur; rAddr ← rAddr + rEdgeBase; rCol ← *rAddr; rAddr ← rAddr + rOne;
    rVal ← *rAddr; rCol ← rIn + rCol; rCol ← *rCol; rVal ← rVal * rCol; rAcc ← rAcc + rVal;
    rAcc ← rAcc % rP; rCur ← rCur + rOne
  ]

/-- Outer per-row loop body of `spmvCode`. -/
@[expose]
def spmvOuterBody : Code .standard 14 :=
  let rOut : Fin 14 := 3
  let rOne : Fin 14 := 4
  let rRow : Fin 14 := 6
  let rOffPtr : Fin 14 := 7
  let rCur : Fin 14 := 8
  let rEnd : Fin 14 := 9
  let rAcc : Fin 14 := 10
  let rAddr : Fin 14 := 11
  ram[
    rOffPtr ← rOffPtr + rOne; rEnd ← *rOffPtr; rAcc ← #0;
    while rCur < rEnd do [ ⟪spmvInnerBody⟫ ];
    rAddr ← rOut + rRow; *rAddr ← rAcc; rRow ← rRow + rOne
  ]

/-- Word-RAM subroutine computing the CSR sparse matrix-vector product `out ← A *ᵥ inp` mod `p`. -/
@[expose]
def spmvCode : Code .standard 14 :=
  let rN : Fin 14 := 0
  let rOne : Fin 14 := 4
  let rEdgeBase : Fin 14 := 5
  let rRow : Fin 14 := 6
  let rOffPtr : Fin 14 := 7
  let rCur : Fin 14 := 8
  let rAddr : Fin 14 := 11
  ram[
    rOne ← #1; rAddr ← #4; rEdgeBase ← rN + rAddr; rRow ← #0; rOffPtr ← #3; rCur ← *rOffPtr;
    while rRow < rN do [ ⟪spmvOuterBody⟫ ]
  ]

private theorem spmvOuterBody_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase row : ℕ} {v : Fin S.dim → ZMod S.modulus} (hrow_lt : row < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdbase : Fits w (CSR.dbase S.dim S.rows))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    {y : Data 14} (h1 : y.regs 1 = S.modulus) (h2 : y.regs 2 = inBase) (h3 : y.regs 3 = outBase)
    (h4 : y.regs 4 = 1) (h5 : y.regs 5 = S.dim + 4) (h6 : y.regs 6 = row) (h7 : y.regs 7 = row + 3)
    (h8 : y.regs 8 = CSR.offset S.dim S.rows row)
    (hycsr : HoldsCSR S y.mem) (hyv : HoldsVec inBase S.dim S.modulus y.mem v) :
    ∃ y', ExecWithin w spmvOuterBody y y' (13 * (S.rows ⟨row, hrow_lt⟩).length + 8) ∧
      y'.regs 6 = row + 1 ∧ y'.regs 7 = row + 4 ∧
      y'.regs 8 = CSR.offset S.dim S.rows (row + 1) ∧
      y'.mem = Function.update y.mem (outBase + row) ((S.toMatrix *ᵥ v) ⟨row, hrow_lt⟩).val := by
  obtain ⟨hp_pos, -, -⟩ := fits_mod_p_basics hmod
  let u : Fin S.dim := ⟨row, hrow_lt⟩
  have hoff_next : y.mem (row + 4) = CSR.offset S.dim S.rows (row + 1) :=
    (show row + 1 + 3 = row + 4 by omega) ▸ hycsr.offset (row + 1) (by omega)
  have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
  have hoff_le_m : CSR.offset S.dim S.rows (row + 1) ≤ CSR.m S.dim S.rows :=
    CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
  unfold CSR.dbase at hdbase
  wram_exec * [spmvOuterBody, hoff_next]
  wram_loop_count (fun cur z => CSR.offset S.dim S.rows row ≤ cur ∧
      z.regs 10 = (((S.rows u).take (cur - CSR.offset S.dim S.rows row)).map
        fun e => (e.snd : ZMod S.modulus) * v e.fst).sum.val ∧ z.mem = y.mem)
    limit (CSR.offset S.dim S.rows (row + 1)) cost 11 [h8]
  · exact ⟨le_rfl, by simp⟩
  · intro cur hcur_lt r m hcur_r ⟨hcur_lo, hz10, hzm⟩
    set k := cur - CSR.offset S.dim S.rows row
    have hk_lt : k < (S.rows u).length := by dsimp only [u]; omega
    have hcur_eq : CSR.offset S.dim S.rows u.val + k = cur := by dsimp only [u]; omega
    have ⟨_, _, _, _⟩ : ((S.rows u)[k].fst : ℕ) < S.dim ∧ r 10 < S.modulus ∧
        (S.rows u)[k].snd % S.modulus < S.modulus ∧ (v (S.rows u)[k].fst).val < S.modulus :=
      ⟨(S.rows u)[k].fst.isLt, hz10 ▸ ZMod.val_lt _, Nat.mod_lt _ hp_pos, ZMod.val_lt _⟩
    wram_exec * [spmvInnerBody, hcur_r, hzm,
      show cur + cur + (S.dim + 4) = 2 * cur + S.dim + 4 by omega,
      hcur_eq ▸ hycsr.target u k hk_lt,
      show 2 * cur + S.dim + 4 + 1 = 2 * cur + S.dim + 5 by omega,
      hcur_eq ▸ hycsr.weight u k hk_lt, hyv (S.rows u)[k].fst]
    wram_simp [hcur_r, hzm]
    refine ⟨by omega, ?_⟩
    rw [show cur + 1 - CSR.offset S.dim S.rows row = k + 1 by omega,
      List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, hz10]
    exact zmod_val_add_mod_mul _ _ _
  · rintro r m hz8 ⟨-, hz10, hzm⟩
    wram_exec *
    wram_simp [h3, h4, h6, h7, hz8, hzm, hz10,
      show CSR.offset S.dim S.rows (row + 1) - CSR.offset S.dim S.rows row =
        (S.rows u).length by dsimp only [u]; omega,
      List.take_length, S.toMatrix_mulVec, u]

/-- Execution specification for `spmvCode`: writes `S.toMatrix *ᵥ v` at `outBase` in at most
`13 * m + 10 * n + 9` instructions. -/
theorem spmvCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase : ℕ} {v : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (hdisj_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_in : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    (x : Data 14) (hn : x.regs 0 = S.dim) (hp : x.regs 1 = S.modulus)
    (hin : x.regs 2 = inBase) (hout : x.regs 3 = outBase)
    (hcsr : HoldsCSR S x.mem) (hv : HoldsVec inBase S.dim S.modulus x.mem v) :
    ∃ y, ExecWithin w spmvCode x y (13 * CSR.m S.dim S.rows + 10 * S.dim + 9) ∧
      HoldsVec outBase S.dim S.modulus y.mem (S.toMatrix *ᵥ v) ∧
      Modifies (Block.mk outBase S.dim).footprint x.mem y.mem ∧
      y.regs 0 = S.dim ∧ y.regs 1 = S.modulus ∧ y.regs 2 = inBase ∧ y.regs 3 = outBase := by
  have hdbase : Fits w (CSR.dbase S.dim S.rows) := hout_fit.of_le (by omega)
  have hdb_u : Fits w (2 * CSR.m S.dim S.rows + S.dim + 4) :=
    hdbase.of_le (by unfold CSR.dbase; omega)
  have hmem3 : x.mem 3 = 0 := by simpa [CSR.offset] using hcsr.offset 0 (Nat.zero_le _)
  wram_exec * [spmvCode, hmem3]
  let I (y : Data 14) : Prop :=
    y.regs 6 ≤ S.dim ∧ y.regs 7 = y.regs 6 + 3 ∧
    y.regs 8 = CSR.offset S.dim S.rows (y.regs 6) ∧ HoldsCSR S y.mem ∧
    HoldsVec inBase S.dim S.modulus y.mem v ∧
    (∀ i : Fin S.dim, i.val < y.regs 6 → y.mem (outBase + i.val) = ((S.toMatrix *ᵥ v) i).val) ∧
    Modifies (Block.mk outBase S.dim).footprint x.mem y.mem
  let Φ (y : Data 14) : ℕ :=
    13 * (CSR.m S.dim S.rows - CSR.offset S.dim S.rows (y.regs 6)) + 10 * (S.dim - y.regs 6)
  wram_loop_potential I potential Φ [hn, hp, hin, hout]
  · exact ⟨Nat.zero_le _, by simp [CSR.offset], hcsr, hv, Modifies.refl _ _⟩
  · rintro r m ⟨hrow_le, h7, h8, hycsr, hyv, hdone, hymod⟩ hrow_lt
    have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
    have hoff_le_m : CSR.offset S.dim S.rows (r 6 + 1) ≤ CSR.m S.dim S.rows :=
      CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
    wram_call (spmvOuterBody_exec S hrow_lt hmod hdbase hin_fit hout_fit ..) framed
      [hp, hin, hout, h7, h8, hycsr, hyv] with r' m' ⟨r6, r7, r8, hm'⟩
    have hw : Modifies (Block.mk outBase S.dim).footprint m m' :=
      hm' ▸ Modifies.write_of_owns ⟨by omega, by omega⟩ _
    dsimp only [I, Φ]
    wram_simp [r6, r7, r8]
    refine ⟨⟨by omega, holdsCSR_frame hycsr (Block.le_of_mem_footprint hdisj_csr) hw,
      holdsVec_frame hyv (hdisj_in.elim Block.disj_left Block.disj_right) hw, fun i hi => ?_,
      Modifies.trans_self hymod hw⟩, by rw [hoff_succ]; omega⟩
    rw [hm']
    by_cases hir : i.val = r 6
    · rw [hir, Function.update_self, show (⟨r 6, hrow_lt⟩ : Fin S.dim) = i from Fin.ext hir.symm]
    · update_simp [hir]
      exact hdone i (by omega)
  · rintro r m ⟨hrow_le, -, -, -, -, hdone, hymod⟩ hstop
    exact ⟨by dsimp only [Φ]; wram_simp [CSR.offset]; omega, fun i => hdone i (by omega), hymod⟩

/-! ### 3. Modular dot product `acc ← (u ⬝ᵥ v) % p` -/

/-- Loop body of `dotProdCode`. -/
@[expose]
def dotProdBody : Code .standard 9 :=
  let rP : Fin 9 := 1
  let rUPtr : Fin 9 := 2
  let rVPtr : Fin 9 := 3
  let rAcc : Fin 9 := 4
  let rOne : Fin 9 := 6
  let rT1 : Fin 9 := 7
  let rT2 : Fin 9 := 8
  ram[
    rT1 ← *rUPtr; rT2 ← *rVPtr; rT1 ← rT1 * rT2; rAcc ← rAcc + rT1; rAcc ← rAcc % rP;
    rUPtr ← rUPtr + rOne; rVPtr ← rVPtr + rOne
  ]

/-- Word-RAM subroutine computing the dot product `(u ⬝ᵥ v).val` mod `p` into register `4`. -/
@[expose]
def dotProdCode : Code .standard 9 :=
  let rN : Fin 9 := 0
  let rUPtr : Fin 9 := 2
  let rAcc : Fin 9 := 4
  let rUEnd : Fin 9 := 5
  let rOne : Fin 9 := 6
  ram[
    rAcc ← #0; rOne ← #1; rUEnd ← rUPtr + rN;
    while rUPtr < rUEnd do [ ⟪dotProdBody⟫ ]
  ]

/-- Execution specification for `dotProdCode`: computes `(u ⬝ᵥ v).val` in register `4` in at most
`9 * n + 5` instructions without modifying memory. -/
theorem dotProdCode_exec {w n p uBase vBase : ℕ} [Fact p.Prime]
    {u v : Fin n → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hu_fit : Fits w (uBase + n)) (hv_fit : Fits w (vBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (hp : x.regs 1 = p)
    (hu_reg : x.regs 2 = uBase) (hv_reg : x.regs 3 = vBase)
    (hu : HoldsVec uBase n p x.mem u) (hv : HoldsVec vBase n p x.mem v) :
    ∃ y, ExecWithin w dotProdCode x y (9 * n + 5) ∧
      y.regs 4 = (u ⬝ᵥ v).val ∧ y.mem = x.mem := by
  obtain ⟨hp_pos, -, -⟩ := fits_mod_p_basics hmod
  wram_exec * [dotProdCode]
  wram_loop_count (fun pos z => uBase ≤ pos ∧ z.regs 3 = vBase + (pos - uBase) ∧
      z.regs 4 = (∑ i : Fin n, if i.val < pos - uBase then u i * v i else 0).val ∧ z.mem = x.mem)
    limit (uBase + n) cost 7 [hu_reg, hv_reg]
  · exact ⟨le_rfl, by simp⟩
  · intro pos hlt r m hpos ⟨hlo, hz3, hz4, hzm⟩
    set k := pos - uBase
    let ki : Fin n := ⟨k, by omega⟩
    have ⟨_, _, _⟩ : r 4 < p ∧ (u ki).val < p ∧ (v ki).val < p :=
      ⟨hz4 ▸ ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩
    have hv_val : x.mem (vBase + k) = (v ki).val := hv ki
    wram_exec * [dotProdBody, hpos, hz3, hzm, (show uBase + k = pos by omega) ▸ hu ki, hv_val]
    wram_simp [hpos, hzm]
    refine ⟨by omega, by omega, ?_⟩
    rw [hz4, zmod_val_add_mul, show pos + 1 - uBase = k + 1 by omega]
    congr 1
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
        (by split_ifs <;> simp_all [ki, Fin.ext_iff] <;> omega :
          (if i.val < k + 1 then u i * v i else 0) =
            (if i.val < k then u i * v i else 0) + (if i = ki then u i * v i else 0))).symm
  · rintro r m - ⟨-, -, hz4, hzm⟩
    exact ⟨by omega,
      hz4 ▸ congrArg ZMod.val (Finset.sum_congr rfl fun i _ => by simp [i.isLt]), hzm⟩

/-! ### 4. Vector copy, zero, AXPY, scale, equality, and first-nonzero scan -/

/-- Word-RAM subroutine copying `len` words from `srcBase` to `dstBase`. -/
@[expose]
def vecCopyCode : Code .standard 6 :=
  let rLen : Fin 6 := 0
  let rSrc : Fin 6 := 1
  let rDst : Fin 6 := 2
  let rEnd : Fin 6 := 3
  let rOne : Fin 6 := 4
  let rTmp : Fin 6 := 5
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rTmp ← *rSrc; *rDst ← rTmp; rSrc ← rSrc + rOne; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecCopyCode` on disjoint source and destination buffers. -/
theorem vecCopyCode_exec {w len srcBase dstBase : ℕ}
    (hfit1 : Fits w 1) (hsrc_fit : Fits w (srcBase + len)) (hdst_fit : Fits w (dstBase + len))
    (hdisj : dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (x : Data 6) (hlen : x.regs 0 = len) (hsrc : x.regs 1 = srcBase) (hdst : x.regs 2 = dstBase) :
    ∃ y, ExecWithin w vecCopyCode x y (6 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec * [vecCopyCode]
  wram_loop_count (fun pos z => srcBase ≤ pos ∧ z.regs 2 = dstBase + (pos - srcBase) ∧
      (∀ i < pos - srcBase, z.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem z.mem)
    limit (srcBase + len) cost 4 [hsrc, hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hz2, hcopied, hzmod⟩
    set k := pos - srcBase
    have hsrc_val : m pos = x.mem (srcBase + k) :=
      (hzmod _ (Block.notMem_footprint (by omega))).trans (by congr 1; omega)
    wram_exec * [hpos, hz2, hsrc_val]
    wram_simp [hpos]
    refine ⟨by omega, by omega, fun i hi => ?_,
      Modifies.trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    rcases eq_or_ne i k with rfl | hik
    · update_simp
    · update_simp [hik]
      exact hcopied i (by omega)
  · rintro r m - ⟨-, -, hcopied, hzmod⟩
    exact ⟨by omega, fun i hi => hcopied i (by omega), hzmod⟩

/-- Word-RAM subroutine zeroing `len` consecutive words starting at `dstBase`. -/
@[expose]
def vecZeroCode : Code .standard 5 :=
  let rLen : Fin 5 := 0
  let rDst : Fin 5 := 1
  let rEnd : Fin 5 := 2
  let rZero : Fin 5 := 3
  let rOne : Fin 5 := 4
  ram[
    rZero ← #0; rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      *rDst ← rZero; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecZeroCode`. -/
theorem vecZeroCode_exec {w len dstBase : ℕ}
    (hfit1 : Fits w 1) (hdst_fit : Fits w (dstBase + len))
    (x : Data 5) (hlen : x.regs 0 = len) (hdst : x.regs 1 = dstBase) :
    ∃ y, ExecWithin w vecZeroCode x y (4 * len + 5) ∧
      (∀ i < len, y.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec * [vecZeroCode]
  wram_loop_count (fun pos z => dstBase ≤ pos ∧
      (∀ i < pos - dstBase, z.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem z.mem)
    limit (dstBase + len) cost 2 [hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hzero, hzmod⟩
    wram_exec * [hpos]
    wram_simp [hpos]
    refine ⟨by omega, fun i hi => ?_,
      Modifies.trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    by_cases hik : dstBase + i = pos
    · update_simp [hik]
    · update_simp [hik]; exact hzero i (by omega)
  · rintro r m - ⟨-, hzero, hzmod⟩
    exact ⟨by omega, fun i hi => hzero i (by omega), hzmod⟩

/-- Word-RAM subroutine computing `dst[i] ← (src[i] + c * b[i]) % p` for `i < len`. -/
@[expose]
def vecAxpyCode : Code .standard 10 :=
  let rLen : Fin 10 := 0
  let rP : Fin 10 := 1
  let rScalar : Fin 10 := 2
  let rSrc : Fin 10 := 3
  let rB : Fin 10 := 4
  let rDst : Fin 10 := 5
  let rEnd : Fin 10 := 6
  let rOne : Fin 10 := 7
  let rT1 : Fin 10 := 8
  let rT2 : Fin 10 := 9
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rT1 ← *rB; rT1 ← rT1 * rScalar; rT2 ← *rSrc; rT2 ← rT2 + rT1; rT2 ← rT2 % rP; *rDst ← rT2;
      rSrc ← rSrc + rOne; rB ← rB + rOne; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecAxpyCode` (supporting in-place `dstBase = srcBase` or disjoint
`srcBase`). -/
theorem vecAxpyCode_exec {w len p srcBase bBase dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {srcVals bVals : ℕ → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hsrc_fit : Fits w (srcBase + len)) (hb_fit : Fits w (bBase + len))
    (hdst_fit : Fits w (dstBase + len))
    (hdisj_src : dstBase = srcBase ∨ dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (hdisj_b : dstBase + len ≤ bBase ∨ bBase + len ≤ dstBase)
    (x : Data 10) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hsrc : x.regs 3 = srcBase) (hb : x.regs 4 = bBase) (hdst : x.regs 5 = dstBase)
    (hsrc_mem : ∀ i < len, x.mem (srcBase + i) = (srcVals i).val)
    (hb_mem : ∀ i < len, x.mem (bBase + i) = (bVals i).val) :
    ∃ y, ExecWithin w vecAxpyCode x y (11 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, -, -⟩ := fits_mod_p_basics hmod
  wram_exec * [vecAxpyCode]
  wram_loop_count (fun pos z => srcBase ≤ pos ∧ z.regs 4 = bBase + (pos - srcBase) ∧
      z.regs 5 = dstBase + (pos - srcBase) ∧
      (∀ i < pos - srcBase, z.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
      Modifies (Block.mk dstBase (pos - srcBase)).footprint x.mem z.mem)
    limit (srcBase + len) cost 9 [hsrc, hb, hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hz4, hz5, hdone, hzmod⟩
    set k := pos - srcBase
    have hb_val : m (bBase + k) = (bVals k).val :=
      (hzmod _ (Block.notMem_footprint (by omega))).trans (hb_mem k (by omega))
    have hsrc_val : m pos = (srcVals k).val :=
      (hzmod _ (Block.notMem_footprint (by rcases hdisj_src with rfl | h1 | h2 <;> omega))).trans
        ((show pos = srcBase + k by omega) ▸ hsrc_mem k (by omega))
    have ⟨_, _, _⟩ : (srcVals k).val < p ∧ (bVals k).val < p ∧ c.val < p :=
      ⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩
    wram_exec * [hpos, hz4, hz5, hb_val, hsrc_val]
    wram_simp [hpos]
    refine ⟨by omega, by omega, by omega, fun i hi => ?_,
      Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    rcases eq_or_ne i k with rfl | hik
    · update_simp
      simpa only [Nat.mul_comm] using zmod_val_add_mul (srcVals k) c (bVals k)
    · update_simp [hik]
      exact hdone i (by omega)
  · rintro r m - ⟨-, -, -, hdone, hzmod⟩
    exact ⟨by omega, hdone, hzmod⟩

/-- Word-RAM subroutine scaling a vector in place modulo `p`: `dst[i] ← (c * dst[i]) % p`. -/
@[expose]
def vecScaleCode : Code .standard 8 :=
  let rLen : Fin 8 := 0
  let rP : Fin 8 := 1
  let rScalar : Fin 8 := 2
  let rDst : Fin 8 := 3
  let rEnd : Fin 8 := 4
  let rOne : Fin 8 := 5
  let rT1 : Fin 8 := 6
  ram[
    rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      rT1 ← *rDst; rT1 ← rT1 * rScalar; rT1 ← rT1 % rP; *rDst ← rT1; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecScaleCode`. -/
theorem vecScaleCode_exec {w len p dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {v : Fin len → ZMod p}
    (hmod : Fits w (p * p + p + 4)) (hdst_fit : Fits w (dstBase + len))
    (x : Data 8) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hdst : x.regs 3 = dstBase) (hv : HoldsVec dstBase len p x.mem v) :
    ∃ y, ExecWithin w vecScaleCode x y (7 * len + 4) ∧
      HoldsVec dstBase len p y.mem (c • v) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, -, -⟩ := fits_mod_p_basics hmod
  wram_exec * [vecScaleCode]
  wram_loop_count (fun pos z => dstBase ≤ pos ∧
      (∀ i : Fin len, i.val < pos - dstBase → z.mem (dstBase + i.val) = ((c • v) i).val) ∧
      Modifies (Block.mk dstBase (pos - dstBase)).footprint x.mem z.mem)
    limit (dstBase + len) cost 5 [hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hdone, hzmod⟩
    set k := pos - dstBase
    let ki : Fin len := ⟨k, by omega⟩
    have hval : m pos = (v ki).val :=
      (hzmod _ (Block.notMem_footprint (by omega))).trans
        ((show pos = dstBase + k by omega) ▸ hv ki)
    have ⟨_, _⟩ : (v ki).val < p ∧ c.val < p := ⟨ZMod.val_lt _, ZMod.val_lt _⟩
    wram_exec * [hpos, hval]
    wram_simp [hpos]
    refine ⟨by omega, fun i hi => ?_,
      Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    rcases eq_or_ne i ki with rfl | hik
    · rw [show dstBase + ki.val = pos by dsimp only [ki]; omega]
      update_simp
      simpa only [Nat.mul_comm, Pi.smul_apply, smul_eq_mul] using zmod_val_mul c (v ki)
    · have : i.val ≠ k := fun h => hik (Fin.ext h)
      update_simp
      exact hdone i (by omega)
  · rintro r m - ⟨-, hdone, hzmod⟩
    exact ⟨by omega, fun i => hdone i i.isLt, hzmod⟩

/-- Word-RAM subroutine checking word-for-word equality of two length-`n` arrays. -/
@[expose]
def vecEqCode : Code .standard 9 :=
  let rN : Fin 9 := 0
  let rA : Fin 9 := 1
  let rB : Fin 9 := 2
  let rRes : Fin 9 := 3
  let rEnd : Fin 9 := 4
  let rOne : Fin 9 := 5
  let rT1 : Fin 9 := 6
  let rT2 : Fin 9 := 7
  let rZero : Fin 9 := 8
  ram[
    rRes ← #1; rOne ← #1; rEnd ← rA + rN;
    while rA < rEnd do [
      rT1 ← *rA; rT2 ← *rB;
      if rT1 = rT2 then [ rZero ← #0 ] else [ rRes ← #0 ];
      rA ← rA + rOne; rB ← rB + rOne
    ]
  ]

/-- Execution specification for `vecEqCode`: sets register `3` to `1` iff the two slices match. -/
theorem vecEqCode_exec {w n aBase bBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n)) (hb_fit : Fits w (bBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (ha : x.regs 1 = aBase) (hb : x.regs 2 = bBase) :
    ∃ y, ExecWithin w vecEqCode x y (9 * n + 5) ∧
      (y.regs 3 = 1 ↔ ∀ i < n, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      y.regs 3 ≤ 1 ∧ y.mem = x.mem := by
  wram_exec * [vecEqCode]
  wram_loop_count (fun pos z => aBase ≤ pos ∧ z.regs 2 = bBase + (pos - aBase) ∧
      (z.regs 3 = 1 ↔ ∀ i < pos - aBase, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      z.regs 3 ≤ 1 ∧ z.mem = x.mem)
    limit (aBase + n) cost 7 [ha, hb]
  · intro pos hlt r m hpos ⟨hlo, hz2, hres, hle1, hzm⟩
    wram_exec * [hpos, hz2, hzm]
    · wram_simp [hpos, hzm]
      refine ⟨by omega, by omega,
        hres.trans ⟨fun hall i hi => ?_, fun hall i hi => hall i (by omega)⟩, hle1⟩
      by_cases hik : i = pos - aBase
      · simpa only [hik, show aBase + (pos - aBase) = pos by omega] using hc
      · exact hall i (by omega)
    · wram_simp [hpos, hzm]
      exact ⟨by omega, by omega, False.elim, fun hall => hc <| by
        simpa only [show aBase + (pos - aBase) = pos by omega] using hall (pos - aBase) (by omega)⟩
  · rintro r m - ⟨-, -, hres, hle1, hzm⟩
    exact ⟨by omega, hres, hle1, hzm⟩

/-- Word-RAM subroutine scanning `[aBase, aBase + n)` for the first nonzero entry. -/
@[expose]
def findNonzeroCode : Code .standard 8 :=
  let rN : Fin 8 := 0
  let rBase : Fin 8 := 1
  let rIdx : Fin 8 := 2
  let rLim : Fin 8 := 3
  let rAddr : Fin 8 := 4
  let rVal : Fin 8 := 5
  let rZero : Fin 8 := 6
  let rOne : Fin 8 := 7
  ram[
    rIdx ← #0; rLim ← rN; rZero ← #0; rOne ← #1;
    while rIdx < rLim do [
      rAddr ← rBase + rIdx; rVal ← *rAddr;
      if rVal = rZero then [ rIdx ← rIdx + rOne ] else [ rLim ← rIdx ]
    ]
  ]

/-- Execution specification for `findNonzeroCode`: returns in register `2` the least index `< n`
with a nonzero word, or `n` if all `n` words are zero. -/
theorem findNonzeroCode_exec {w n aBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n))
    (x : Data 8) (hn : x.regs 0 = n) (hbase : x.regs 1 = aBase) :
    ∃ y, ExecWithin w findNonzeroCode x y (7 * n + 6) ∧
      y.regs 2 ≤ n ∧
      (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
      (y.regs 2 < n → x.mem (aBase + y.regs 2) ≠ 0) ∧
      y.mem = x.mem := by
  wram_exec * [findNonzeroCode]
  wram_loop_invariant (fun y => y.regs 2 ≤ y.regs 3 ∧ y.regs 3 ≤ n ∧
      (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
      (y.regs 3 < n → y.regs 2 = y.regs 3 ∧ x.mem (aBase + y.regs 2) ≠ 0) ∧ y.mem = x.mem)
    measure (fun y => y.regs 3 - y.regs 2) cost 5
  · rintro r m ⟨hle, hlim, hzeros, hfound, hym⟩ hlt
    wram_exec * [hym]
    · wram_simp [hym]
      exact ⟨⟨by omega, hlim, fun j hj => by
        by_cases hj2 : j = r 2
        exacts [hj2 ▸ hc, hzeros j (by omega)],
        fun hlim_lt => absurd (hfound hlim_lt).1 (by omega)⟩, by omega⟩
    · wram_simp [hym]
      exact ⟨⟨le_rfl, by omega, hzeros, fun _ => hc⟩, by omega⟩
  · rintro r m ⟨hle, hlim, hzeros, hfound, hym⟩ hstop
    exact ⟨by omega, by omega, hzeros, fun hlt => (hfound (by omega)).2, hym⟩

/-- Translates the output flag of `vecEqCode` on two `HoldsVec` slices into `u = v`. -/
theorem vecEq_of_holdsVec {n p aBase bBase r : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {u v : Fin n → ZMod p} (hu : HoldsVec aBase n p mem u) (hv : HoldsVec bBase n p mem v)
    (hiff : r = 1 ↔ ∀ i < n, mem (aBase + i) = mem (bBase + i)) (hle : r ≤ 1) :
    (r = 1 ↔ u = v) ∧ r = if u = v then 1 else 0 := by
  have heq : r = 1 ↔ u = v := hiff.trans
    ⟨fun h => funext fun i => ZMod.val_injective p (hu i ▸ hv i ▸ h i.val i.isLt),
     fun h i hi => by rw [hu ⟨i, hi⟩, hv ⟨i, hi⟩, h]⟩
  exact ⟨heq, by split_ifs <;> grind⟩

/-- Translates the output index of `findNonzeroCode` on a `HoldsVec` slice into `v = 0` vs
`v ≠ 0`. -/
theorem holdsVec_eq_zero_iff_findNonzero {n p base idx : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {v : Fin n → ZMod p} (hv : HoldsVec base n p mem v)
    (hz : ∀ j < idx, mem (base + j) = 0) (hnz : idx < n → mem (base + idx) ≠ 0) :
    (idx = n → v = 0) ∧ (idx < n → v ≠ 0) :=
  ⟨fun h => funext fun i => (ZMod.val_eq_zero _).mp (hv i ▸ hz i.val (h ▸ i.isLt)),
   fun h hv0 => hnz h (by rw [hv ⟨idx, h⟩, hv0]; simp)⟩

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
