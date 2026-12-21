/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.CountPrime
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Monotone
import CslibFrontier.Algorithms.ExactTriangle.CountPrime.Extraction
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Matrix
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Exec
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native modular counter execution from original caller data

The fixed 128-register program computes its logarithm, padding, layout, three unsigned residue
arrays (`residues`, `residueArrays`), Morton spread table and cyclic coefficient matrices,
seven-product Strassen recursion (`product`), and selected-coefficient scan (`countStep`, `count`),
returning the exact `countZeroMod` value in `Reg.result`. No intermediate layout, table, matrix,
execution or time certificate is an argument. Original signed arrays may alias each other below
the dirty workspace; outside memory and persistent original parameters are preserved.

## Main definitions

* `ScanLocal`: register footprint of the selected-coefficient scan.

## Main results

* `exec_residues`, `exec_residueArrays`: charged single- and three-matrix signed-remainder calls.
* `exec_countStep`, `exec_count`, `exec_count_coefficients`: charged selected-coefficient scan
  returning `countZeroMod`.
* `exec_product`, `exec_product_count`: charged low-bank Strassen call and product-plus-scan
  composition.
* `exec_ready`, `exec`: complete native counter execution from setup-ready metadata and from
  original caller registers and signed arrays.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.ForMathlib.Nat

/-- Complete actual residue call for a matrix, with source and destination parameters in the
protected metadata bank. No residue array is supplied to the algorithm. -/
theorem exec_residues {w n p a b : ℕ} (src dst : Fin 128) (x : Data 128)
    (hsrc : 64 ≤ src.val) (hdst : 64 ≤ dst.val) (values : ℕ → ℤ)
    (hp : 0 < p) (hc : x.regs Reg.cells = n * n)
    (ha : x.regs src = a) (hb : x.regs dst = b)
    (hm : x.regs Reg.encodedModulus = encode (p : ℤ))
    (hmod : GenericRAM.Signed.Fits w (p : ℤ))
    (hv : ∀ i < n * n, GenericRAM.Signed.Fits w (values i))
    (haf : Fits (w + 2) (a + n * n)) (hbf : Fits (w + 2) (b + n * n))
    (hdisjoint : a + n * n ≤ b)
    (hinput : ∀ i < n * n, x.mem (a + i) = encode (values i)) :
    ∃ y, ExecWithin (w + 2) (residues src dst) x y (23 * (n * n) + 8) ∧
      (∀ i < n * n, y.mem (b + i) = (values i % (p : ℤ)).toNat) ∧
      (∀ d, d < b ∨ b + n * n ≤ d → y.mem d = x.mem d) ∧
      ∀ j, 16 ≤ j.val → y.regs j = x.regs j := by
  have hs : src ≠ Reg.low9 := fun h => by subst h; contradiction
  have hd9 : dst ≠ Reg.low9 := fun h => by subst h; contradiction
  have hd10 : dst ≠ Reg.low10 := fun h => by subst h; contradiction
  wram_exec [residues, ha, hb, hc, hm, hs, hd9, hd10]
  wram_call (ThreeSum.ChanHe.Residues.exec _ values hp hmod
    (by wram_simp) (by wram_simp; exact hv) (by wram_simp; exact haf)
    (by wram_simp; exact hbf) (by wram_simp; exact hdisjoint)
    (by wram_simp; exact hinput))
    canonical (Fin.castLE_injective _) with s ⟨memory, -⟩
  wram_simp at memory
  refine ⟨by wram_simp; omega, ?_, ?_, ?_⟩
  · intro i hi
    wram_simp [memory, ThreeSum.ChanHe.Residues.memory]
    exact ite_eq_left (by omega)
  · intro d hd
    wram_simp [memory, ThreeSum.ChanHe.Residues.memory]
    exact ite_eq_right (by omega)
  · intro j hj
    refine (Data.extend_castLE_regs_of_le s _ j hj).trans ?_
    have hne : j ≠ Reg.low9 ∧ j ≠ Reg.low10 ∧ j ≠ Reg.low11 ∧ j ≠ Reg.low12 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst j; contradiction)
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

/-- Compute all original unsigned residue words using only actual caller matrix data. -/
theorem exec_residueArrays {w n p k scratch a b c : ℕ} (x : Data 128)
    (u v z : ℕ → ℤ) (hp : 0 < p) (ready : CounterRegisters n p k scratch a b c x)
    (ha : a + n * n ≤ scratch) (hb : b + n * n ≤ scratch) (hc : c + n * n ≤ scratch)
    (hmod : GenericRAM.Signed.Fits w (p : ℤ))
    (hu : ∀ i < n * n, GenericRAM.Signed.Fits w (u i))
    (hv : ∀ i < n * n, GenericRAM.Signed.Fits w (v i))
    (hz : ∀ i < n * n, GenericRAM.Signed.Fits w (z i))
    (hinU : ∀ i < n * n, x.mem (a + i) = encode (u i))
    (hinV : ∀ i < n * n, x.mem (b + i) = encode (v i))
    (hinZ : ∀ i < n * n, x.mem (c + i) = encode (z i))
    (hw : Fits (w + 2) (addressBudget n p k scratch a b c)) :
    ∃ y, ExecWithin (w + 2) residueArrays x y (69 * (n * n) + 24) ∧
      CounterRegisters n p k scratch a b c y ∧
      (∀ i < n * n, y.mem (scratch + i) = (u i % (p : ℤ)).toNat) ∧
      (∀ i < n * n, y.mem (scratch + n * n + i) = (v i % (p : ℤ)).toNat) ∧
      (∀ i < n * n, y.mem (scratch + 2 * (n * n) + i) = (z i % (p : ℤ)).toNat) ∧
      ∀ d, d < scratch ∨ scratch + 3 * (n * n) ≤ d → y.mem d = x.mem d := by
  have h4pos : 0 < 4 ^ k := by positivity
  have h2pos : 0 < 2 ^ k := by positivity
  have fit (d : ℕ) (hd : d ≤ scratch + 3 * (n * n)) : Fits (w + 2) d :=
    hw.of_le (hd.trans (by dsimp [addressBudget]; omega))
  have encoded (s : Data 128) (hs : CounterRegisters n p k scratch a b c s) :
      s.regs Reg.encodedModulus = encode (p : ℤ) := by
    simp [hs.layout.encodedModulus_eq, encode]
  obtain ⟨x1, run1, val1, frame1, regs1⟩ := exec_residues Reg.inputAB Reg.residueAB x
    (by decide) (by decide) u hp ready.layout.cells_eq ready.inputAB ready.layout.residueAB_eq
    (encoded x ready) hmod hu (fit _ (by omega)) (fit _ (by omega)) ha hinU
  have meta1 := ready.congr fun j hj => regs1 j (by dsimp [MetadataRegister] at hj; omega)
  obtain ⟨x2, run2, val2, frame2, regs2⟩ := exec_residues Reg.inputBC Reg.residueBC x1
    (by decide) (by decide) v hp meta1.layout.cells_eq meta1.inputBC meta1.layout.residueBC_eq
    (encoded x1 meta1) hmod hv (fit _ (by omega)) (fit _ (by omega)) (by omega)
    fun i hi => (frame1 _ (Or.inl (by omega))).trans (hinV i hi)
  have meta2 := meta1.congr fun j hj => regs2 j (by dsimp [MetadataRegister] at hj; omega)
  obtain ⟨y, run3, val3, frame3, regs3⟩ := exec_residues Reg.inputAC Reg.residueAC x2
    (by decide) (by decide) z hp meta2.layout.cells_eq meta2.inputAC meta2.layout.residueAC_eq
    (encoded x2 meta2) hmod hz (fit _ (by omega)) (fit _ (by omega)) (by omega)
    fun i hi => (frame2 _ (Or.inl (by omega))).trans
      ((frame1 _ (Or.inl (by omega))).trans (hinZ i hi))
  refine ⟨y, (run1.seq (run2.seq run3)).mono (by omega),
    meta2.congr (fun j hj => regs3 j (by unfold MetadataRegister at hj; omega)),
    fun i hi => (frame3 _ (Or.inl (by omega))).trans
      ((frame2 _ (Or.inl (by omega))).trans (val1 i hi)),
    fun i hi => (frame3 _ (Or.inl (by omega))).trans (val2 i hi), val3, fun d hd => ?_⟩
  rw [frame3 _ (hd.imp (fun h => by omega) (fun h => by omega)),
    frame2 _ (hd.imp (fun h => by omega) (fun h => by omega)),
    frame1 _ (hd.imp id (fun h => by omega))]

/-- The scan modifies only its result and the shared coordinate/address temporaries. -/
@[expose] def ScanLocal (j : Fin 128) : Prop := j = Reg.result ∨ 87 ≤ j.val ∧ j.val ≤ 97

instance (j : Fin 128) : Decidable (ScanLocal j) :=
  inferInstanceAs (Decidable (j = Reg.result ∨ 87 ≤ j.val ∧ j.val ≤ 97))

private theorem countStep_preserves (j : Fin 128) (hj : ¬ScanLocal j) :
    countStep.Preserves j := by decide +kernel +revert

/-- One actual selected coefficient, including the real zero/nonzero residue branch and
signed-to-unsigned division. The sum and all addresses fit by the displayed numerical bound. -/
theorem exec_countStep {w n p k i r value total : ℕ} (x : Data 128)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hi : x.regs Reg.index = i) (hlt : i < n * n) (hpadding : n ≤ 2 ^ k)
    (hr : x.mem (x.regs Reg.residueAB + i) = r) (hrlt : r < p)
    (hvalue : x.mem (x.regs Reg.matrixR + Morton.index (i / n) (i % n) * p +
      (if r = 0 then 0 else p - r)) = encode (value : ℤ))
    (hbound : value ≤ n) (hresult : x.regs Reg.result = total) (htotal : total ≤ i * n)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Morton.spread j)
    (hw : Fits w (x.regs Reg.spread + x.regs Reg.residueAB + x.regs Reg.matrixR +
      4 ^ k * p + 4 ^ k + 2 ^ k + n * n * n + n * n + p + 16)) :
    ∃ y, ExecWithin w countStep x y 20 ∧ y.mem = x.mem ∧
      y.regs Reg.index = i + 1 ∧ y.regs Reg.result = total + value ∧
      ∀ j, ¬ScanLocal j → y.regs j = x.regs j := by
  have hnpos : 0 < n := by nlinarith
  have hrow : i / n < n := (Nat.div_lt_iff_lt_mul hnpos).mpr hlt
  have hcol : i % n < n := Nat.mod_lt _ hnpos
  have hposition := Morton.index_lt (hrow.trans_le hpadding) (hcol.trans_le hpadding)
  have hprod := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hposition)
  rw [Nat.succ_mul] at hprod
  have hsum : total + value ≤ n * n * n := by
    have he := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at he; omega
  have kv : encode (value : ℤ) / 2 = value := by simp [encode_div_two]
  refine WP.exists_execWithin_preserves (fun j hj => countStep_preserves j hj) ?_
  wram_exec * [countStep, hi, hn]
  wram_call (exec_morton (k := k) _ (by wram_simp [h2])
    (by wram_simp; exact hrow.trans_le hpadding)
    (by wram_simp; exact hcol.trans_le hpadding)
    (by wram_simp; exact htable)
    (by wram_simp; fits)) with s ⟨sm, sp, sr⟩
  wram_simp at sm sp
  have sab : s.regs Reg.residueAB = x.regs Reg.residueAB := by regs_frame
  have si : s.regs Reg.index = i := by regs_frame
  have szero : s.regs Reg.zero = 0 := by regs_frame
  have smod : s.regs Reg.modulus = p := by regs_frame
  have smat : s.regs Reg.matrixR = x.regs Reg.matrixR := by regs_frame
  have stwo : s.regs Reg.two = 2 := by regs_frame
  have sone : s.regs Reg.one = 1 := by regs_frame
  have sres : s.regs Reg.result = total := by regs_frame
  by_cases hz : r = 0 <;>
    · simp only [hz, ↓reduceIte, Nat.add_zero] at hvalue
      wram_exec * [hvalue, kv]
      exact fun hpres => ⟨sm, by wram_simp, by wram_simp, hpres⟩

private theorem scan_sum_le {n t : ℕ} (values : ℕ → ℕ)
    (hv : ∀ i < t, values i ≤ n) : ∑ i ∈ Finset.range t, values i ≤ t * n := by
  calc
    _ ≤ ∑ _i ∈ Finset.range t, n := Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi)
    _ = t * n := by simp

/-- Execute the complete original-pair scan, including initialization, every coefficient
load/decoding/addition, all loop controls and exit. No memory word is changed. -/
theorem exec_count {w n p k : ℕ} (x : Data 128) (keys values : ℕ → ℕ)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hc : x.regs Reg.cells = n * n) (hpadding : n ≤ 2 ^ k)
    (hkeys : ∀ i < n * n, keys i < p) (hbound : ∀ i < n * n, values i ≤ n)
    (hresidues : ∀ i < n * n, x.mem (x.regs Reg.residueAB + i) = keys i)
    (hproduct : ∀ i < n * n,
      x.mem (x.regs Reg.matrixR + Morton.index (i / n) (i % n) * p +
        (if keys i = 0 then 0 else p - keys i)) = encode (values i : ℤ))
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Morton.spread j)
    (hw : Fits w (x.regs Reg.spread + x.regs Reg.residueAB + x.regs Reg.matrixR +
      4 ^ k * p + 4 ^ k + 2 ^ k + n * n * n + n * n + p + 16)) :
    ∃ y, ExecWithin w count x y (22 * (n * n) + 4) ∧ y.mem = x.mem ∧
      y.regs Reg.result = ∑ i ∈ Finset.range (n * n), values i ∧
      ∀ j, ¬ScanLocal j → y.regs j = x.regs j := by
  wram_exec * [count]
  wram_loop_count
    (fun idx y => y.mem = x.mem ∧ y.regs Reg.result = ∑ i ∈ Finset.range idx, values i)
    limit (n * n) cost 20 [hc]
  · simp
  · intro idx hlt v m hidx ⟨memory, result⟩
    wram_call (exec_countStep _ (by wram_simp [hn]) (by wram_simp [hp]) (by wram_simp [hidx]) hlt
      hpadding (by wram_simp [memory, hresidues _ hlt]) (hkeys _ hlt)
      (by wram_simp [memory, hproduct _ hlt]) (hbound _ hlt) (by wram_simp [result])
      (scan_sum_le values (fun i hi => hbound i (hi.trans hlt)))
      (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
      (fun j hj => by wram_simp [memory, htable j hj]) (by wram_simp; exact hw))
      with z ⟨zm, zi, zr, _⟩
    exact ⟨le_rfl, zi, by wram_simp [zm, memory], by rw [Finset.sum_range_succ, zr]⟩
  · intro v m _ ⟨memory, result⟩
    refine ⟨by omega, memory, result, fun j hj => ?_⟩
    have hp : countStep.Preserves j := by
      revert j hj
      decide +kernel
    have hne : j ≠ Reg.index ∧ j ≠ Reg.result := by
      revert j hj
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

/-- Scan actual computed residue/product readback and obtain precisely the existing modular
triangle count, with original row-major coordinates, zero padding and both residue branches. -/
theorem exec_count_coefficients {w n p k : ℕ} (x : Data 128)
    (wAB wBC wAC : Fin n → Fin n → ℤ) (hpositive : 0 < p) (hpadding : n ≤ 2 ^ k)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hc : x.regs Reg.cells = n * n)
    (hresidue : ∀ a b : Fin n, x.mem (x.regs Reg.residueAB + a.val * n + b.val) =
      (wAB a b % (p : ℤ)).toNat)
    (hproduct : ∀ i < 4 ^ k * p, x.mem (x.regs Reg.matrixR + i) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.multiply p k
        (Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p wAC)
        (Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p wBC) i))
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Morton.spread j)
    (hw : Fits w (x.regs Reg.spread + x.regs Reg.residueAB + x.regs Reg.matrixR +
      4 ^ k * p + 4 ^ k + 2 ^ k + n * n * n + n * n + p + 16)) :
    ∃ y, ExecWithin w count x y (22 * (n * n) + 4) ∧ y.mem = x.mem ∧
      y.regs Reg.result = Cslib.Algorithms.ExactTriangle.countZeroMod wAB wBC wAC p ∧
      ∀ j, ¬ScanLocal j → y.regs j = x.regs j := by
  let keys (i : ℕ) : ℕ := if h : i < n * n then
    let q := finProdFinEquiv.symm (⟨i, h⟩ : Fin (n * n))
    (wAB q.1 q.2 % (p : ℤ)).toNat else 0
  let values := Cslib.Algorithms.ExactTriangle.CountPrime.rowMajorCoefficient p k wAB wBC wAC
  have keys_at (i : ℕ) (hi : i < n * n) : keys i =
      (wAB (finProdFinEquiv.symm (⟨i, hi⟩ : Fin (n * n))).1
        (finProdFinEquiv.symm (⟨i, hi⟩ : Fin (n * n))).2 % (p : ℤ)).toNat := by
    simp only [keys, dite_eq_left hi]
  have residue (i : ℕ) (hi : i < n * n) :
      x.mem (x.regs Reg.residueAB + i) = keys i := by
    let q := finProdFinEquiv.symm (⟨i, hi⟩ : Fin (n * n))
    have index : q.1.val * n + q.2.val = i := Nat.div_add_mod' i n
    rw [keys_at i hi]
    change x.mem (x.regs Reg.residueAB + i) = (wAB q.1 q.2 % (p : ℤ)).toNat
    simpa only [Nat.add_assoc, index] using hresidue q.1 q.2
  have product (i : ℕ) (hi : i < n * n) :
      x.mem (x.regs Reg.matrixR + Morton.index (i / n) (i % n) * p +
        (if keys i = 0 then 0 else p - keys i)) = encode (values i : ℤ) := by
    let q := finProdFinEquiv.symm (⟨i, hi⟩ : Fin (n * n))
    have qr : q.1.val = i / n := rfl
    have qc : q.2.val = i % n := rfl
    have key : keys i = (wAB q.1 q.2 % (p : ℤ)).toNat := keys_at i hi
    have val : values i = Cslib.Algorithms.ExactTriangle.CountPrime.pairCoefficient
        p k wAB wBC wAC q.1 q.2 := by
      simp only [values, Cslib.Algorithms.ExactTriangle.CountPrime.rowMajorCoefficient,
        dite_eq_left hi]
      rfl
    have hidx := Morton.index_lt (q.1.isLt.trans_le hpadding) (q.2.isLt.trans_le hpadding)
    have hr : ((-wAB q.1 q.2) % (p : ℤ)).toNat < p := Int.natMod_lt hpositive.ne'
    have entry := hproduct (Morton.index q.1 q.2 * p +
      ((-wAB q.1 q.2) % (p : ℤ)).toNat) (by
        simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hidx hr)
    rw [← Cslib.Algorithms.ExactTriangle.CountPrime.pairCoefficient_cast
      hpositive.ne' hpadding wAB wBC wAC q.1 q.2] at entry
    simpa only [Nat.add_assoc, qr, qc, val, key, Int.toNat_neg_emod hpositive] using entry
  obtain ⟨y, he, memory, result, regs⟩ := exec_count x keys values hn hp hc hpadding
    (by intro i hi; rw [keys_at i hi]; exact Int.natMod_lt hpositive.ne')
    (fun _ _ => Cslib.Algorithms.ExactTriangle.CountPrime.rowMajorCoefficient_le
      hpositive.ne' hpadding wAB wBC wAC)
    residue product h0 h1 h2 htable hw
  exact ⟨y, he, memory,
    result.trans (Cslib.Algorithms.ExactTriangle.CountPrime.sum_rowMajorCoefficient
      hpositive.ne' hpadding wAB wBC wAC), regs⟩

/-- Invoke the actual complete native Strassen program, charging argument copies, all
coefficient arithmetic/recursion and loop exit. No multiplication/run/time contract is assumed. -/
theorem exec_product {w p k : ℕ} (x : Data 128) (u v : ℕ → ℤ)
    (hp : 0 < p) (hpr : x.regs Reg.modulus = p) (hkr : x.regs Reg.depth = k)
    (hPQ : x.regs Reg.matrixP + 4 ^ k * p ≤ x.regs Reg.matrixQ)
    (hQR : x.regs Reg.matrixQ + 4 ^ k * p ≤ x.regs Reg.matrixR)
    (hRS : x.regs Reg.matrixR + 4 ^ k * p ≤ x.regs Reg.productScratch)
    (hu : ∀ i < 4 ^ k * p, (u i).natAbs ≤ 1)
    (hv : ∀ i < 4 ^ k * p, (v i).natAbs ≤ 1)
    (hleft : ∀ i < 4 ^ k * p, x.mem (x.regs Reg.matrixP + i) = encode (u i))
    (hright : ∀ i < 4 ^ k * p, x.mem (x.regs Reg.matrixQ + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w ((2 * (p + 4) * 16 ^ k : ℕ) : ℤ))
    (haddr : Fits (w + 2) (Strassen.addressBound (x.regs Reg.productScratch + 4 ^ k * p)
      (x.regs Reg.productScratch + 4 ^ k * p) k)) :
    ∃ y, ExecWithin (w + 2) product x y (Strassen.traceBudget p k + 4 * k + 38) ∧
      (∀ i < 4 ^ k * p, y.mem (x.regs Reg.matrixR + i) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.multiply p k u v i)) ∧
      (∀ d, ¬Strassen.NodeWrites p k (x.regs Reg.matrixR) (x.regs Reg.productScratch)
        (x.regs Reg.productScratch + 4 ^ k * p) (x.regs Reg.productScratch + 4 ^ k * p) d →
        y.mem d = x.mem d) ∧
      ∀ i, 64 ≤ i.val → y.regs i = x.regs i := by
  have hmag' : GenericRAM.Signed.Fits w (Strassen.magnitudeBound p 1 1 k : ℤ) := by
    convert hmag using 1
    simp [Strassen.magnitudeBound,
      CyclicConvolution.magnitudeBound, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  wram_exec [product, hpr, hkr]
  wram_call (Strassen.exec _ u v hp (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by omega) (by omega) hRS (Or.inl (by omega)) (Or.inl hQR)
    hu hv hleft hright hmag' haddr)
    canonical (Fin.castLE_injective _) with s result
  refine ⟨by omega, result.values, result.outside, fun i hi => ?_⟩
  refine (Data.extend_castLE_regs_of_le s _ i hi).trans ?_
  have hne : i ≠ Reg.low32 ∧ i ≠ Reg.low33 ∧ i ≠ Reg.low34 ∧ i ≠ Reg.low35 ∧
      i ≠ Reg.low36 ∧ i ≠ Reg.low46 := by revert i hi; decide
  wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]

private theorem metadata_not_scan (j : Fin 128) (hj : MetadataRegister j) : ¬ScanLocal j := by
  decide +kernel +revert

/-- Invoke the concrete native Strassen controller and count its actual computed coefficients.
The entire original/residue/table prefix and all memory beyond the explicit scratch/stack
window survive; dirty product and scratch words require no clearing hypothesis. -/
theorem exec_product_count {w n p k scratch a b c : ℕ} (x : Data 128)
    (wAB wBC wAC : Fin n → Fin n → ℤ) (hp : 0 < p) (hn : n ≤ 2 ^ k)
    (ready : CounterRegisters n p k scratch a b c x)
    (hAB : ∀ u v : Fin n, x.mem (x.regs Reg.residueAB + u.val * n + v.val) =
      (wAB u v % (p : ℤ)).toNat)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Morton.spread j)
    (hleft : ∀ i < 4 ^ k * p, x.mem (x.regs Reg.matrixP + i) = encode
      (Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p wAC i))
    (hright : ∀ i < 4 ^ k * p, x.mem (x.regs Reg.matrixQ + i) = encode
      (Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p wBC i))
    (hmag : GenericRAM.Signed.Fits w ((2 * (p + 4) * 16 ^ k : ℕ) : ℤ))
    (hw : Fits (w + 2) (addressBudget n p k scratch a b c)) :
    ∃ y, ExecWithin (w + 2) (.seq product count) x y
        (Strassen.traceBudget p k + 4 * k + 22 * (n * n) + 42) ∧
      CounterRegisters n p k scratch a b c y ∧
      y.regs Reg.result = Cslib.Algorithms.ExactTriangle.countZeroMod wAB wBC wAC p ∧
      ∀ d, d < x.regs Reg.matrixR ∨
        x.regs Reg.productScratch + 4 ^ k * p + 7 * (k + 1) ≤ d → y.mem d = x.mem d := by
  have h4 : 0 < 4 ^ k := by positivity
  have h2 : 0 < 2 ^ k := by positivity
  have harea : 0 < 4 ^ k * p := Nat.mul_pos h4 hp
  have hPQ : x.regs Reg.matrixP + 4 ^ k * p ≤ x.regs Reg.matrixQ := by
    rw [ready.layout.matrixP_eq, ready.layout.matrixQ_eq]
  have hQR : x.regs Reg.matrixQ + 4 ^ k * p ≤ x.regs Reg.matrixR := by
    rw [ready.layout.matrixQ_eq, ready.layout.matrixR_eq]; omega
  have hRS : x.regs Reg.matrixR + 4 ^ k * p ≤ x.regs Reg.productScratch := by
    rw [ready.layout.matrixR_eq, ready.layout.productScratch_eq]; omega
  obtain ⟨s, productRun, productValues, productFrame, productRegs⟩ := exec_product x
    (Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p wAC)
    (Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p wBC)
    hp ready.layout.modulus_eq ready.layout.depth_eq hPQ hQR hRS
    (fun i _ => Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients_natAbs_le_one p wAC i)
    (fun i _ => Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients_natAbs_le_one p wBC i)
    hleft hright hmag (by
      unfold Strassen.addressBound
      rw [ready.layout.productScratch_eq]
      exact hw.of_le (by unfold addressBudget; omega))
  have keep1 (j : Fin 128) (hj : MetadataRegister j) : s.regs j = x.regs j :=
    productRegs j hj.1
  have ready1 := ready.congr keep1
  have before (d : ℕ) (hd : d < x.regs Reg.matrixR) : s.mem d = x.mem d :=
    productFrame d (by unfold Strassen.NodeWrites; omega)
  have pair_lt (u v : Fin n) : u.val * n + v.val < n * n := by
    have h := (finProdFinEquiv (u, v)).isLt
    change v.val + n * u.val < n * n at h
    simpa only [Nat.add_comm, Nat.mul_comm] using h
  obtain ⟨y, scanRun, scanMemory, result, scanRegs⟩ := exec_count_coefficients s
    wAB wBC wAC hp hn ready1.layout.side_eq ready1.layout.modulus_eq ready1.layout.cells_eq
    (fun u v => by
      have := pair_lt u v
      rw [keep1 Reg.residueAB (by decide), before _ (by
        rw [ready.layout.residueAB_eq, ready.layout.matrixR_eq]; omega)]
      exact hAB u v)
    (by simpa only [keep1 Reg.matrixR (by decide)] using productValues)
    ready1.zero ready1.one ready1.two
    (fun j hj => by
      rw [keep1 Reg.spread (by decide), before _ (by
        rw [ready.layout.spread_eq, ready.layout.matrixR_eq]; omega)]
      exact htable j hj)
    (by
      rw [keep1 Reg.spread (by decide), keep1 Reg.residueAB (by decide),
        keep1 Reg.matrixR (by decide), ready.layout.spread_eq, ready.layout.residueAB_eq,
        ready.layout.matrixR_eq]
      exact hw.of_le (by unfold addressBudget; omega))
  refine ⟨y, (productRun.seq scanRun).mono (by omega),
    ready1.congr (fun j hj => scanRegs j (metadata_not_scan j hj)), result, ?_⟩
  intro d hd
  rw [scanMemory]
  exact productFrame d (by unfold Strassen.NodeWrites; omega)

/-- Compose the actual residue/matrix/seven-product/extraction pipeline. This internal theorem
consumes setup's computed register meaning, not any intermediate table, matrix or run oracle. -/
theorem exec_ready {w n p k scratch a b c A : ℕ} (x : Data 128)
    (u v z : ℕ → ℤ) (hp : 0 < p) (hn : n ≤ 2 ^ k)
    (ready : CounterRegisters n p k scratch a b c x)
    (ha : a + n * n ≤ scratch) (hb : b + n * n ≤ scratch) (hc : c + n * n ≤ scratch)
    (hu : ∀ i < n * n, (u i).natAbs ≤ A)
    (hv : ∀ i < n * n, (v i).natAbs ≤ A)
    (hz : ∀ i < n * n, (z i).natAbs ≤ A)
    (hinU : ∀ i < n * n, x.mem (a + i) = encode (u i))
    (hinV : ∀ i < n * n, x.mem (b + i) = encode (v i))
    (hinZ : ∀ i < n * n, x.mem (c + i) = encode (z i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBudget p k A : ℤ))
    (hw : Fits (w + 2) (addressBudget n p k scratch a b c)) :
    ∃ y, ExecWithin (w + 2)
        (.seq residueArrays (.seq coefficientMatrices (.seq product count))) x y
        (readyCost n p k) ∧
      CounterRegisters n p k scratch a b c y ∧
      y.regs Reg.result = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => u (α.val * n + β.val))
        (fun α β : Fin n => v (α.val * n + β.val))
        (fun α β : Fin n => z (α.val * n + β.val)) p ∧
      ∀ d, d < scratch ∨ memoryEnd n p k scratch ≤ d → y.mem d = x.mem d := by
  have h16 : 0 < 16 ^ k := by positivity
  have h4 : 0 < 4 ^ k := by positivity
  have h2 : 0 < 2 ^ k := by positivity
  have harea : 0 < 4 ^ k * p := Nat.mul_pos h4 hp
  have hA : A ≤ magnitudeBudget p k A := by unfold magnitudeBudget; omega
  have hP : p ≤ magnitudeBudget p k A := by unfold magnitudeBudget; omega
  have hM : 2 * (p + 4) * 16 ^ k ≤ magnitudeBudget p k A := by unfold magnitudeBudget; omega
  have modFit : GenericRAM.Signed.Fits w (p : ℤ) :=
    hmag.of_natAbs_le (by simpa only [Int.natAbs_natCast] using hP)
  obtain ⟨x1, residueRun, ready1, resAB, resBC, resAC, residueFrame⟩ := exec_residueArrays x
    u v z hp ready ha hb hc modFit
    (fun i hi => hmag.of_natAbs_le ((hu i hi).trans hA))
    (fun i hi => hmag.of_natAbs_le ((hv i hi).trans hA))
    (fun i hi => hmag.of_natAbs_le ((hz i hi).trans hA)) hinU hinV hinZ hw
  let wAB := fun α β : Fin n => u (α.val * n + β.val)
  let wBC := fun α β : Fin n => v (α.val * n + β.val)
  let wAC := fun α β : Fin n => z (α.val * n + β.val)
  have pair_lt (α β : Fin n) : α.val * n + β.val < n * n := by
    have h := (finProdFinEquiv (α, β)).isLt
    change β.val + n * α.val < n * n at h
    simpa only [Nat.add_comm, Nat.mul_comm] using h
  obtain ⟨x2, matrixRun, ready2, table, left, right, matrixFrame⟩ :=
    exec_coefficientMatrices x1 wBC wAC hp ready1
    (fun α β => by
      simpa only [ready1.layout.residueBC_eq, Nat.add_assoc, wBC] using resBC _ (pair_lt α β))
    (fun α β => by
      simpa only [ready1.layout.residueAC_eq, Nat.add_assoc, wAC] using resAC _ (pair_lt α β)) hw
  obtain ⟨y, solveRun, ready3, result, solveFrame⟩ := exec_product_count x2
    wAB wBC wAC hp hn ready2
    (fun α β => by
      have := pair_lt α β
      rw [ready2.layout.residueAB_eq,
        matrixFrame _ (Or.inl (by rw [ready1.layout.spread_eq]; omega))]
      simpa only [Nat.add_assoc, wAB] using resAB _ (pair_lt α β))
    (by simpa only [ready2.layout.spread_eq, ready1.layout.spread_eq] using table)
    (by simpa only [ready2.layout.matrixP_eq, ready1.layout.matrixP_eq] using left)
    (by simpa only [ready2.layout.matrixQ_eq, ready1.layout.matrixQ_eq] using right)
    (hmag.of_natAbs_le (by simpa only [Int.natAbs_natCast] using hM)) hw
  refine ⟨y, (residueRun.seq (matrixRun.seq solveRun)).mono (by
    unfold readyCost
    nlinarith), ready3, result, ?_⟩
  intro d hd
  unfold memoryEnd at hd
  rw [solveFrame d (by rw [ready2.layout.matrixR_eq, ready2.layout.productScratch_eq]; omega),
    matrixFrame d (by rw [ready1.layout.spread_eq, ready1.layout.matrixR_eq]; omega)]
  exact residueFrame d (by omega)

/-- Complete actual caller execution from ordinary runtime arguments and original signed
array words, with raw count, computed metadata, dirty-workspace frame and all native costs.
The final halt is excluded here and is charged by initialized flat clients. -/
theorem exec {w n p scratch a b c A : ℕ} (x : Data 128) (u v z : ℕ → ℤ)
    (hp0 : 0 < p) (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hAB : x.regs Reg.inputAB = a) (hBC : x.regs Reg.inputBC = b)
    (hAC : x.regs Reg.inputAC = c) (hs : x.regs Reg.scratch = scratch)
    (ha : a + n * n ≤ scratch) (hb : b + n * n ≤ scratch) (hc : c + n * n ≤ scratch)
    (hu : ∀ i < n * n, (u i).natAbs ≤ A)
    (hv : ∀ i < n * n, (v i).natAbs ≤ A)
    (hz : ∀ i < n * n, (z i).natAbs ≤ A)
    (hinU : ∀ i < n * n, x.mem (a + i) = encode (u i))
    (hinV : ∀ i < n * n, x.mem (b + i) = encode (v i))
    (hinZ : ∀ i < n * n, x.mem (c + i) = encode (z i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBudget p (Nat.clog 2 n) A : ℤ))
    (hw : Fits (w + 2) (addressBudget n p (Nat.clog 2 n) scratch a b c)) :
    ∃ y, ExecWithin (w + 2) program x y (cost n p) ∧
      CounterRegisters n p (Nat.clog 2 n) scratch a b c y ∧
      y.regs Reg.result = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => u (α.val * n + β.val))
        (fun α β : Fin n => v (α.val * n + β.val))
        (fun α β : Fin n => z (α.val * n + β.val)) p ∧
      ∀ d, d < scratch ∨ memoryEnd n p (Nat.clog 2 n) scratch ≤ d → y.mem d = x.mem d := by
  obtain ⟨x0, setupRun, ready, memory⟩ := exec_setup x hp0 hn hp hAB hBC hAC hs
    (hw.of_le (by grind [addressBudget, layoutWordBound]))
  obtain ⟨y, tailRun, finalRegisters, result, frame⟩ := exec_ready x0 u v z hp0
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n) ready ha hb hc hu hv hz
    (by simpa only [memory] using hinU) (by simpa only [memory] using hinV)
    (by simpa only [memory] using hinZ) hmag hw
  exact ⟨y, (setupRun.seq tailRun).mono (by grind [cost]), finalRegisters, result,
    fun d hd => (frame d hd).trans (congrFun memory d)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
