/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism.Native
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for PPT RLWE Search-to-Decision

Provides polynomial-time native residue arithmetic on `List ℕ` polynomials, CRT slot evaluation,
negacyclic inverse evaluation, deterministic root search, ciphertext rerandomization, single-slot
hybrid shifts, batch re-encoding, and `ComputableInPolyTime` witnesses used by
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding` and
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`. This is original supporting
representation arithmetic; it makes no new hardness assumption or security claim.

## Main definitions

* `Cslib.Crypto.RLWE.rotMatrixResidues`, `Cslib.Crypto.RLWE.encodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.decodeRLWEBatchResidues`: native residue-matrix encoding and decoding for
  `encodeRLWEBatch`.
* `Cslib.Crypto.RLWE.crtEvalSlot`, `Cslib.Crypto.RLWE.negacyclicInvEvalResidues`,
  `Cslib.Crypto.RLWE.findNegacyclicRoot`: native CRT slot evaluation, inverse NTT, and
  primitive `2 * 2 ^ m`-th root search.
* `Cslib.Crypto.RLWE.rlweRerandomizeResidues`, `Cslib.Crypto.RLWE.rlweSlotShiftDetResidues`,
  `Cslib.Crypto.RLWE.rlweTrialTransformResidues`: native residue realizations of ciphertext
  rerandomization, single-slot hybrid shifts, and `rlweS2DTrial`.

## Main results

* `Cslib.Crypto.RLWE.natCast_crtEvalSlot`, `Cslib.Crypto.RLWE.negacyclicInvEvalResidues_eq`,
  `Cslib.Crypto.RLWE.findNegacyclicRoot_spec`: correctness of native CRT evaluation, inverse NTT
  (for any prime `q ≠ 2`), and primitive root search (for prime `q` with `2 * 2 ^ m ∣ q - 1`).
* `Cslib.Crypto.RLWE.rlweRerandomizeResidues_eq`, `Cslib.Crypto.RLWE.rlweSlotShiftDetResidues_eq`:
  exact residue bridges to `rlweRerandomize` and `rlweSlotShiftDet`.
* `Cslib.Crypto.RLWE.computableInPolyTime_rotMatrixResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_encodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_decodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_crtEvalSlot`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicInvEvalResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_findNegacyclicRoot`,
  `Cslib.Crypto.RLWE.computableInPolyTime_findGaloisK`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweRerandomizeResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweSlotShiftDetResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweTrialTransformResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_maxCountGuess`: polynomial-time Turing machine
  certificates (`realize_ppt`).
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod

/-- Native `d × d` negacyclic rotation matrix `rotMatrix a` modulo `q` as a list of `d` residue
rows of length `d`. -/
@[expose] def rotMatrixResidues (d q : ℕ) (a : List ℕ) : List (List ℕ) :=
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      if j ≤ i then a.getD (i - j) 0 % q
      else (q - a.getD (d + i - j) 0 % q) % q

/-- Re-encode `n_samp` polynomial mask/body residue lists into the canonical
`ModuleLWE.encodeSample` word format of `encodeRLWEBatch`. -/
@[expose] def encodeRLWEBatchResidues (d q : ℕ) (aRes bRes : List (List ℕ)) : List Bool :=
  (encProd encBits (encList encNat))
    (encList (encList encNat) (aRes.map (rotMatrixResidues d q)).flatten, bRes.flatten)

/-- Decode an `encodeRLWEBatch` word into the `n_samp` mask residue lists and `n_samp` body
residue lists of degree `d`. -/
@[expose] def decodeRLWEBatchResidues (n_samp d : ℕ) (word : List Bool) :
    List (List ℕ) × List (List ℕ) :=
  let decoded := ModuleLWE.sampleDecoder.decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode decoded.1
  ((ModuleLWE.entryResidues n_samp 1 d rows).map (fun l => l.headD []),
    ModuleLWE.chunkResidues n_samp d decoded.2)

/-- `rotMatrixResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rotMatrixResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => rotMatrixResidues (d x) (q x) (a x)) enc encPolyVecResidues := by
  realize_ppt [rotMatrixResidues]

/-- `encodeRLWEBatchResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => encodeRLWEBatchResidues (d x) (q x) (aRes x) (bRes x))
      enc encBits := by
  realize_ppt [encodeRLWEBatchResidues]

/-- `decodeRLWEBatchResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {n_samp d : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => decodeRLWEBatchResidues (n_samp x) (d x) (word x))
      enc (encProd encPolyVecResidues encPolyVecResidues) := by
  realize_ppt [decodeRLWEBatchResidues]

private def scalarMulResidues (q c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => c * x % q

private theorem scalarMulResidues_polyResidues {d q : ℕ} (c : ZMod q) (a : Fin d → ZMod q) :
    scalarMulResidues q c.val (polyResidues a) = polyResidues (c • a) := by
  apply List.ext_getElem (by simp [scalarMulResidues, polyResidues]) fun i hi _ => ?_
  simp [scalarMulResidues, polyResidues, ZMod.val_mul]

/-- CRT slot evaluation of a degree-`< d` polynomial `a` at root `ζ` and slot `j` modulo `q`. -/
def crtEvalSlot (d q ζ j : ℕ) (a : List ℕ) : ℕ :=
  ((List.range d).map fun i => a.getD i 0 * powMod q ζ ((2 * j + 1) * i)).sum % q

/-- `crtEvalSlot` evaluates `negacyclicCRTEquiv ζ hprim a j` when `a` is encoded as
`polyResidues a.coeffs`. -/
theorem natCast_crtEvalSlot {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (j : Fin (2 ^ m)) :
    ((crtEvalSlot (2 ^ m) q ζ.val j.val (polyResidues a.coeffs) : ℕ) : ZMod q) =
      negacyclicCRTEquiv ζ hprim a j := by
  rw [crtEvalSlot, ZMod.natCast_mod, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
    negacyclicCRTEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polyResidues, List.getD_ofFn, Nat.cast_mul, ZMod.natCast_zmod_val,
    natCast_powMod (Fact.out : q.Prime).ne_zero, ← pow_mul]

/-- `crtEvalSlot` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_crtEvalSlot {α : Type} {enc : α ↪ List Bool}
    {d q ζ j : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => crtEvalSlot (d x) (q x) (ζ x) (j x) (a x)) enc encNat := by
  realize_ppt [crtEvalSlot]

/-- Inverse CRT transformation `negacyclicInvEval` on residue lists of length `d` modulo prime
`q ≠ 2`. -/
def negacyclicInvEvalResidues (d q ζ : ℕ) (y : List ℕ) : List ℕ :=
  let invD := powMod q d (q - 2)
  let invZ := powMod q ζ (q - 2)
  let zSq := ζ * ζ % q
  (List.range d).map fun i =>
    let negI := if i = 0 then 0 else d - i
    let dftVal := ((List.range d).map fun j => y.getD j 0 * powMod q zSq (j * negI)).sum % q
    (invD * powMod q invZ i % q * dftVal) % q

/-- For every prime `q ≠ 2` and every `ζ : ZMod q`, `negacyclicInvEvalResidues` agrees with
`polyResidues (negacyclicInvEval ζ y).coeffs`. -/
theorem negacyclicInvEvalResidues_eq {m q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (ζ : ZMod q)
    (y : Fin (2 ^ m) → ZMod q) :
    negacyclicInvEvalResidues (2 ^ m) q ζ.val (List.ofFn fun j => (y j).val) =
      polyResidues (negacyclicInvEval ζ y).coeffs := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hd_ne : ((2 ^ m : ℕ) : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_pow] using pow_ne_zero m (show ((2 : ℕ) : ZMod q) ≠ 0 by
      rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two])
  have hinvD : (powMod q (2 ^ m) (q - 2) : ZMod q) = ((2 ^ m : ℕ) : ZMod q)⁻¹ := by
    rw [natCast_powMod hq, ← ZMod.natCast_zmod_val ((2 ^ m : ℕ) : ZMod q), ← natCast_powMod hq,
      powMod_sub_two_zmod _ hd_ne, ZMod.natCast_zmod_val]
  have hinvZ : ζ ^ (q - 2) = ζ⁻¹ := by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · have := (Fact.out : q.Prime).two_le
      simp [zero_pow (by omega : q - 2 ≠ 0)]
    · simpa only [natCast_powMod hq, ZMod.natCast_zmod_val] using powMod_sub_two_zmod ζ hζ0
  rw [negacyclicInvEvalResidues, polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have hneg : (-i).val = if i.val = 0 then 0 else 2 ^ m - i.val := by
    rw [Fin.val_neg]
    split_ifs <;> simp_all
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
  congr 1
  simp only [negacyclicInvEval, Negacyclic.coeffs_ofCoeffs, Nat.cast_mul, ZMod.natCast_mod, hinvD,
    natCast_powMod hq, hinvZ, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, dft,
    List.getD_ofFn, ZMod.natCast_zmod_val, ← hneg, ← sq, Nat.cast_pow, Nat.cast_ofNat]

/-- `negacyclicInvEvalResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicInvEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ : α → ℕ} {y : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicInvEvalResidues (d x) (q x) (ζ x) (y x))
      enc (encList encNat) := by
  realize_ppt [negacyclicInvEvalResidues]

/-- Deterministically find the smallest `x < q` satisfying `powMod q x d = q - 1` (defaulting to
`0` if none exists). When `d = 2 ^ m`, `q` is prime, and `2 * d ∣ q - 1`, this returns the smallest
primitive `(2 * d)`-th root of unity in `ZMod q` (`findNegacyclicRoot_spec`). -/
@[expose] def findNegacyclicRoot (d q : ℕ) : ℕ :=
  ((List.range q).filter fun x => decide (powMod q x d = q - 1)).headD 0

/-- For prime `q` with `2 * 2 ^ m ∣ q - 1`, `findNegacyclicRoot (2 ^ m) q` is `< q` and casts to a
primitive `(2 * 2 ^ m)`-th root of unity in `ZMod q`. -/
theorem findNegacyclicRoot_spec {m q : ℕ} [Fact q.Prime] (hsplit : 2 * 2 ^ m ∣ q - 1) :
    findNegacyclicRoot (2 ^ m) q < q ∧
      IsPrimitiveRoot ((findNegacyclicRoot (2 ^ m) q : ℕ) : ZMod q) (2 * 2 ^ m) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hcast : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub (Fact.out : q.Prime).one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hqne2 : q ≠ 2 := by
    rintro rfl
    exact absurd (Nat.le_of_dvd Nat.one_pos hsplit) (by linarith [@Nat.one_le_two_pow m])
  obtain ⟨ζ, _, hζpow⟩ := exists_negacyclic_root (m := m) (q := q) hsplit
  let l := (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1)
  have hζ_mem : ζ.val ∈ l := by
    simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨ZMod.val_lt ζ, ?_⟩
    have hlt : powMod q ζ.val (2 ^ m) < q := by
      rw [powMod_of_ne_zero hq]
      exact Nat.mod_lt _ (NeZero.pos q)
    simpa only [ZMod.val_natCast_of_lt hlt,
      ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos q) one_pos)] using congrArg ZMod.val
      (show ((powMod q ζ.val (2 ^ m) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) by
        rw [natCast_powMod hq, ZMod.natCast_zmod_val, hζpow, hcast])
  have hhead_mem : findNegacyclicRoot (2 ^ m) q ∈ l := by
    cases hl : l with
    | nil => exact absurd (hl ▸ hζ_mem) List.not_mem_nil
    | cons a as => simp [findNegacyclicRoot, show (List.range q).filter _ = l from rfl, hl]
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhead_mem
  refine ⟨hhead_mem.1, negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one hqne2 ?_⟩
  rw [← natCast_powMod hq, hhead_mem.2, hcast]

/-- `findNegacyclicRoot` is computable in polynomial time with unary inputs `d` and `q`. -/
@[fun_prop]
theorem computableInPolyTime_findNegacyclicRoot {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => findNegacyclicRoot (d x) (q x)) enc encNat := by
  realize_ppt [findNegacyclicRoot]

/-- `findGaloisK` is computable in polynomial time with unary inputs `d`, `i`, `j`. -/
@[fun_prop]
theorem computableInPolyTime_findGaloisK {α : Type} {enc : α ↪ List Bool}
    {d i j : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => findGaloisK (d x) (i x) (j x)) enc encUnary := by
  realize_ppt [findGaloisK]

/-- Native residue-list computation of `rlweRerandomize`. -/
def rlweRerandomizeResidues (d q : ℕ) (s' a b : List ℕ) : List ℕ × List ℕ :=
  (a.map (· % q), addResidues q b (negacyclicMulResidues d q a s'))

/-- `rlweRerandomizeResidues` matches `rlweRerandomize s' ct` under `polyResidues`. -/
theorem rlweRerandomizeResidues_eq {d q : ℕ} [NeZero q]
    (s' : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    rlweRerandomizeResidues d q (polyResidues s'.coeffs)
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweRerandomize s' ct).mask.coeffs,
        polyResidues (rlweRerandomize s' ct).body.coeffs) := by
  rw [rlweRerandomizeResidues]
  refine Prod.ext (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
    simp [rlweRerandomize, polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _)]) ?_
  rw [show negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s'.coeffs) =
      polyResidues (ct.mask * s').coeffs by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) ct.mask.coeffs s'.coeffs,
    addResidues_polyResidues]
  rfl

/-- `rlweRerandomizeResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweRerandomizeResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s' a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s' enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => rlweRerandomizeResidues (d x) (q x) (s' x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  realize_ppt [rlweRerandomizeResidues]

/-- Native residue-list computation of `rlweSlotShiftDet`. -/
def rlweSlotShiftDetResidues (d q ζ i₀ g r : ℕ) (u a b : List ℕ) : List ℕ × List ℕ :=
  let rVec := (List.range d).map fun j => if j = i₀ then r % q else 0
  let uVec := (List.range d).map fun j => if j < i₀ then u.getD j 0 % q else 0
  let rPoly := negacyclicInvEvalResidues d q ζ rVec
  let uPoly := negacyclicInvEvalResidues d q ζ uVec
  (addResidues q a rPoly,
    addResidues q (addResidues q b (scalarMulResidues q (g % q) rPoly)) uPoly)

/-- `rlweSlotShiftDetResidues` matches `rlweSlotShiftDet` under `polyResidues`. -/
theorem rlweSlotShiftDetResidues_eq {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) (g r : ZMod q)
    (u : Fin (2 ^ m) → ZMod q) (ct : Ciphertext (2 ^ m) q) :
    rlweSlotShiftDetResidues (2 ^ m) q ζ.val i₀.val g.val r.val
        (polyResidues u) (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
        polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    fin_cases ζ
    · exact hprim.ne_zero (by positivity) rfl
    · exact hprim.pow_ne_one_of_pos_of_lt one_ne_zero
        (by linarith [@Nat.one_le_two_pow m]) (pow_one 1)
  have hrVec : ((List.range (2 ^ m)).map fun j => if j = i₀.val then r.val % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (Pi.single (M := fun _ => ZMod q) i₀ r j).val := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    by_cases hij : j = i₀ <;> simp [hij, Fin.val_inj, Nat.mod_eq_of_lt (ZMod.val_lt r)]
  have huVec : ((List.range (2 ^ m)).map fun j =>
        if j < i₀.val then (polyResidues u).getD j 0 % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (if j.val < i₀.castSucc.val then u j else 0).val := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    by_cases h : j.val < i₀.val <;> simp [h, polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  simp only [rlweSlotShiftDetResidues, rlweSlotShiftDet, hrVec, huVec,
    negacyclicInvEvalResidues_eq hq2, ← negacyclicCRTEquiv_symm_apply ζ hprim,
    Nat.mod_eq_of_lt (ZMod.val_lt g), scalarMulResidues_polyResidues,
    ← Negacyclic.coeffs_smul, addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `rlweSlotShiftDetResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweSlotShiftDetResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ g r : α → ℕ} {u a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hg : ComputableInPolyTime g enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => rlweSlotShiftDetResidues (d x) (q x) (ζ x) (i₀ x) (g x) (r x) (u x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  realize_ppt [rlweSlotShiftDetResidues, scalarMulResidues]

/-- Deterministic batch transformation of an `n_samp`-sample residue batch `(aRes, bRes)` in
`rlweS2DTrial`, given sampled `s' : List ℕ` (len `d`), `r : List ℕ` (len `n_samp`), and
`u : List ℕ` (len `n_samp * d`). -/
@[expose] def rlweTrialTransformResidues (d q ζ i₀ k g : ℕ) (s' r u : List ℕ)
    (aRes bRes : List (List ℕ)) : List Bool :=
  let g' := (g + crtEvalSlot d q ζ i₀ s') % q
  let cts := (List.range aRes.length).map fun t =>
    let a₁ := galoisAutomorphResidues d q k (aRes.getD t [])
    let b₁ := galoisAutomorphResidues d q k (bRes.getD t [])
    let ab₂ := rlweRerandomizeResidues d q s' a₁ b₁
    let u_t := (u.drop (t * d)).take d
    rlweSlotShiftDetResidues d q ζ i₀ g' (r.getD t 0) u_t ab₂.1 ab₂.2
  encodeRLWEBatchResidues d q (cts.map Prod.fst) (cts.map Prod.snd)

/-- `rlweTrialTransformResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweTrialTransformResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ k g : α → ℕ} {s' r u : α → List ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hr : ComputableInPolyTime r enc (encList encNat))
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rlweTrialTransformResidues (d x) (q x) (ζ x) (i₀ x) (k x) (g x)
        (s' x) (r x) (u x) (aRes x) (bRes x))
      enc encBits := by
  realize_ppt [rlweTrialTransformResidues]

/-- `maxCountGuess` is computable in polynomial time with unary modulus `q` and unary count list
`counts`. -/
@[fun_prop]
theorem computableInPolyTime_maxCountGuess {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {counts : α → List ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (hcounts : ComputableInPolyTime counts enc (encList encUnary)) :
    ComputableInPolyTime (fun x => maxCountGuess (q x) (counts x)) enc encUnary := by
  realize_ppt [maxCountGuess]

end Cslib.Crypto.RLWE
