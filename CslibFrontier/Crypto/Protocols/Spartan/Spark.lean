/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Crypto.Protocols.LogUp
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sparse Matrix `Spark` Encoding and Offline Memory Checking IOP

This module formalizes the algebraic **Spark** sparse multilinear polynomial encoding and
evaluation interactive oracle proof (motivated by Setty ([Setty2020], CRYPTO 2020); original
formalization, not a primary-source checked `register_result` theorem — see `#13571`):

1. **Read-only offline memory checking (`MemTrace`, `honestMemTrace`, `memTrace_val_eq_of_valid`)**:
   a read trace over a table `T : ι → V` satisfies the multiset invariant
   `Init + WS = RS + Audit` (`MemTrace.Valid`). Honest timestamping satisfies `Valid` over any
   semiring (`honestMemTrace_valid`). Conversely, over any ring `F` with
   `ringChar F = 0 ∨ Fintype.card J < ringChar F`, `MemTrace.Valid` forces every claimed read to
   agree with `T` (`memTrace_val_eq_of_valid`), with no range check on timestamps; the bound
   `Fintype.card J < ringChar F` is sharp (witnessed by a wrap-around cycle over `ZMod 3`).
2. **Fingerprinted grand-product multiset check (`tripleFingerprint`, `tripleGrandProd`,
   `toOuterMeasure_tripleGrandProd_eq_le`, `toOuterMeasure_memCheck_le`)**:
   compressing `(addr, val, ts)` triples with `a + τ * v + τ ^ 2 * t` and evaluating the
   `γ`-shifted grand product (`LogUp.grandProdPoly`) catches any distinct pair of multisets
   `M₁ ≠ M₂` except with probability at most `2 * max M₁.card M₂.card / |F|` (linear in the
   multiset size, via `LogUp.grandProdPoly_eq_iff` over `F[X]` and bivariate Schwartz–Zippel).
3. **Sparse multilinear matrix evaluation (`SparseMatrix`, `SparseMatrix.evalMLE_eq_sum`)**:
   for a sparse `2^s × 2^s` matrix with `2^k` stored entries `(row, col, val)`, the dense
   multilinear extension `M̃(r_x, r_y)` equals the `k`-variate sum
   `∑_{j ∈ {0,1}^k} val j * eq(r_x, row j) * eq(r_y, col j)`.
4. **3-stage Spark public-coin IOP (`sparkVerifier`, `sparkIOP`, `sparkIOP_complete`,
   `sparkIOP_rbrSound`, `sparkIOP_sound`, `sparkIOP_sound_le`)**:
   Stage 1 receives the lookup tables `(evalRow, evalCol)` and memory-checking timestamps and
   checks both fingerprinted grand products at a single random `(τ, γ) ∈ F^2` (error
   `2 * (2^s + 2^k) / |F|`); Stage 2 runs `k` rounds of degree-3 `Sumcheck.bundleRounds` on
   `val̃ * Ẽ_row * Ẽ_col` (error `3 * k / |F|`); Stage 3 checks the final multilinear product
   evaluation (error `0`). Total soundness error is `(2 * (2 ^ s + 2 ^ k) + 3 * k) / |F|` for
   every plain-model prover strategy whenever `2 ^ k < ringChar F`.

## Scope and model boundary

* This module is an original formalization of the Spark algebraic reduction motivated by
  [Setty2020] (the conference PDF was not audited locally; no theorem/page locators are claimed).
* In `sparkIOP`, the prover sends `(evalRow, evalCol)` and the memory-checking timestamp tables in
  full in Stage 1 (`OracleSpec.empty`), and the verifier checks the fingerprinted grand products
  and final multilinear extensions directly. Replacing direct Stage-1 tables with committed
  multilinear polynomials (`PolyCommitScheme`), reducing grand products via a layered
  product-check sumcheck, integrating affine public inputs and sparse Spark into the full Spartan
  R1CS IOP, extraction / knowledge soundness, zero-knowledge blinding, Fiat–Shamir compilation, and
  asymptotic prover/verifier runtime certificates remain open (`#13571`, `#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.MemEntry`, `.MemTrace`, `.initMultiset`, `.auditMultiset`,
  `.readMultiset`, `.writeMultiset`, `.MemTrace.Valid`, `.honestMemTrace`: read-only offline
  memory checking.
* `Cslib.Crypto.Protocols.Spartan.tripleFingerprint`, `.tripleGrandProd`, `.memCheckLHS`,
  `.memCheckRHS`, `.addrEncBits`: fingerprinted grand-product check and hypercube address
  embedding.
* `Cslib.Crypto.Protocols.Spartan.SparseMatrix`, `.SparseMatrix.toDense`,
  `.SparseMatrix.evalMLE`: sparse `2^s × 2^s` matrix representation with `2^k` entries.
* `Cslib.Crypto.Protocols.Spartan.SparkStatement`, `.SparkStatement.Holds`, `.SparkMemMsg`,
  `.sparkMemSpec`, `.sparkSumcheckSpec`, `.sparkSpec`, `.sparkVerifier`, `.sparkIOP`,
  `.sparkRbrError`: the 3-stage Spark sparse multilinear evaluation IOP.

## Main results

* `honestMemTrace_valid`, `memTrace_val_eq_of_valid`: exact completeness and characteristic-bounded
  soundness of offline read-only memory checking.
* `toOuterMeasure_tripleGrandProd_eq_le`, `toOuterMeasure_memCheck_le`: tight linear-degree
  bivariate soundness of fingerprinted multiset grand-product checks.
* `SparseMatrix.evalMLE_eq_sum`: sparse-to-dense multilinear evaluation identity.
* `sparkIOP_complete`, `sparkIOP_rbrSound`, `sum_sparkRbrError`, `sparkIOP_sound`,
  `sparkIOP_sound_le`: exact completeness, round-by-round soundness, and
  `(2 * (2 ^ s + 2 ^ k) + 3 * k) / |F|` total soundness of `sparkIOP`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols.LogUp Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Read-Only Offline Memory Checking -/

section OfflineMemoryChecking

/-- A memory-checking record `(addr, val, ts)` appearing in `Init`, `Audit`, `RS`, or `WS`. -/
@[ext]
structure MemEntry (ι V F : Type*) where
  /-- Memory cell address. -/
  addr : ι
  /-- Value stored or read at `addr`. -/
  val : V
  /-- Timestamp of the memory access. -/
  ts : F
  deriving DecidableEq

/-- A read-only offline memory-checking trace for `J`-indexed reads from a table indexed by `ι`
with values in `V` and timestamps in `F`. -/
structure MemTrace (ι J V F : Type*) where
  /-- Address queried by each read `j`. -/
  addr : J → ι
  /-- Claimed table value returned by read `j`. -/
  val : J → V
  /-- Timestamp read at step `j` (the write timestamp is `readTS j + 1`). -/
  readTS : J → F
  /-- Final audit timestamp for each memory cell `a`. -/
  finalTS : ι → F

/-- Initial memory multiset `Init = {⟨a, T a, 0⟩ | a : ι}`. -/
@[expose] def initMultiset {ι V F : Type*} [Fintype ι] [Zero F] (T : ι → V) :
    Multiset (MemEntry ι V F) :=
  Finset.univ.val.map fun a => ⟨a, T a, 0⟩

/-- Final audit multiset `Audit = {⟨a, T a, finalTS a⟩ | a : ι}`. -/
@[expose] def auditMultiset {ι J V F : Type*} [Fintype ι] (T : ι → V) (tr : MemTrace ι J V F) :
    Multiset (MemEntry ι V F) :=
  Finset.univ.val.map fun a => ⟨a, T a, tr.finalTS a⟩

/-- Read multiset `RS = {⟨addr j, val j, readTS j⟩ | j : J}`. -/
@[expose] def readMultiset {ι J V F : Type*} [Fintype J] (tr : MemTrace ι J V F) :
    Multiset (MemEntry ι V F) :=
  Finset.univ.val.map fun j => ⟨tr.addr j, tr.val j, tr.readTS j⟩

/-- Write multiset `WS = {⟨addr j, val j, readTS j + 1⟩ | j : J}`. -/
@[expose] def writeMultiset {ι J V F : Type*} [Fintype J] [Add F] [One F] (tr : MemTrace ι J V F) :
    Multiset (MemEntry ι V F) :=
  Finset.univ.val.map fun j => ⟨tr.addr j, tr.val j, tr.readTS j + 1⟩

/-- Offline memory-checking multiset invariant `Init + WS = RS + Audit`. -/
@[expose] def MemTrace.Valid {ι J V F : Type*} [Fintype ι] [Fintype J] [Add F] [Zero F] [One F]
    (tr : MemTrace ι J V F) (T : ι → V) : Prop :=
  initMultiset T + writeMultiset tr = readMultiset tr + auditMultiset T tr

/-- Honest read-only memory trace for table `T` and address sequence `addr`: timestamps count
earlier reads of the same address under `Fintype.equivFin J`. -/
@[expose] noncomputable def honestMemTrace {ι J V F : Type*} [Fintype J] [DecidableEq ι]
    [NatCast F] (T : ι → V) (addr : J → ι) : MemTrace ι J V F where
  addr := addr
  val j := T (addr j)
  readTS j := ((Finset.univ.filter fun j' : J =>
    addr j' = addr j ∧ Fintype.equivFin J j' < Fintype.equivFin J j).card : F)
  finalTS a := ((Finset.univ.filter fun j : J => addr j = a).card : F)

/-- Offline memory-checking completeness: `honestMemTrace` satisfies `MemTrace.Valid` over
every semiring `F`. -/
theorem honestMemTrace_valid {ι J V F : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    [Semiring F] (T : ι → V) (addr : J → ι) :
    (honestMemTrace (F := F) T addr).Valid T := by
  classical
  let e := Fintype.equivFin J
  let mk (a : ι) (t : F) : MemEntry ι V F := ⟨a, T a, t⟩
  let tsB (S : Finset J) (j : J) : F :=
    ((S.filter fun j' => addr j' = addr j ∧ e j' < e j).card : F)
  let tsT (S : Finset J) (a : ι) : F := ((S.filter fun j => addr j = a).card : F)
  let R (S : Finset J) := S.val.map fun j => mk (addr j) (tsB S j)
  let W (S : Finset J) := S.val.map fun j => mk (addr j) (tsB S j + 1)
  let A (S : Finset J) := Finset.univ.val.map fun a => mk a (tsT S a)
  suffices h : ∀ n (S : Finset J), S.card = n → initMultiset T + W S = R S + A S by
    simpa [MemTrace.Valid, honestMemTrace, readMultiset, writeMultiset, auditMultiset, mk, R, W, A,
      tsB, tsT] using h (Fintype.card J) Finset.univ Finset.card_univ
  intro n
  induction n with
  | zero => exact fun S hS => by simp [Finset.card_eq_zero.mp hS, initMultiset, mk, R, W, A, tsT]
  | succ n ih =>
    intro S hS
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S e (Finset.card_pos.mp (by omega))
    let S' := S.erase j₀
    let a₀ := addr j₀
    have htsB_old (j : J) (hj : j ∈ S') : tsB S j = tsB S' j := by
      have hnot : j₀ ∉ S.filter fun j' => addr j' = addr j ∧ e j' < e j := by
        simp [not_lt.mpr (hmax j (Finset.mem_of_mem_erase hj))]
      simp only [tsB, S', Finset.filter_erase, Finset.erase_eq_of_notMem hnot]
    have htsB_max : tsB S j₀ = tsT S' a₀ := by
      refine congrArg Nat.cast (congrArg Finset.card (Finset.ext fun j' => ?_))
      simp only [Finset.mem_filter, S', Finset.mem_erase, a₀]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun heq => (heq ▸ h3).ne rfl, h1⟩, h2⟩,
        fun ⟨⟨hne, h1⟩, h2⟩ => ⟨h1, h2, lt_of_le_of_ne (hmax j' h1) (e.injective.ne hne)⟩⟩
    have htsT_self : tsT S a₀ = tsT S' a₀ + 1 := by
      have hmem : j₀ ∈ S.filter (addr · = a₀) := Finset.mem_filter.mpr ⟨hj₀, rfl⟩
      simp only [tsT, S', Finset.filter_erase, ← Finset.card_erase_add_one hmem, Nat.cast_add,
        Nat.cast_one]
    have htsT_ne (a : ι) (ha : a ≠ a₀) : tsT S a = tsT S' a := by
      have hnot : j₀ ∉ S.filter (addr · = a) := by simp [a₀, Ne.symm ha]
      simp only [tsT, S', Finset.filter_erase, Finset.erase_eq_of_notMem hnot]
    have hAudit : A S + {mk a₀ (tsT S' a₀)} = A S' + {mk a₀ (tsT S' a₀ + 1)} := by
      have hrest : (Finset.univ.val.erase a₀).map (fun a => mk a (tsT S a)) =
          (Finset.univ.val.erase a₀).map (fun a => mk a (tsT S' a)) :=
        Multiset.map_congr rfl fun a ha => by
          rw [htsT_ne a (Finset.mem_erase.mp (by rwa [← Finset.erase_val] at ha)).1]
      have hsplit := (Multiset.cons_erase (Finset.mem_univ a₀)).symm
      rw [show A S = _ from congrArg (Multiset.map _) hsplit,
        show A S' = _ from congrArg (Multiset.map _) hsplit]
      simp only [Multiset.map_cons, hrest, htsT_self]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_right_comm,
        add_comm ({mk a₀ (tsT S' a₀ + 1)} : Multiset _), add_right_comm]
    have hmap (f : F → F) : S.val.map (fun j => mk (addr j) (f (tsB S j))) =
        mk a₀ (f (tsT S' a₀)) ::ₘ S'.val.map (fun j => mk (addr j) (f (tsB S' j))) := by
      have hSval : S.val = j₀ ::ₘ S'.val := (Multiset.cons_erase hj₀).symm
      simp only [hSval, Multiset.map_cons, htsB_max, a₀]
      exact congrArg _ (Multiset.map_congr rfl fun j hj => by rw [htsB_old j hj])
    have hih := ih S' ((Finset.card_erase_of_mem hj₀).trans (hS ▸ rfl))
    rw [show W S = _ from hmap (· + 1), show R S = _ from hmap id, Multiset.add_cons,
      Multiset.cons_add, hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    calc {mk a₀ (tsT S' a₀ + 1)} + (R S' + A S')
        = R S' + (A S' + {mk a₀ (tsT S' a₀ + 1)}) := by ac_rfl
      _ = R S' + (A S + {mk a₀ (tsT S' a₀)}) := by rw [← hAudit]
      _ = {mk a₀ (tsT S' a₀)} + (R S' + A S) := by ac_rfl

private lemma natCast_inj_of_lt_ringChar {F : Type*} [Ring F] {m n : ℕ}
    (hchar : ringChar F = 0 ∨ m < ringChar F ∧ n < ringChar F)
    (heq : (m : F) = (n : F)) : m = n := by
  rcases hchar with h0 | ⟨hm, hn⟩
  · have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    exact Nat.cast_injective heq
  · wlog hle : m ≤ n generalizing m n
    · exact (this heq.symm hn hm (by omega)).symm
    have hsub : ((n - m : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, heq, sub_self]
    have hdvd : ringChar F ∣ n - m := (ringChar.spec F (n - m)).mp hsub
    have hzero : n - m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- Offline memory-checking soundness: over any ring `F` whose characteristic is `0` or
strictly larger than `Fintype.card J`, any trace satisfying `Init + WS = RS + Audit` returns the
true table value `T (tr.addr j)` on every read `j`, with no range check on timestamps. -/
theorem memTrace_val_eq_of_valid {ι J V F : Type*} [Fintype ι] [Fintype J] [Ring F]
    (hchar : ringChar F = 0 ∨ Fintype.card J < ringChar F) {T : ι → V} {tr : MemTrace ι J V F}
    (hvalid : tr.Valid T) (j₀ : J) :
    tr.val j₀ = T (tr.addr j₀) := by
  classical
  by_contra hne
  let a := tr.addr j₀
  let v := tr.val j₀
  let S : Finset F :=
    (Finset.univ.filter fun j : J => tr.addr j = a ∧ tr.val j = v).image tr.readTS
  have hstep : ∀ t ∈ S, t - 1 ∈ S := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_, hja, hjv⟩ := Finset.mem_filter.mp hj
    have hmem : MemEntry.mk a v (tr.readTS j) ∈ initMultiset T + writeMultiset tr := by
      rw [hvalid]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr
        ⟨j, Finset.mem_univ j, by simp [hja, hjv]⟩))
    rcases Multiset.mem_add.mp hmem with hinit | hwrite
    · obtain ⟨a', _, ha'⟩ := Multiset.mem_map.mp hinit
      rcases MemEntry.mk.inj ha' with ⟨haEq, hvEq, _⟩
      exact absurd (hvEq.symm.trans (congrArg T haEq)) hne
    · obtain ⟨j', _, hj'⟩ := Multiset.mem_map.mp hwrite
      rcases MemEntry.mk.inj hj' with ⟨haEq, hvEq, htsEq⟩
      exact Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', haEq, hvEq⟩,
        eq_sub_of_add_eq htsEq⟩
  have hiter : ∀ n : ℕ, tr.readTS j₀ - (n : F) ∈ S := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl, rfl⟩, rfl⟩
    | succ n ih =>
      rw [Nat.cast_succ, sub_add_eq_sub_sub]
      exact hstep _ ih
  have hScard : S.card ≤ Fintype.card J :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  rcases hchar with h0 | hlt
  · have hinj : Function.Injective (fun k : Fin (S.card + 1) => tr.readTS j₀ - (k.val : F)) :=
      fun _ _ h => Fin.ext (natCast_inj_of_lt_ringChar (Or.inl h0) (sub_right_inj.mp h))
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (S.card + 1))))
      (fun k => tr.readTS j₀ - (k.val : F)) (fun k _ => hiter k.val) (fun _ _ _ _ h => hinj h)
    simp at hle
  · have hinj : Function.Injective (fun k : Fin (ringChar F) => tr.readTS j₀ - (k.val : F)) :=
      fun k₁ k₂ h =>
        Fin.ext (natCast_inj_of_lt_ringChar (Or.inr ⟨k₁.isLt, k₂.isLt⟩) (sub_right_inj.mp h))
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (ringChar F))))
      (fun k => tr.readTS j₀ - (k.val : F)) (fun k _ => hiter k.val) (fun _ _ _ _ h => hinj h)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega

end OfflineMemoryChecking

/-! ### Section 2: Fingerprinted Grand-Product Multiset Check -/

section FingerprintedGrandProduct

/-- Quadratic Reed–Solomon fingerprint `e.addr + τ * e.val + τ^2 * e.ts` of a `MemEntry`. -/
@[expose] def tripleFingerprint {F : Type*} [Semiring F] (τ : F) (e : MemEntry F F F) : F :=
  e.addr + τ * e.val + τ ^ 2 * e.ts

/-- Shifted grand product `∏_{e ∈ M} (γ + tripleFingerprint τ e)` over a multiset of entries. -/
@[expose] def tripleGrandProd {F : Type*} [CommSemiring F] (M : Multiset (MemEntry F F F))
    (τ γ : F) : F :=
  (M.map fun e => γ + tripleFingerprint τ e).prod

private noncomputable def triplePoly {F : Type*} [CommRing F] (e : MemEntry F F F) :
    MvPolynomial (Fin 2) F :=
  X 1 + C e.addr + C e.val * X 0 + C e.ts * X 0 ^ 2

private noncomputable def bivarGrandProd {F : Type*} [CommRing F] (L : List (MemEntry F F F)) :
    MvPolynomial (Fin 2) F :=
  (L.map triplePoly).prod

private lemma eval_bivarGrandProd {F : Type*} [CommRing F] (L : List (MemEntry F F F))
    (z : Fin 2 → F) :
    MvPolynomial.eval z (bivarGrandProd L) = tripleGrandProd (Multiset.ofList L) (z 0) (z 1) := by
  rw [bivarGrandProd, tripleGrandProd, Multiset.map_coe, Multiset.prod_coe,
    map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, triplePoly, tripleFingerprint, map_add, map_mul, map_pow,
    eval_X, eval_C]
  ring

private lemma totalDegree_bivarGrandProd_le {F : Type*} [CommRing F] (L : List (MemEntry F F F)) :
    (bivarGrandProd L).totalDegree ≤ 2 * L.length := by
  induction L with
  | nil => simp [bivarGrandProd]
  | cons e L ih =>
    have he : (triplePoly e).totalDegree ≤ 2 := by total_degree [triplePoly]
    simp only [bivarGrandProd, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    exact (totalDegree_mul _ _).trans (by omega)

private lemma bivarGrandProd_ne_of_ne {F : Type*} [CommRing F] [IsDomain F]
    {L₁ L₂ : List (MemEntry F F F)} (hne : Multiset.ofList L₁ ≠ Multiset.ofList L₂) :
    bivarGrandProd L₁ - bivarGrandProd L₂ ≠ 0 := by
  let enc : MemEntry F F F → Polynomial F := fun e =>
    Polynomial.C e.addr + Polynomial.C e.val * Polynomial.X + Polynomial.C e.ts * Polynomial.X ^ 2
  have henc_inj : Function.Injective enc := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h0 := congrArg (fun p : Polynomial F => p.coeff 0) h
    have h1 := congrArg (fun p : Polynomial F => p.coeff 1) h
    have h2 := congrArg (fun p : Polynomial F => p.coeff 2) h
    simp only [enc, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, ↓reduceIte, mul_zero, mul_one, add_zero,
      zero_add, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff] at h0 h1 h2
    exact MemEntry.ext h0 h1 h2
  let φ : MvPolynomial (Fin 2) F →+* Polynomial (Polynomial F) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C Polynomial.X, Polynomial.X]
  have hφ : ∀ L : List (MemEntry F F F), φ (bivarGrandProd L) = grandProdPoly (L.map enc) := by
    intro L
    rw [bivarGrandProd, grandProdPoly, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, φ, triplePoly, enc, map_add, map_mul, map_pow,
      eval₂Hom_X', eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
    ring
  intro hzero
  have heq := congrArg φ (sub_eq_zero.mp hzero)
  rw [hφ L₁, hφ L₂, grandProdPoly_eq_iff, ← Multiset.map_coe, ← Multiset.map_coe] at heq
  exact hne (Multiset.map_injective henc_inj heq)

/-- Fingerprinted grand-product soundness: distinct multisets `M₁ ≠ M₂` of field entries
collide under the random `(τ, γ)`-fingerprinted grand product with probability at most
`2 * max M₁.card M₂.card / |F|`. -/
theorem toOuterMeasure_tripleGrandProd_eq_le {F : Type} [Field F] [Fintype F]
    {M₁ M₂ : Multiset (MemEntry F F F)} (hne : M₁ ≠ M₂) :
    (ProbComp.eval (ProbComp.uniform (Fin 2 → F))).toOuterMeasure
        {z | tripleGrandProd M₁ (z 0) (z 1) = tripleGrandProd M₂ (z 0) (z 1)} ≤
      ((2 * max M₁.card M₂.card : ℕ) : ℝ≥0∞) / Fintype.card F := by
  induction M₁ using Quot.ind with | _ L₁ =>
  induction M₂ using Quot.ind with | _ L₂ =>
  change Multiset.ofList L₁ ≠ Multiset.ofList L₂ at hne
  have hset : {z : Fin 2 → F |
        tripleGrandProd (Multiset.ofList L₁) (z 0) (z 1) =
          tripleGrandProd (Multiset.ofList L₂) (z 0) (z 1)} =
      {z : Fin 2 → F | MvPolynomial.eval z (bivarGrandProd L₁ - bivarGrandProd L₂) = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, map_sub, sub_eq_zero, eval_bivarGrandProd]
  change (ProbComp.eval (ProbComp.uniform (Fin 2 → F))).toOuterMeasure
      {z : Fin 2 → F | tripleGrandProd (Multiset.ofList L₁) (z 0) (z 1) =
        tripleGrandProd (Multiset.ofList L₂) (z 0) (z 1)} ≤
    ((2 * max L₁.length L₂.length : ℕ) : ℝ≥0∞) / Fintype.card F
  rw [hset]
  have hdeg : (bivarGrandProd L₁ - bivarGrandProd L₂).totalDegree ≤
      2 * max L₁.length L₂.length := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_bivarGrandProd_le L₁).trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
    · exact (totalDegree_bivarGrandProd_le L₂).trans (Nat.mul_le_mul_left 2 (le_max_right _ _))
  exact Sumcheck.toOuterMeasure_eval_eq_zero_le (bivarGrandProd_ne_of_ne hne) hdeg

/-- Left-hand fingerprinted grand product (`Init + WS`) of a memory trace under `addrEnc`. -/
@[expose] def memCheckLHS {ι J F : Type*} [Fintype ι] [Fintype J] [CommRing F]
    (addrEnc : ι ↪ F) (T : ι → F) (tr : MemTrace ι J F F) (τ γ : F) : F :=
  tripleGrandProd
    ((initMultiset T + writeMultiset tr).map
      fun e : MemEntry ι F F => ⟨addrEnc e.addr, e.val, e.ts⟩) τ γ

/-- Right-hand fingerprinted grand product (`RS + Audit`) of a memory trace under `addrEnc`. -/
@[expose] def memCheckRHS {ι J F : Type*} [Fintype ι] [Fintype J] [CommRing F]
    (addrEnc : ι ↪ F) (T : ι → F) (tr : MemTrace ι J F F) (τ γ : F) : F :=
  tripleGrandProd
    ((readMultiset tr + auditMultiset T tr).map
      fun e : MemEntry ι F F => ⟨addrEnc e.addr, e.val, e.ts⟩) τ γ

/-- Combined offline memory-check soundness: over a finite field `F` with
`Fintype.card J < ringChar F` and any injective address encoding `addrEnc : ι ↪ F`, if a trace
disagrees with table `T` on any read `j`, then its fingerprinted grand-product check accepts with
probability at most `2 * (|ι| + |J|) / |F|`. -/
theorem toOuterMeasure_memCheck_le {ι J : Type*} {F : Type} [Fintype ι] [Fintype J] [Field F]
    [Fintype F] (hchar : Fintype.card J < ringChar F) (addrEnc : ι ↪ F)
    {T : ι → F} {tr : MemTrace ι J F F} (hbad : ∃ j, tr.val j ≠ T (tr.addr j)) :
    (ProbComp.eval (ProbComp.uniform (Fin 2 → F))).toOuterMeasure
        {z | memCheckLHS addrEnc T tr (z 0) (z 1) = memCheckRHS addrEnc T tr (z 0) (z 1)} ≤
      ((2 * (Fintype.card ι + Fintype.card J) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hne_raw : initMultiset T + writeMultiset tr ≠ readMultiset tr + auditMultiset T tr := by
    intro hvalid
    obtain ⟨j, hj⟩ := hbad
    exact hj (memTrace_val_eq_of_valid (Or.inr hchar) hvalid j)
  let f : MemEntry ι F F → MemEntry F F F := fun e => ⟨addrEnc e.addr, e.val, e.ts⟩
  have hinj : Function.Injective f := by
    intro ⟨a₁, v₁, t₁⟩ ⟨a₂, v₂, t₂⟩ h
    rcases MemEntry.mk.inj h with ⟨ha, hv, ht⟩
    exact MemEntry.ext (addrEnc.injective ha) hv ht
  have hne : (initMultiset T + writeMultiset tr).map f ≠
      (readMultiset tr + auditMultiset T tr).map f :=
    fun h => hne_raw (Multiset.map_injective hinj h)
  have hbound := toOuterMeasure_tripleGrandProd_eq_le hne
  have hcard1 : ((initMultiset T + writeMultiset tr).map f).card =
      Fintype.card ι + Fintype.card J := by
    simp [initMultiset, writeMultiset]
  have hcard2 : ((readMultiset tr + auditMultiset T tr).map f).card =
      Fintype.card J + Fintype.card ι := by
    simp [readMultiset, auditMultiset]
  rw [hcard1, hcard2, Nat.add_comm (Fintype.card J), max_self] at hbound
  exact hbound

/-- Canonical MSB-first embedding of `s`-bit hypercube addresses into a ring `F` whose
characteristic is `0` or at least `2 ^ s`. -/
def addrEncBits {s : ℕ} {F : Type*} [Ring F] (hs : ringChar F = 0 ∨ 2 ^ s ≤ ringChar F) :
    (Fin s → Bool) ↪ F where
  toFun a := (binaryValue (List.ofFn a) : F)
  inj' a b h := by
    have ha : binaryValue (List.ofFn a) < 2 ^ s := by
      simpa using binaryValue_lt_two_pow (List.ofFn a)
    have hb : binaryValue (List.ofFn b) < 2 ^ s := by
      simpa using binaryValue_lt_two_pow (List.ofFn b)
    have hnat : binaryValue (List.ofFn a) = binaryValue (List.ofFn b) :=
      natCast_inj_of_lt_ringChar (hs.imp id fun hp => ⟨lt_of_lt_of_le ha hp, lt_of_lt_of_le hb hp⟩)
        h
    exact List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) hnat)

/-- Application law for `addrEncBits`. -/
@[simp] theorem addrEncBits_apply {s : ℕ} {F : Type*} [Ring F]
    (hs : ringChar F = 0 ∨ 2 ^ s ≤ ringChar F) (a : Fin s → Bool) :
    addrEncBits hs a = (binaryValue (List.ofFn a) : F) := by
  rfl

end FingerprintedGrandProduct

/-! ### Section 3: Sparse Matrix Representation and Multilinear Evaluation Identity -/

section SparseMatrix

/-- A sparse `2^s × 2^s` matrix over `F` with `2^k` stored entries `(row j, col j, val j)`.
Repeated `(row, col)` pairs accumulate additively in `SparseMatrix.toDense`. -/
structure SparseMatrix (F : Type) (s k : ℕ) where
  /-- Row hypercube index of entry `j`. -/
  row : (Fin k → Bool) → (Fin s → Bool)
  /-- Column hypercube index of entry `j`. -/
  col : (Fin k → Bool) → (Fin s → Bool)
  /-- Field value of entry `j`. -/
  val : (Fin k → Bool) → F

/-- Dense `2^s × 2^s` matrix realized by a `SparseMatrix`. -/
@[expose] def SparseMatrix.toDense {F : Type} [AddCommMonoid F] {s k : ℕ}
    (M : SparseMatrix F s k) (x y : Fin s → Bool) : F :=
  ∑ j : Fin k → Bool, if M.row j = x ∧ M.col j = y then M.val j else 0

/-- Bivariate multilinear extension of `M.toDense` evaluated at `(rx, ry)`. -/
@[expose] noncomputable def SparseMatrix.evalMLE {F : Type} [CommRing F] {s k : ℕ}
    (M : SparseMatrix F s k) (rx ry : Fin s → F) : F :=
  MvPolynomial.eval ry
    (multilinearExtension fun y =>
      MvPolynomial.eval rx (multilinearExtension fun x => M.toDense x y))

/-- Sparse-to-dense Spark identity: the dense multilinear evaluation `M.evalMLE rx ry` equals
the `k`-variate sparse sum over the `2^k` stored entries of `M`. -/
theorem SparseMatrix.evalMLE_eq_sum {F : Type} [CommRing F] {s k : ℕ}
    (M : SparseMatrix F s k) (rx ry : Fin s → F) :
    M.evalMLE rx ry =
      ∑ j : Fin k → Bool,
        M.val j * MvPolynomial.eval (bitPoint (R := F) (M.row j)) (eqPoly rx) *
          MvPolynomial.eval (bitPoint (R := F) (M.col j)) (eqPoly ry) := by
  have hinner (y : Fin s → Bool) :
      MvPolynomial.eval rx (multilinearExtension fun x => M.toDense x y) =
        ∑ j : Fin k → Bool,
          if M.col j = y then
            M.val j * MvPolynomial.eval (bitPoint (R := F) (M.row j)) (eqPoly rx)
          else 0 := by
    rw [eval_multilinearExtension_eq_sum]
    simp only [eval_eqPoly_bitPoint, SparseMatrix.toDense, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hy : M.col j = y <;> simp [hy]
  rw [SparseMatrix.evalMLE, eval_multilinearExtension_eq_sum]
  simp only [eval_eqPoly_bitPoint, hinner, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

end SparseMatrix

/-! ### Section 4: The 3-Stage Spark Sparse Multilinear Evaluation IOP -/

section SparkIOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Public statement for sparse multilinear evaluation: `mat.evalMLE rx ry = claim`. -/
structure SparkStatement (F : Type) (s k : ℕ) where
  /-- Sparse `2^s × 2^s` matrix with `2^k` entries. -/
  mat : SparseMatrix F s k
  /-- Row evaluation point `r_x ∈ F^s`. -/
  rx : Fin s → F
  /-- Column evaluation point `r_y ∈ F^s`. -/
  ry : Fin s → F
  /-- Claimed evaluation value. -/
  claim : F

/-- Truth predicate of a `SparkStatement`: the dense multilinear extension equals `claim`. -/
@[expose] def SparkStatement.Holds {F : Type} [CommRing F] {s k : ℕ}
    (st : SparkStatement F s k) : Prop :=
  st.mat.evalMLE st.rx st.ry = st.claim

/-- Stage-1 prover message in `sparkIOP`: claimed row/column `eqPoly` lookup values and offline
memory-checking timestamps. -/
structure SparkMemMsg (F : Type) (s k : ℕ) where
  /-- Claimed values `evalRow j = eq(r_x, row j)`. -/
  evalRow : (Fin k → Bool) → F
  /-- Claimed values `evalCol j = eq(r_y, col j)`. -/
  evalCol : (Fin k → Bool) → F
  /-- Read timestamps for the row memory check. -/
  readTSRow : (Fin k → Bool) → F
  /-- Final audit timestamps for the row memory check. -/
  finalTSRow : (Fin s → Bool) → F
  /-- Read timestamps for the column memory check. -/
  readTSCol : (Fin k → Bool) → F
  /-- Final audit timestamps for the column memory check. -/
  finalTSCol : (Fin s → Bool) → F

/-- Extract the row `MemTrace` from a `SparkMemMsg`. -/
@[expose] def SparkMemMsg.rowTrace {F : Type} {s k : ℕ} (msg : SparkMemMsg F s k)
    (mat : SparseMatrix F s k) : MemTrace (Fin s → Bool) (Fin k → Bool) F F where
  addr := mat.row
  val := msg.evalRow
  readTS := msg.readTSRow
  finalTS := msg.finalTSRow

/-- Extract the column `MemTrace` from a `SparkMemMsg`. -/
@[expose] def SparkMemMsg.colTrace {F : Type} {s k : ℕ} (msg : SparkMemMsg F s k)
    (mat : SparseMatrix F s k) : MemTrace (Fin s → Bool) (Fin k → Bool) F F where
  addr := mat.col
  val := msg.evalCol
  readTS := msg.readTSCol
  finalTS := msg.finalTSCol

private structure SparkSumParam (F : Type) (s k : ℕ) where
  mat : SparseMatrix F s k
  evalRow : (Fin k → Bool) → F
  evalCol : (Fin k → Bool) → F

private abbrev SparkSumStart (F : Type) (s k : ℕ) : Type :=
  Σ _ : SparkSumParam F s k, Sumcheck.Claim F 0

private abbrev SparkSumEnd (F : Type) (s k : ℕ) : Type :=
  Σ _ : SparkSumParam F s k, Sumcheck.Claim F k

private noncomputable def sparkPoly {F : Type} [CommRing F] {s k : ℕ}
    (p : SparkSumParam F s k) : MvPolynomial (Fin k) F :=
  multilinearExtension p.mat.val * multilinearExtension p.evalRow * multilinearExtension p.evalCol

private lemma degreeOf_sparkPoly_le {F : Type} [CommRing F] {s k : ℕ}
    (p : SparkSumParam F s k) (i : Fin k) :
    (sparkPoly p).degreeOf i ≤ 3 := by
  have h1 := degreeOf_multilinearExtension_le_one p.mat.val i
  have h2 := degreeOf_multilinearExtension_le_one p.evalRow i
  have h3 := degreeOf_multilinearExtension_le_one p.evalCol i
  have h12 : (multilinearExtension p.mat.val * multilinearExtension p.evalRow).degreeOf i ≤ 2 :=
    (degreeOf_mul_le i _ _).trans (by omega)
  exact (degreeOf_mul_le i _ _).trans (by omega)

private lemma partialSum_sparkPoly_zero {F : Type} [Field F] {s k : ℕ}
    (p : SparkSumParam F s k) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (sparkPoly p) r0 =
      ∑ j : Fin k → Bool, p.mat.val j * p.evalRow j * p.evalCol j := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sparkPoly, map_mul, eval_multilinearExtension]

private def sparkSumStartLang : Set (SparkSumStart F s k) :=
  {x | x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) 0)}

/-- Round specification for Stage 1: prover sends `SparkMemMsg`, verifier samples `(τ, γ) : F^2`. -/
abbrev sparkMemSpec (F : Type) (s k : ℕ) : Spec :=
  [.prover (SparkMemMsg F s k) (OracleInterface.full (SparkMemMsg F s k)), .verifier (Fin 2 → F)]

/-- Round specification for Stage 2: `k` rounds of degree-3 sumcheck. -/
abbrev sparkSumcheckSpec (F : Type) [Semiring F] (k : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec F) k

private noncomputable def eqTable {F : Type} [CommRing F] {s : ℕ}
    (r : Fin s → F) (a : Fin s → Bool) : F :=
  MvPolynomial.eval (bitPoint (R := F) a) (eqPoly r)

private noncomputable abbrev sparkMemAccepts (addrEnc : (Fin s → Bool) ↪ F)
    (st : SparkStatement F s k) (msg : SparkMemMsg F s k) (τ γ : F) : Prop :=
  memCheckLHS addrEnc (eqTable st.rx) (msg.rowTrace st.mat) τ γ =
      memCheckRHS addrEnc (eqTable st.rx) (msg.rowTrace st.mat) τ γ ∧
    memCheckLHS addrEnc (eqTable st.ry) (msg.colTrace st.mat) τ γ =
      memCheckRHS addrEnc (eqTable st.ry) (msg.colTrace st.mat) τ γ

private noncomputable def honestSparkMsg (st : SparkStatement F s k) : SparkMemMsg F s k :=
  let trR := honestMemTrace (F := F) (eqTable st.rx) st.mat.row
  let trC := honestMemTrace (F := F) (eqTable st.ry) st.mat.col
  { evalRow := trR.val
    evalCol := trC.val
    readTSRow := trR.readTS
    finalTSRow := trR.finalTS
    readTSCol := trC.readTS
    finalTSCol := trC.finalTS }

private noncomputable def sparkMemStep (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkMemSpec F s k)
      (SparkStatement F s k) Unit (SparkSumStart F s k) Unit where
  prover st _ :=
    let msg := honestSparkMsg st
    pure (show ProbOracleComp OracleSpec.empty
        (SparkMemMsg F s k × ((Fin 2 → F) → ProbOracleComp OracleSpec.empty _)) from
      pure (msg, fun _ =>
        pure (⟨⟨st.mat, msg.evalRow, msg.evalCol⟩, ⟨Fin.elim0, st.claim⟩⟩, ())))
  verifier :=
    { samplers := (ProbComp.uniform (Fin 2 → F), ())
      decide := fun st c => do
        let msg ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (sparkMemSpec F s k))
          (.inr (.inl ()))
        return if sparkMemAccepts addrEnc st msg (c.1 0) (c.1 1)
          then some ⟨⟨st.mat, msg.evalRow, msg.evalCol⟩, ⟨Fin.elim0, st.claim⟩⟩
          else none }

private theorem sparkMemStep_complete (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    (sparkMemStep (F := F) k addrEnc).Complete World.plain
      (fun st _ => st.Holds) (fun x _ => x ∈ sparkSumStartLang) 0 := by
  intro st _ hHolds
  have hacc (τ γ : F) : sparkMemAccepts addrEnc st (honestSparkMsg st) τ γ := by
    have hR : (honestSparkMsg st).rowTrace st.mat =
        honestMemTrace (F := F) (eqTable st.rx) st.mat.row := rfl
    have hC : (honestSparkMsg st).colTrace st.mat =
        honestMemTrace (F := F) (eqTable st.ry) st.mat.col := rfl
    refine ⟨?_, ?_⟩
    · simp only [memCheckLHS, memCheckRHS, hR]
      rw [honestMemTrace_valid (F := F) (eqTable st.rx) st.mat.row]
    · simp only [memCheckLHS, memCheckRHS, hC]
      rw [honestMemTrace_valid (F := F) (eqTable st.ry) st.mat.col]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [sparkMemStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun z => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left (hacc (z 0) (z 1)), ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (sparkPoly ⟨st.mat, (honestSparkMsg st).evalRow,
    (honestSparkMsg st).evalCol⟩) Fin.elim0 = st.claim
  rw [partialSum_sparkPoly_zero, ← hHolds, SparseMatrix.evalMLE_eq_sum]
  rfl

private theorem sparkMemStep_rbrSound (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (sparkMemStep (F := F) k addrEnc).verifier.RbrSound
      {st | st.Holds} sparkSumStartLang
      ((((2 * (2 ^ s + 2 ^ k) : ℕ) : ℝ≥0∞) / Fintype.card F), ()) := by
  have hcardK : Fintype.card (Fin k → Bool) < ringChar F := by simpa using hk
  refine ⟨fun st p => match p with
    | none => st.Holds
    | some (msg, none) =>
        (∀ j, msg.evalRow j = eqTable st.rx (st.mat.row j)) ∧
        (∀ j, msg.evalCol j = eqTable st.ry (st.mat.col j)) ∧
        ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim
    | some (msg, some (z, _)) =>
        sparkMemAccepts addrEnc st msg (z 0) (z 1) ∧
        ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim,
    fun _ hst h => hst h, fun st => ⟨fun hS msg ⟨hR, hC, hsum⟩ => ?_, fun msg => ⟨fun hS => ?_,
      fun z hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩⟩
  · apply hS
    rw [SparkStatement.Holds, SparseMatrix.evalMLE_eq_sum]
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hR j, hC j]
      rfl
  · change (ProbComp.eval (ProbComp.uniform (Fin 2 → F))).toOuterMeasure
        {z | sparkMemAccepts addrEnc st msg (z 0) (z 1) ∧
          ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim} ≤
      ((2 * (2 ^ s + 2 ^ k) : ℕ) : ℝ≥0∞) / Fintype.card F
    by_cases hsum : ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim
    · have hbad : (∃ j, msg.evalRow j ≠ eqTable st.rx (st.mat.row j)) ∨
          (∃ j, msg.evalCol j ≠ eqTable st.ry (st.mat.col j)) := by
        by_contra hall
        push Not at hall
        exact hS ⟨hall.1, hall.2, hsum⟩
      rcases hbad with hbadR | hbadC
      · have hle := toOuterMeasure_memCheck_le hcardK addrEnc
          (T := eqTable st.rx) (tr := msg.rowTrace st.mat) hbadR
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        refine le_trans ?_ hle
        exact MeasureTheory.OuterMeasure.mono _ fun z hz => hz.1.1
      · have hle := toOuterMeasure_memCheck_le hcardK addrEnc
          (T := eqTable st.ry) (tr := msg.colTrace st.mat) hbadC
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        refine le_trans ?_ hle
        exact MeasureTheory.OuterMeasure.mono _ fun z hz => hz.1.2
    · have hempty : {z : Fin 2 → F | sparkMemAccepts addrEnc st msg (z 0) (z 1) ∧
          ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim} = ∅ :=
        Set.ext fun _ => ⟨fun h => hsum h.2, False.elim⟩
      simp [hempty]
  · change (if sparkMemAccepts addrEnc st msg (z 0) (z 1)
        then some ⟨⟨st.mat, msg.evalRow, msg.evalCol⟩, ⟨Fin.elim0, st.claim⟩⟩ else none) =
      some y at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    change Sumcheck.partialSum (sparkPoly ⟨st.mat, msg.evalRow, msg.evalCol⟩) Fin.elim0 =
      st.claim at hy
    rw [partialSum_sparkPoly_zero] at hy
    exact hS ⟨hacc, hy⟩

private noncomputable def sparkSumcheckStage (k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkSumcheckSpec F k)
      (SparkSumStart F s k) Unit (SparkSumEnd F s k) Unit :=
  Sumcheck.bundleRounds 3 (sparkPoly (F := F) (s := s) (k := k)) k

private noncomputable def sparkFinalStep {F : Type} [Field F] [DecidableEq F] {s : ℕ} (k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty [] (SparkSumEnd F s k) Unit Unit Unit where
  prover _ _ := pure ((), ())
  verifier :=
    { samplers := ()
      decide := fun ⟨p, claim⟩ _ =>
        pure (if claim.value =
            MvPolynomial.eval claim.challenges (multilinearExtension p.mat.val) *
              MvPolynomial.eval claim.challenges (multilinearExtension p.evalRow) *
              MvPolynomial.eval claim.challenges (multilinearExtension p.evalCol)
          then some () else none) }

private theorem sparkFinalStep_complete {F : Type} [Field F] [DecidableEq F] {s : ℕ} (k : ℕ) :
    (sparkFinalStep (F := F) (s := s) k).Complete World.plain
      (fun x _ => x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) k)) Accept 0 := by
  rintro ⟨p, claim⟩ _ ⟨_, hrel⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self] at hrel
  have hchk : claim.value =
      MvPolynomial.eval claim.challenges (multilinearExtension p.mat.val) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalRow) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalCol) := by
    simpa only [sparkPoly, map_mul] using hrel.symm
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [sparkFinalStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hchk, trivial⟩

private theorem sparkFinalStep_rbrSound {F : Type} [Field F] [DecidableEq F] {s : ℕ} (k : ℕ) :
    (sparkFinalStep (F := F) (s := s) k).verifier.RbrSound
      {x | x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) k)} Set.univ () := by
  refine ⟨fun x _ => x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) k),
    fun _ hx h => hx h, fun x hS ⟨_, _, hout⟩ => ?_⟩
  rcases x with ⟨p, claim⟩
  change (if claim.value =
      MvPolynomial.eval claim.challenges (multilinearExtension p.mat.val) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalRow) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalCol)
    then some () else none) = some _ at hout
  split_ifs at hout with hchk
  apply hS
  refine ⟨(), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self]
  simpa only [sparkPoly, map_mul] using hchk.symm

/-- Round specification of the complete 3-stage Spark sparse multilinear evaluation IOP. -/
abbrev sparkSpec (F : Type) [Semiring F] (s k : ℕ) : Spec :=
  (sparkMemSpec F s k ++ sparkSumcheckSpec F k) ++ []

/-- 3-stage Spark sparse multilinear evaluation polynomial IOP (motivated by [Setty2020]):
Stage 1 checks both row and column offline memory traces via fingerprinted grand products, Stage 2
runs `k` rounds of degree-3 sumcheck over `val̃ * Ẽ_row * Ẽ_col`, and Stage 3 verifies the final
multilinear evaluation product. -/
noncomputable def sparkIOP (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkSpec F s k)
      (SparkStatement F s k) Unit Unit Unit :=
  ((sparkMemStep k addrEnc).append (sparkSumcheckStage k)).append (sparkFinalStep k)

/-- Verifier of the 3-stage Spark sparse multilinear evaluation IOP. -/
@[expose] noncomputable def sparkVerifier (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    Verifier OracleSpec.empty (sparkSpec F s k) (SparkStatement F s k) Unit :=
  (sparkIOP k addrEnc).verifier

/-- Challenge samplers of `sparkVerifier k addrEnc`. -/
@[simp] theorem sparkVerifier_samplers (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    (sparkVerifier k addrEnc).samplers =
      PerChallenge.append _ _
        (PerChallenge.append _ _ (ProbComp.uniform (Fin 2 → F), ()) (Sumcheck.samplers F k))
        () := by
  rfl

/-- Per-challenge round-by-round soundness error profile of `sparkIOP`. -/
@[expose] noncomputable def sparkRbrError (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (sparkSpec F s k) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((((2 * (2 ^ s + 2 ^ k) : ℕ) : ℝ≥0∞) / Fintype.card F), ())
      (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) k))
    ()

omit [DecidableEq F] in
/-- Total round-by-round soundness error of `sparkIOP`: the sum of per-challenge errors in
`sparkRbrError F s k` equals `(2 * (2 ^ s + 2 ^ k) + 3 * k) / |F|`. -/
theorem sum_sparkRbrError :
    PerChallenge.sum (sparkSpec F s k) (sparkRbrError F s k) =
      ((2 * (2 ^ s + 2 ^ k) + 3 * k : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [sparkRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate, PerChallenge.sum,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

/-- Perfect completeness of `sparkIOP`: whenever `st.Holds` (`st.mat.evalMLE st.rx st.ry =
st.claim`), the honest prover convinces `sparkVerifier k addrEnc` with probability `1`. -/
theorem sparkIOP_complete (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) :
    (sparkIOP k addrEnc).Complete World.plain (fun st _ => st.Holds) Accept 0 := by
  have h1 := sparkMemStep_complete (F := F) k addrEnc
  have h2 := Sumcheck.bundleRounds_complete 3 (le_rfl (a := k))
    (sparkPoly (F := F) (s := s) (k := k)) degreeOf_sparkPoly_le
  have h3 := sparkFinalStep_complete (F := F) (s := s) k
  unfold sparkIOP sparkSumcheckStage
  simpa only [add_zero] using (h1.append h2).append h3

/-- Round-by-round soundness of `sparkVerifier`: whenever `2 ^ k < ringChar F`, `sparkVerifier
k addrEnc` is round-by-round sound for `{st | st.Holds}` with error `2 * (2^s + 2^k) / |F|` on the
memory-check challenge `(τ, γ)` and `3 / |F|` on each of the `k` sumcheck rounds. -/
theorem sparkIOP_rbrSound (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) (hk : 2 ^ k < ringChar F) :
    (sparkVerifier k addrEnc).RbrSound {st | st.Holds} Set.univ (sparkRbrError F s k) := by
  have h1 := sparkMemStep_rbrSound (F := F) k addrEnc hk
  have h2 := Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := k))
    (sparkPoly (F := F) (s := s) (k := k)) degreeOf_sparkPoly_le
  have h3 := sparkFinalStep_rbrSound (F := F) (s := s) k
  exact (h1.append h2).append h3

/-- Unconditional `ℝ≥0∞` soundness of `sparkVerifier`: whenever `2 ^ k < ringChar F`, every
plain-model prover strategy convinces `sparkVerifier k addrEnc` on a false statement `¬ st.Holds`
with probability at most `(2 * (2 ^ s + 2 ^ k) + 3 * k) / |F|`. -/
theorem sparkIOP_sound (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) (hk : 2 ^ k < ringChar F) :
    (sparkVerifier k addrEnc).Sound (oP := OracleSpec.empty) World.plain {st | st.Holds} Set.univ
      (((2 * (2 ^ s + 2 ^ k) + 3 * k : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [← sum_sparkRbrError (F := F) (s := s) (k := k)]
  exact (sparkIOP_rbrSound k addrEnc hk).sound

/-- Real-valued soundness bound for `sparkVerifier`: whenever `2 ^ k < ringChar F` and
`¬ st.Holds`, every plain-model prover strategy is accepted with probability at most
`(2 * (2 ^ s + 2 ^ k) + 3 * k : ℝ) / |F|`. -/
theorem sparkIOP_sound_le (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) (hk : 2 ^ k < ringChar F)
    {st : SparkStatement F s k} (hFalse : ¬ st.Holds) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (sparkSpec F s k) α)) :
    ((World.plain.eval ((sparkVerifier k addrEnc).execute st P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
      (2 * (2 ^ s + 2 ^ k) + 3 * k : ℝ) / Fintype.card F := by
  have hsnd := sparkIOP_sound k addrEnc hk st hFalse α P
  have hset : {r : Execution (sparkSpec F s k) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  refine hsnd.trans_eq ?_
  push_cast
  rfl

end SparkIOP

/-! ### Section 5: Boundary Refutation and Non-Vacuity Witnesses -/

/- Sharpness of `Fintype.card J < ringChar F` in `memTrace_val_eq_of_valid`: over `ZMod 3` with
`|J| = 3 = ringChar (ZMod 3)`, a wrap-around timestamp cycle `0 → 1 → 2 → 0` satisfies
`MemTrace.Valid` while returning a forged value `1 ≠ 0 = T 0`. -/
private example :
    let T : Fin 1 → ZMod 3 := fun _ => 0
    let tr : MemTrace (Fin 1) (Fin 3) (ZMod 3) (ZMod 3) :=
      { addr := fun _ => 0
        val := fun _ => 1
        readTS := fun j => (j.val : ZMod 3)
        finalTS := fun _ => 0 }
    tr.Valid T ∧ tr.val 0 ≠ T (tr.addr 0) := by
  refine ⟨?_, by decide⟩
  simp only [MemTrace.Valid, initMultiset, auditMultiset, readMultiset, writeMultiset]
  have hRW : (Finset.univ : Finset (Fin 3)).val.map
        (fun j => MemEntry.mk (0 : Fin 1) (1 : ZMod 3) ((j.val : ZMod 3) + 1)) =
      (Finset.univ : Finset (Fin 3)).val.map
        (fun j => MemEntry.mk (0 : Fin 1) (1 : ZMod 3) (j.val : ZMod 3)) := by
    decide
  rw [hRW, add_comm]

/- Non-vacuity of `sparkIOP` over `ZMod 101` (`s = 2`, `k = 1`, `addrEncBits`): a 2-entry sparse
`4 × 4` matrix evaluated at `rx = (2, 3)`, `ry = (5, 7)` has an exact valid claim satisfying
`sparkIOP_complete` and a false claim bounded by `15 / 101 < 1` via `sparkIOP_sound_le`. -/
private example :
    have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    let hs : ringChar (ZMod 101) = 0 ∨ 2 ^ 2 ≤ ringChar (ZMod 101) :=
      Or.inr (by
        rw [ZMod.ringChar_zmod_n]
        norm_num)
    let addrEnc := addrEncBits (s := 2) (F := ZMod 101) hs
    let M : SparseMatrix (ZMod 101) 2 1 :=
      { row := fun j => if j 0 then ![true, false] else ![false, true]
        col := fun j => if j 0 then ![false, true] else ![true, true]
        val := fun j => if j 0 then 3 else 4 }
    let rx : Fin 2 → ZMod 101 := ![2, 3]
    let ry : Fin 2 → ZMod 101 := ![5, 7]
    let stTrue : SparkStatement (ZMod 101) 2 1 := ⟨M, rx, ry, M.evalMLE rx ry⟩
    let stFalse : SparkStatement (ZMod 101) 2 1 := ⟨M, rx, ry, M.evalMLE rx ry + 1⟩
    stTrue.Holds ∧ ¬ stFalse.Holds ∧
      (sparkIOP 1 addrEnc).Complete World.plain (fun st _ => st.Holds) Accept 0 ∧
      (∀ {α : Type} (P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty) (sparkSpec (ZMod 101) 2 1) α)),
        ((World.plain.eval ((sparkVerifier 1 addrEnc).execute stFalse P)).toOuterMeasure
            {r | r.output = some ()}).toReal ≤ (15 : ℝ) / 101) ∧
      ((15 : ℝ) / 101 < 1) := by
  intro _ hs addrEnc M rx ry stTrue stFalse
  have hk : 2 ^ 1 < ringChar (ZMod 101) := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hFalse : ¬ stFalse.Holds := by
    simp [SparkStatement.Holds, stFalse]
  refine ⟨rfl, hFalse, sparkIOP_complete 1 addrEnc, fun P => ?_, by norm_num⟩
  have h := sparkIOP_sound_le 1 addrEnc hk hFalse P
  refine h.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

end Cslib.Crypto.Protocols.Spartan
