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
  let r (j : J) : ℕ := (Finset.univ.filter fun j' => addr j' = addr j ∧ e j' < e j).card
  suffices h : Finset.univ.val.map (fun a : ι => (a, 0)) +
      Finset.univ.val.map (fun j : J => (addr j, r j + 1)) =
    Finset.univ.val.map (fun j : J => (addr j, r j)) +
      Finset.univ.val.map (fun a : ι => (a, (Finset.univ.filter fun j => addr j = a).card)) by
    simpa [MemTrace.Valid, honestMemTrace, initMultiset, writeMultiset, readMultiset,
      auditMultiset, r, e, Multiset.map_map, Function.comp_def] using
      congrArg (Multiset.map fun p : ι × ℕ => MemEntry.mk p.1 (T p.1) (p.2 : F)) h
  ext ⟨a, m⟩
  let Fa := Finset.univ.filter fun j : J => addr j = a
  have hlt {j₁ j₂} (h₁ : j₁ ∈ Fa) (h₂ : j₂ ∈ Fa) (he : e j₁ < e j₂) : r j₁ < r j₂ := by
    simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun j' hj' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact ⟨hj'.1.trans (h₁.trans h₂.symm), hj'.2.trans he⟩).mpr
      ⟨j₁, by simp [h₁, h₂, he], by simp⟩
  have hinj : Set.InjOn r Fa := fun j₁ h₁ j₂ h₂ heq =>
    (lt_trichotomy (e j₁) (e j₂)).elim (fun h => ((hlt h₁ h₂ h).ne heq).elim) fun h =>
      h.elim e.injective.eq_iff.mp fun h => ((hlt h₂ h₁ h).ne heq.symm).elim
  have hrange : Fa.val.map r = (Finset.range Fa.card).val :=
    (Fa.nodup.map_on hinj).dedup.symm.trans <| congrArg Finset.val <|
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j hj =>
        Finset.mem_range.mpr <| Finset.card_lt_card <|
          (Finset.ssubset_iff_of_subset fun j' hj' => by
            simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj' ⊢
            exact hj'.1.trans hj).mpr ⟨j, hj, by simp⟩)
        (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
  have hcnt (f : J → ℕ) :
      Multiset.count (a, m) (Finset.univ.val.map fun j : J => (addr j, f j)) =
        Multiset.count m (Fa.val.map f) := by
    simp only [Fa, Multiset.count_map, Finset.filter_val, Multiset.filter_filter]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun _ _ => by simp [Prod.mk.injEq, eq_comm, and_comm])
  have hι (g : ι → ℕ) :
      Multiset.count (a, m) (Finset.univ.val.map fun x : ι => (x, g x)) =
        if m = g a then 1 else 0 := by
    rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
    simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Multiset.count_add, hcnt, hι]
  rw [show Fa.val.map (fun j => r j + 1) = (Fa.val.map r).map (· + 1) from
    (Multiset.map_map _ _ _).symm, hrange]
  cases m with
  | zero =>
    rw [Multiset.count_eq_zero.mpr (by simp),
      Multiset.count_eq_of_nodup (Finset.range Fa.card).nodup]
    simp only [Finset.mem_val, Finset.mem_range, ↓reduceIte, add_zero, Fa]
    split_ifs <;> omega
  | succ m =>
    rw [Multiset.count_map_eq_count' (· + 1) _ Nat.succ_injective,
      Multiset.count_eq_of_nodup (Finset.range Fa.card).nodup,
      Multiset.count_eq_of_nodup (Finset.range Fa.card).nodup]
    simp only [Finset.mem_val, Finset.mem_range, Nat.succ_ne_zero, ↓reduceIte, zero_add, Fa]
    split_ifs <;> omega

private lemma natCast_inj_of_lt_ringChar {F : Type*} [Ring F] {m n : ℕ}
    (hchar : ringChar F = 0 ∨ m < ringChar F ∧ n < ringChar F)
    (heq : (m : F) = (n : F)) : m = n := by
  have hmod := (CharP.natCast_eq_natCast F (ringChar F)).mp heq
  rcases hchar with h0 | ⟨hm, hn⟩
  · simpa [h0, Nat.ModEq] using hmod
  · exact hmod.eq_of_lt_of_lt hm hn

/-- Offline memory-checking soundness: over any ring `F` whose characteristic is `0` or
strictly larger than `Fintype.card J`, any trace satisfying `Init + WS = RS + Audit` returns the
true table value `T (tr.addr j)` on every read `j`, with no range check on timestamps. -/
theorem memTrace_val_eq_of_valid {ι J V F : Type*} [Fintype ι] [Fintype J] [Ring F]
    (hchar : ringChar F = 0 ∨ Fintype.card J < ringChar F) {T : ι → V} {tr : MemTrace ι J V F}
    (hvalid : tr.Valid T) (j₀ : J) :
    tr.val j₀ = T (tr.addr j₀) := by
  classical
  by_contra hne
  let S : Finset F :=
    (Finset.univ.filter fun j : J => tr.addr j = tr.addr j₀ ∧ tr.val j = tr.val j₀).image tr.readTS
  have hstep {t} (ht : t ∈ S) : t - 1 ∈ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨j, ⟨hja, hjv⟩, rfl⟩ := ht
    have hmem : MemEntry.mk (tr.addr j₀) (tr.val j₀) (tr.readTS j) ∈
        initMultiset T + writeMultiset tr :=
      hvalid ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr
        ⟨j, Finset.mem_univ j, by simp [hja, hjv]⟩))
    simp only [initMultiset, writeMultiset, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, MemEntry.mk.injEq] at hmem
    exact hmem.elim (fun ⟨_, rfl, hvEq, _⟩ => (hne hvEq.symm).elim) fun ⟨j', haEq, hvEq, htsEq⟩ =>
      ⟨j', ⟨haEq, hvEq⟩, eq_sub_of_add_eq htsEq⟩
  have hiter : ∀ n : ℕ, tr.readTS j₀ - (n : F) ∈ S := Nat.rec
    (by simpa [S] using ⟨j₀, ⟨rfl, rfl⟩, rfl⟩)
    fun _ ih => by simpa only [Nat.cast_succ, sub_add_eq_sub_sub] using hstep ih
  have hScard : S.card ≤ Fintype.card J :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  exact Nat.not_succ_le_self S.card <| by
    simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (S.card + 1))))
      (fun k => tr.readTS j₀ - (k.val : F)) (fun k _ => hiter k.val) fun k₁ _ k₂ _ h =>
        Fin.ext <| natCast_inj_of_lt_ringChar
          (hchar.imp id fun hlt => ⟨by omega, by omega⟩) (sub_right_inj.mp h)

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
  simp only [bivarGrandProd, tripleGrandProd, Multiset.map_coe, Multiset.prod_coe,
    map_list_prod, List.map_map]
  exact congrArg List.prod <| List.map_congr_left fun e _ => by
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
  let enc (e : MemEntry F F F) : Polynomial F :=
    Polynomial.C e.addr + Polynomial.C e.val * Polynomial.X + Polynomial.C e.ts * Polynomial.X ^ 2
  let φ : MvPolynomial (Fin 2) F →+* Polynomial (Polynomial F) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C Polynomial.X, Polynomial.X]
  have hφ (L : List (MemEntry F F F)) : φ (bivarGrandProd L) = grandProdPoly (L.map enc) := by
    simp only [bivarGrandProd, grandProdPoly, map_list_prod, List.map_map]
    exact congrArg List.prod <| List.map_congr_left fun e _ => by
      simp only [Function.comp_apply, φ, triplePoly, enc, map_add, map_mul, map_pow,
        eval₂Hom_X', eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
      ring
  intro hzero
  have heq := congrArg φ (sub_eq_zero.mp hzero)
  rw [hφ L₁, hφ L₂, grandProdPoly_eq_iff, ← Multiset.map_coe, ← Multiset.map_coe] at heq
  exact hne <| Multiset.map_injective (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h =>
    MemEntry.ext (by simpa [enc] using congrArg (·.coeff 0) h)
      (by simpa [enc] using congrArg (·.coeff 1) h)
      (by simpa [enc] using congrArg (·.coeff 2) h)) heq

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
  refine le_of_eq_of_le (congrArg _ (Set.ext fun z => by simp [eval_bivarGrandProd, sub_eq_zero]))
    (Sumcheck.toOuterMeasure_eval_eq_zero_le (bivarGrandProd_ne_of_ne hne)
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_bivarGrandProd_le L₁).trans (Nat.mul_le_mul_left 2 (le_max_left _ _)))
        ((totalDegree_bivarGrandProd_le L₂).trans (Nat.mul_le_mul_left 2 (le_max_right _ _))))))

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
  let f : MemEntry ι F F → MemEntry F F F := fun e => ⟨addrEnc e.addr, e.val, e.ts⟩
  have hinj : Function.Injective f := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    rcases MemEntry.mk.inj h with ⟨ha, rfl, rfl⟩
    exact congrArg (MemEntry.mk · _ _) (addrEnc.injective ha)
  have hbound := toOuterMeasure_tripleGrandProd_eq_le
    (M₁ := (initMultiset T + writeMultiset tr).map f)
    (M₂ := (readMultiset tr + auditMultiset T tr).map f) fun h =>
      let ⟨j, hj⟩ := hbad
      hj (memTrace_val_eq_of_valid (Or.inr hchar) (Multiset.map_injective hinj h) j)
  simp only [Multiset.card_map, Multiset.card_add, initMultiset, writeMultiset, readMultiset,
    auditMultiset, Finset.card_val, Finset.card_univ, Nat.add_comm (Fintype.card J),
    max_self] at hbound
  exact hbound

/-- Canonical MSB-first embedding of `s`-bit hypercube addresses into a ring `F` whose
characteristic is `0` or at least `2 ^ s`. -/
def addrEncBits {s : ℕ} {F : Type*} [Ring F] (hs : ringChar F = 0 ∨ 2 ^ s ≤ ringChar F) :
    (Fin s → Bool) ↪ F where
  toFun a := (binaryValue (List.ofFn a) : F)
  inj' a b h := List.ofFn_injective <| binaryValue_injective_of_length_eq (by simp) <|
    natCast_inj_of_lt_ringChar (hs.imp id fun hp =>
      ⟨lt_of_lt_of_le (by simpa using binaryValue_lt_two_pow (List.ofFn a)) hp,
       lt_of_lt_of_le (by simpa using binaryValue_lt_two_pow (List.ofFn b)) hp⟩) h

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
  simp only [SparseMatrix.evalMLE, eval_multilinearExtension_eq_sum, eval_eqPoly_bitPoint,
    SparseMatrix.toDense, Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_and]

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
    (sparkPoly p).degreeOf i ≤ 3 :=
  (degreeOf_mul_le i _ _).trans <| Nat.add_le_add
    ((degreeOf_mul_le i _ _).trans <| Nat.add_le_add
      (degreeOf_multilinearExtension_le_one _ _) (degreeOf_multilinearExtension_le_one _ _))
    (degreeOf_multilinearExtension_le_one _ _)

private lemma partialSum_sparkPoly_zero {F : Type} [Field F] {s k : ℕ}
    (p : SparkSumParam F s k) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (sparkPoly p) r0 =
      ∑ j : Fin k → Bool, p.mat.val j * p.evalRow j * p.evalCol j := by
  simp [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum, sparkPoly,
    eval_multilinearExtension]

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
  have hvalid (r : Fin s → F) (a : (Fin k → Bool) → Fin s → Bool) (τ γ : F) :
      memCheckLHS addrEnc (eqTable r) (honestMemTrace (F := F) (eqTable r) a) τ γ =
        memCheckRHS addrEnc (eqTable r) (honestMemTrace (F := F) (eqTable r) a) τ γ := by
    unfold memCheckLHS memCheckRHS
    exact congrArg (fun M => tripleGrandProd (M.map fun e : MemEntry (Fin s → Bool) F F =>
      ⟨addrEnc e.addr, e.val, e.ts⟩) τ γ) (honestMemTrace_valid (eqTable r) a)
  simp only [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    sparkMemStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun z => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h =>
      h ⟨ite_eq_left ⟨hvalid st.rx st.mat.row (z 0) (z 1), hvalid st.ry st.mat.col (z 0) (z 1)⟩,
        ⟨(), ?_⟩⟩
  rw [Sumcheck.rel, partialSum_sparkPoly_zero, ← hHolds, SparseMatrix.evalMLE_eq_sum]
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
    fun _ hst h => hst h, fun st => ⟨fun hS msg ⟨hR, hC, hsum⟩ => hS ?_, fun msg => ⟨fun hS => ?_,
      fun z hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩⟩
  · change st.mat.evalMLE st.rx st.ry = st.claim
    rw [SparseMatrix.evalMLE_eq_sum, ← hsum]
    exact Finset.sum_congr rfl fun j _ => by simp [hR j, hC j, eqTable]
  · by_cases hsum : ∑ j : Fin k → Bool, st.mat.val j * msg.evalRow j * msg.evalCol j = st.claim
    · by_cases hR : ∀ j, msg.evalRow j = eqTable st.rx (st.mat.row j)
      · have hle := toOuterMeasure_memCheck_le hcardK addrEnc (tr := msg.colTrace st.mat)
          (not_forall.mp fun hC => hS ⟨hR, hC, hsum⟩)
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        exact ge_trans hle (MeasureTheory.OuterMeasure.mono _ fun _ hz => hz.1.2)
      · have hle := toOuterMeasure_memCheck_le hcardK addrEnc (tr := msg.rowTrace st.mat)
          (not_forall.mp hR)
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        exact ge_trans hle (MeasureTheory.OuterMeasure.mono _ fun _ hz => hz.1.1)
    · simp [hsum]
  · change (if sparkMemAccepts addrEnc st msg (z 0) (z 1)
        then some ⟨⟨st.mat, msg.evalRow, msg.evalCol⟩, ⟨Fin.elim0, st.claim⟩⟩ else none) =
      some y at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    exact hS ⟨hacc, by simpa [Sumcheck.rel, partialSum_sparkPoly_zero] using hy⟩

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
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [sparkFinalStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h =>
    h ⟨ite_eq_left (by simpa only [sparkPoly, map_mul] using hrel.symm), trivial⟩

private theorem sparkFinalStep_rbrSound {F : Type} [Field F] [DecidableEq F] {s : ℕ} (k : ℕ) :
    (sparkFinalStep (F := F) (s := s) k).verifier.RbrSound
      {x | x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) k)} Set.univ () := by
  refine ⟨fun x _ => x.2 ∈ language (Sumcheck.rel (sparkPoly x.1) k),
    fun _ hx h => hx h, fun ⟨p, claim⟩ hS ⟨_, _, hout⟩ => ?_⟩
  change (if claim.value =
      MvPolynomial.eval claim.challenges (multilinearExtension p.mat.val) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalRow) *
        MvPolynomial.eval claim.challenges (multilinearExtension p.evalCol)
    then some () else none) = some _ at hout
  split_ifs at hout with hchk
  exact hS ⟨(), by
    simpa only [Sumcheck.rel, Sumcheck.partialSum_self, sparkPoly, map_mul] using hchk.symm⟩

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
  unfold sparkIOP sparkSumcheckStage
  simpa only [add_zero] using ((sparkMemStep_complete (F := F) k addrEnc).append
    (Sumcheck.bundleRounds_complete 3 (le_rfl (a := k))
      (sparkPoly (F := F) (s := s) (k := k)) degreeOf_sparkPoly_le)).append
    (sparkFinalStep_complete (F := F) (s := s) k)

/-- Round-by-round soundness of `sparkVerifier`: whenever `2 ^ k < ringChar F`, `sparkVerifier
k addrEnc` is round-by-round sound for `{st | st.Holds}` with error `2 * (2^s + 2^k) / |F|` on the
memory-check challenge `(τ, γ)` and `3 / |F|` on each of the `k` sumcheck rounds. -/
theorem sparkIOP_rbrSound (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) (hk : 2 ^ k < ringChar F) :
    (sparkVerifier k addrEnc).RbrSound {st | st.Holds} Set.univ (sparkRbrError F s k) :=
  ((sparkMemStep_rbrSound (F := F) k addrEnc hk).append
    (Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := k))
      (sparkPoly (F := F) (s := s) (k := k)) degreeOf_sparkPoly_le)).append
    (sparkFinalStep_rbrSound (F := F) (s := s) k)

/-- Unconditional `ℝ≥0∞` soundness of `sparkVerifier`: whenever `2 ^ k < ringChar F`, every
plain-model prover strategy convinces `sparkVerifier k addrEnc` on a false statement `¬ st.Holds`
with probability at most `(2 * (2 ^ s + 2 ^ k) + 3 * k) / |F|`. -/
theorem sparkIOP_sound (k : ℕ) (addrEnc : (Fin s → Bool) ↪ F) (hk : 2 ^ k < ringChar F) :
    (sparkVerifier k addrEnc).Sound (oP := OracleSpec.empty) World.plain {st | st.Holds} Set.univ
      (((2 * (2 ^ s + 2 ^ k) + 3 * k : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  sum_sparkRbrError (F := F) (s := s) (k := k) ▸ (sparkIOP_rbrSound k addrEnc hk).sound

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
  rw [show {r : Execution (sparkSpec F s k) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} by
    ext
    simp [Unique.exists_iff]]
  ennreal_to_real at hsnd
  simpa using hsnd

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
  simp only [MemTrace.Valid, initMultiset, auditMultiset, readMultiset, writeMultiset]
  decide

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
  have hk : 2 ^ 1 < ringChar (ZMod 101) := by simp [ZMod.ringChar_zmod_n]
  have hFalse : ¬ stFalse.Holds := by simp [SparkStatement.Holds, stFalse]
  refine ⟨rfl, hFalse, sparkIOP_complete 1 addrEnc, fun P =>
    (sparkIOP_sound_le 1 addrEnc hk hFalse P).trans_eq (by norm_num [ZMod.card]), by norm_num⟩

end Cslib.Crypto.Protocols.Spartan
