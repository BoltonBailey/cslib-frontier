/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.OKVS
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.Uniform.Fiber
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Seeded Fallible Linear OKVS and Coset-Masked Uniformity

Extends `CslibFrontier.Crypto.Primitives.OKVS` (`Cslib.Crypto.OKVS.LinearOKVS`) with an abstract
seeded, value-independent fallible linear OKVS interface `SeededLinearOKVS` over an arbitrary
ring `R` (matching the `[Ring R]` generality of `Cslib.Crypto.OKVS.encodeDist`), motivated by the
OKVS constructions of [GarimellaPinkasRosulekTrieuYanai2021] and [RindalSchoppmann2021]. This is an
original formalization; no correspondence to a numbered statement of the cited papers is claimed.

## Relationship to existing affine samplers

* `Cslib.Crypto.OKVS.encodeDist` is the fixed-seed affine-fiber sampler given an explicit
  right-inverse matrix `Rinv`.
* `Cslib.LinearAlgebra.AffineSolutionSolver.sampleSolution` is the deterministic shift-solve-unshift
  contract over a field: it carries no seed or failure bound and fails if and only if the linear
  system is non-surjective.
* `SeededLinearOKVS` and `cosetEncode` / `cosetEncodeMat` add a seed law `seedDist`, an explicit
  failure probability bound `failBound : ℝ≥0∞`, totalized `Option` failure over an arbitrary ring,
  and partial-target (`Q : Finset (Fin n)`) multi-column affine-coset uniformity via
  `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section_restrict` — the interface consumed by
  the multi-column ideal-OPRF-hybrid OPPRF in `CslibFrontier/Crypto/Protocols/OPPRF/OKVS.lean`.
* Both shipped constructors (`ofFailBound`, instantiated by `ofVandermonde` with `failBound = 0`
  and `ofSparse` wrapping `sparseOKVS_failProb_le` with `failBound = n / |F|`) fail if and only
  if the row matrix is non-surjective; the `detEncode` interface also admits encoders that fail on
  some surjective row matrices (for example a peeling encoder, which needs a `PeelingOrder`),
  though success still forces the row matrix to be surjective. No such instance is supplied in this
  module.

## Main definitions

* `Cslib.Crypto.OKVS.SeededLinearOKVS`: seeded, value-independent fallible linear OKVS over
  `LinearOKVS`, with seed-failure transfer interface lemmas
  `toOuterMeasure_seedDist_bind_le_failBound` and `closeTo_seedDist_bind_le_failBound`.
* `Cslib.Crypto.OKVS.SeededLinearOKVS.cosetEncode`, `.cosetEncodeMat`: exposed single-vector and
  multi-column coset-masked encoders totalized in `Option` (with guard characterizations
  `isSome_cosetEncode_iff` and `isSome_cosetEncodeMat_iff`).
* `Cslib.Crypto.OKVS.SeededLinearOKVS.ofFailBound`, `.ofVandermonde`, `.ofSparse`: generic
  surjectivity-failure constructor over a ring, zero-failure Vandermonde instance, and seeded
  failing sparse-matrix instance wrapping `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`.

## Main results

* `Cslib.Crypto.OKVS.SeededLinearOKVS.decode_cosetEncode`, `.decode_cosetEncodeMat`: exact
  decoding correctness on all encoded keys.
* `Cslib.Crypto.OKVS.SeededLinearOKVS.cosetEncode_eq_encodeDist`: exact equivalence with
  `Cslib.Crypto.OKVS.encodeDist` for every right-inverse matrix when encoding succeeds.
* `Cslib.Crypto.OKVS.SeededLinearOKVS.cosetEncodeMat_uniform_on_subset`: partial-target (`Q`)
  affine-coset uniformity for multi-column encoding.
* `Cslib.Crypto.OKVS.SeededLinearOKVS.cosetEncodeMat_joint_uniform`: joint uniformity of the
  coset-masked OKVS matrix and derived additive pad.
* `Cslib.Crypto.OKVS.SeededLinearOKVS.closeTo_cosetEncode_uniform`: seeded obliviousness — over
  random seed, mask, and values, `(seed, cosetEncode seed keys vals r)` is `O.failBound`-close in
  total variation to `(seed, some T)` with independent uniform `T`.

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*]
  [RindalSchoppmann2021].
-/

public section

namespace Cslib.Crypto.OKVS

open Cslib.Probability Matrix
open scoped ENNReal

/-- Abstract seeded, value-independent fallible linear OKVS of load `n` and store size `m` over
ring `R` and key space `K`, layered atop `Cslib.Crypto.OKVS.LinearOKVS`. -/
structure SeededLinearOKVS (K R Seed : Type*) [Ring R] (n m : ℕ) where
  /-- Distribution over OKVS seeds. -/
  seedDist : PMF Seed
  /-- Underlying `LinearOKVS` determined by a seed. -/
  okvsOfSeed : Seed → LinearOKVS K R m
  /-- Deterministic value-independent fallible encoder. -/
  detEncode : Seed → (Fin n → K) → (Fin n → R) → Option (Fin m → R)
  /-- Success depends only on `(seed, keys)`, never on `vals`. -/
  detEncode_isSome_indep : ∀ seed keys vals,
    (detEncode seed keys vals).isSome ↔ (detEncode seed keys 0).isSome
  /-- Every successful deterministic encoding decodes back to `vals` on all `keys`. -/
  detEncode_correct : ∀ seed keys vals T,
    detEncode seed keys vals = some T →
    ∀ i, (okvsOfSeed seed).decode T (keys i) = vals i
  /-- Upper bound on the encoding failure probability over `seedDist`. -/
  failBound : ℝ≥0∞
  /-- Over `seedDist`, encoding fails on injective `keys` with probability at most `failBound`. -/
  encode_fail_le : ∀ keys : Fin n → K, Function.Injective keys →
    seedDist.toOuterMeasure {s | (detEncode s keys 0).isNone} ≤ failBound

namespace SeededLinearOKVS

section Algebra

variable {K R Seed : Type*} [Ring R] {n m : ℕ}

/-- Coset-masked vector encoder `r + detEncode(keys, vals - decode(r))` totalized in `Option`. -/
@[expose] def cosetEncode (O : SeededLinearOKVS K R Seed n m) (seed : Seed) (keys : Fin n → K)
    (vals : Fin n → R) (r : Fin m → R) : Option (Fin m → R) :=
  (O.detEncode seed keys (fun i => vals i - (O.okvsOfSeed seed).decode r (keys i))).map (r + ·)

/-- `cosetEncode` succeeds iff `detEncode` succeeds on `(seed, keys)`. -/
theorem isSome_cosetEncode_iff (O : SeededLinearOKVS K R Seed n m) (seed : Seed)
    (keys : Fin n → K) (vals : Fin n → R) (r : Fin m → R) :
    (O.cosetEncode seed keys vals r).isSome ↔ (O.detEncode seed keys 0).isSome := by
  unfold cosetEncode
  rw [Option.isSome_map, O.detEncode_isSome_indep]

/-- Column-wise coset-masked matrix encoder over `Fin C → Fin m → R`. Returns `none` whenever
`detEncode` fails on `(seed, keys)` (including at `C = 0`). -/
@[expose] def cosetEncodeMat (O : SeededLinearOKVS K R Seed n m) {C : ℕ} (seed : Seed)
    (keys : Fin n → K) (vals : Fin C → Fin n → R) (r : Fin C → Fin m → R) :
    Option (Fin C → Fin m → R) :=
  if hok : (O.detEncode seed keys 0).isSome then
    some fun c =>
      (O.cosetEncode seed keys (vals c) (r c)).get
        ((O.isSome_cosetEncode_iff seed keys (vals c) (r c)).mpr hok)
  else
    none

/-- `cosetEncodeMat` succeeds iff `detEncode` succeeds on `(seed, keys)`, for every column count
`C : ℕ` (including `C = 0`). -/
theorem isSome_cosetEncodeMat_iff (O : SeededLinearOKVS K R Seed n m) {C : ℕ} (seed : Seed)
    (keys : Fin n → K) (vals : Fin C → Fin n → R) (r : Fin C → Fin m → R) :
    (O.cosetEncodeMat seed keys vals r).isSome ↔ (O.detEncode seed keys 0).isSome := by
  unfold cosetEncodeMat
  split_ifs with hok <;> simp [hok]

/-- `cosetEncode` preserves exact decoding on all `keys`. -/
theorem decode_cosetEncode (O : SeededLinearOKVS K R Seed n m) {seed : Seed} {keys : Fin n → K}
    {vals : Fin n → R} {r T : Fin m → R}
    (hcoset : O.cosetEncode seed keys vals r = some T) (i : Fin n) :
    (O.okvsOfSeed seed).decode T (keys i) = vals i := by
  unfold cosetEncode at hcoset
  rw [Option.map_eq_some_iff] at hcoset
  rcases hcoset with ⟨δ, hδ, rfl⟩
  rw [(O.okvsOfSeed seed).decode_add, O.detEncode_correct seed keys _ δ hδ i, add_sub_cancel]

/-- `cosetEncodeMat` preserves exact column-wise decoding on all `keys`. -/
theorem decode_cosetEncodeMat (O : SeededLinearOKVS K R Seed n m) {C : ℕ} {seed : Seed}
    {keys : Fin n → K} {vals : Fin C → Fin n → R} {r T : Fin C → Fin m → R}
    (hcoset : O.cosetEncodeMat seed keys vals r = some T) (c : Fin C) (i : Fin n) :
    (O.okvsOfSeed seed).decode (T c) (keys i) = vals c i := by
  unfold cosetEncodeMat at hcoset
  split_ifs at hcoset with hok
  have hcol : O.cosetEncode seed keys (vals c) (r c) = some (T c) := by
    have hTc := congrFun (Option.some.inj hcoset) c
    rw [← hTc, Option.some_get]
  exact O.decode_cosetEncode hcol i

private theorem exists_section (O : SeededLinearOKVS K R Seed n m) {seed : Seed}
    {keys : Fin n → K} (hok : (O.detEncode seed keys 0).isSome) :
    ∃ s : (Fin n → R) → (Fin m → R), ∀ v, O.detEncode seed keys v = some (s v) :=
  Classical.axiomOfChoice fun v =>
    Option.isSome_iff_exists.mp ((O.detEncode_isSome_indep seed keys v).mpr hok)

/-- Witness that the matrix affine coset matching `vals` on `Q` is nonempty whenever `detEncode`
succeeds. -/
theorem cosetEncodeMat_subset_nonempty (O : SeededLinearOKVS K R Seed n m) {C : ℕ} {seed : Seed}
    {keys : Fin n → K} {vals : Fin C → Fin n → R} (Q : Finset (Fin n))
    (hok : (O.detEncode seed keys 0).isSome) :
    Nonempty
      {T : Fin C → Fin m → R //
        ∀ c, ∀ i ∈ Q, (O.okvsOfSeed seed).decode (T c) (keys i) = vals c i} := by
  obtain ⟨s, hs⟩ := O.exists_section hok
  exact ⟨⟨fun c => s (vals c), fun c i _ =>
    O.detEncode_correct seed keys (vals c) (s (vals c)) (hs (vals c)) i⟩⟩

/-- If an event `E` has probability at most `err` under `body s` for every seed `s` on which
`O.detEncode` succeeds on injective `keys`, then its probability under `O.seedDist.bind body` is at
most `O.failBound + err`. -/
theorem toOuterMeasure_seedDist_bind_le_failBound {α : Type*}
    (O : SeededLinearOKVS K R Seed n m) (keys : Fin n → K) (hinj : Function.Injective keys)
    (body : Seed → PMF α) (E : Set α) (err : ℝ≥0∞)
    (hgood : ∀ s, (O.detEncode s keys 0).isSome → (body s).toOuterMeasure E ≤ err) :
    (O.seedDist.bind body).toOuterMeasure E ≤ O.failBound + err := by
  refine (PMF.toOuterMeasure_bind_le_add O.seedDist body {s | (O.detEncode s keys 0).isNone} E err
    fun s _ hs => hgood s ?_).trans (add_le_add (O.encode_fail_le keys hinj) le_rfl)
  cases h : O.detEncode s keys 0 <;> simp_all

/-- If two seed-conditioned distributions `f s` and `g s` are `err`-close (`CloseTo`) on every
seed `s` where `O.detEncode` succeeds on injective `keys`, then `O.seedDist.bind f` and
`O.seedDist.bind g` are `(O.failBound + err)`-close in total variation (`CloseTo`). -/
theorem closeTo_seedDist_bind_le_failBound {α : Type*}
    (O : SeededLinearOKVS K R Seed n m) (keys : Fin n → K) (hinj : Function.Injective keys)
    (f g : Seed → PMF α) (err : ℝ≥0∞)
    (hgood : ∀ s, (O.detEncode s keys 0).isSome → CloseTo (f s) (g s) err) :
    CloseTo (O.seedDist.bind f) (O.seedDist.bind g) (O.failBound + err) := by
  intro E
  have hbd := PMF.toOuterMeasure_bind_le_add_of_le O.seedDist f g E E
    {s | (O.detEncode s keys 0).isNone} err fun s _ hs =>
      hgood s (by cases h : O.detEncode s keys 0 <;> simp_all) E
  rw [add_assoc, add_comm err] at hbd
  exact hbd.trans (add_le_add le_rfl (add_le_add (O.encode_fail_le keys hinj) le_rfl))

end Algebra

section CosetUniformity

variable {K R Seed : Type*} [Ring R] [Fintype R] {n m : ℕ}

private def decodeAddHom (O : SeededLinearOKVS K R Seed n m) (seed : Seed) (keys : Fin n → K) :
    (Fin m → R) →+ (Fin n → R) where
  toFun T i := (O.okvsOfSeed seed).decode T (keys i)
  map_zero' := funext fun i => (O.okvsOfSeed seed).decode_zero (keys i)
  map_add' T₁ T₂ := funext fun i => (O.okvsOfSeed seed).decode_add T₁ T₂ (keys i)

private def decodeMatAddHom (O : SeededLinearOKVS K R Seed n m) (seed : Seed) (keys : Fin n → K)
    (C : ℕ) : (Fin C → Fin m → R) →+ (Fin C × Fin n → R) where
  toFun T p := (O.okvsOfSeed seed).decode (T p.1) (keys p.2)
  map_zero' := funext fun p => (O.okvsOfSeed seed).decode_zero (keys p.2)
  map_add' T₁ T₂ := funext fun p => (O.okvsOfSeed seed).decode_add (T₁ p.1) (T₂ p.1) (keys p.2)

/-- **Bridge to `Cslib.Crypto.OKVS.encodeDist`:** whenever `detEncode` succeeds on `(seed, keys)`
and `Rinv` is a right inverse of `(O.okvsOfSeed seed).rowMatrix keys`, sampling a uniform mask
`r : Fin m → R` in `cosetEncode` matches
`(encodeDist ((O.okvsOfSeed seed).rowMatrix keys) Rinv vals).map some` for every `vals`. -/
theorem cosetEncode_eq_encodeDist (O : SeededLinearOKVS K R Seed n m) (seed : Seed)
    (keys : Fin n → K) (Rinv : Matrix (Fin m) (Fin n) R)
    (hR : (O.okvsOfSeed seed).rowMatrix keys * Rinv = 1)
    (hok : (O.detEncode seed keys 0).isSome) (vals : Fin n → R) :
    (PMF.uniformOfFintype (Fin m → R)).map (O.cosetEncode seed keys vals) =
      (encodeDist ((O.okvsOfSeed seed).rowMatrix keys) Rinv vals).map some := by
  classical
  obtain ⟨s, hs⟩ := O.exists_section hok
  let f := O.decodeAddHom seed keys
  have hs_ri : Function.RightInverse s f := fun v => funext fun i =>
    O.detEncode_correct seed keys v (s v) (hs v) i
  have hR_ri : Function.RightInverse (fun v => Rinv *ᵥ v) f := fun v => funext fun i => by
    change ((O.okvsOfSeed seed).rowMatrix keys *ᵥ (Rinv *ᵥ v)) i = v i
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hlhs : O.cosetEncode seed keys vals = some ∘ fun r => s (vals - f r) + r := by
    funext r
    simp only [Function.comp_apply, cosetEncode,
      show (fun i => vals i - (O.okvsOfSeed seed).decode r (keys i)) = vals - f r from rfl,
      hs, Option.map_some, add_comm]
  have hrhs : (fun r : Fin m → R => Rinv *ᵥ vals +
      (r - Rinv *ᵥ ((O.okvsOfSeed seed).rowMatrix keys *ᵥ r))) =
      fun r => Rinv *ᵥ (vals - f r) + r := by
    funext r
    change Rinv *ᵥ vals + (r - Rinv *ᵥ (f r)) = Rinv *ᵥ (vals - f r) + r
    rw [Matrix.mulVec_sub]; abel
  rw [hlhs, ← PMF.map_comp, encodeDist_eq, hrhs,
    PMF.uniformOfFintype_map_shifted_section_snd f s hs_ri vals (s vals) (hs_ri vals),
    PMF.uniformOfFintype_map_shifted_section_snd f (fun v => Rinv *ᵥ v) hR_ri vals (s vals)
      (hs_ri vals)]

open Classical in
/-- **Matrix Coset Uniformity with Unqueried Masking:** fixing only the entries on
`Q : Finset (Fin n)`, sampling `r : Fin C → Fin m → R` and unqueried entries `Qᶜ` independently and
uniformly makes `cosetEncodeMat` uniformly distributed over the affine coset matching `vals` on
`Q`. -/
theorem cosetEncodeMat_uniform_on_subset (O : SeededLinearOKVS K R Seed n m)
    {C : ℕ} (seed : Seed) (keys : Fin n → K) (vals : Fin C → Fin n → R) (Q : Finset (Fin n))
    (hok : (O.detEncode seed keys 0).isSome) :
    ((PMF.uniformOfFintype (Fin C → Fin m → R)).bind fun r =>
      (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map fun u =>
        O.cosetEncodeMat seed keys (fun c i => if hi : i ∈ Q then vals c i else u c ⟨i, hi⟩)
          r) =
      (@PMF.uniformOfFintype
        {T : Fin C → Fin m → R //
          ∀ c, ∀ i ∈ Q, (O.okvsOfSeed seed).decode (T c) (keys i) = vals c i}
        _ (O.cosetEncodeMat_subset_nonempty Q hok)).map (fun T => some T.val) := by
  obtain ⟨s, hs⟩ := O.exists_section hok
  let f := O.decodeMatAddHom seed keys C
  let sMat : (Fin C × Fin n → R) → (Fin C → Fin m → R) := fun w c => s (fun i => w (c, i))
  have hsMat_ri : Function.RightInverse sMat f := fun w => funext fun ⟨c, i⟩ =>
    O.detEncode_correct seed keys (fun j => w (c, j)) (s (fun j => w (c, j))) (hs _) i
  let Q' : Finset (Fin C × Fin n) := Finset.univ ×ˢ Q
  let vals' : Fin C × Fin n → R := fun p => vals p.1 p.2
  have hfib := congrArg (PMF.map some)
    (PMF.uniformOfFintype_map_shifted_section_restrict f sMat hsMat_ri Q' vals')
  rw [PMF.map_bind, PMF.map_comp] at hfib
  let eu : ({p : Fin C × Fin n // p ∉ Q'} → R) ≃ (Fin C → {i : Fin n // i ∉ Q} → R) :=
    { toFun := fun u c i => u ⟨(c, i.val), fun h => i.property (Finset.mem_product.mp h).2⟩
      invFun := fun u p => u p.val.1 ⟨p.val.2, fun h =>
        p.property (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlhs :
      ((PMF.uniformOfFintype (Fin C → Fin m → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map fun u =>
          O.cosetEncodeMat seed keys (fun c i => if hi : i ∈ Q then vals c i else u c ⟨i, hi⟩)
            r) =
        (PMF.uniformOfFintype ({p : Fin C × Fin n // p ∉ Q'} → R)).bind fun u =>
          ((PMF.uniformOfFintype (Fin C → Fin m → R)).map fun r =>
            sMat ((fun p => if hp : p ∈ Q' then vals' p else u ⟨p, hp⟩) - f r) + r).map some := by
    have hrew : ∀ r, (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map (fun u =>
        O.cosetEncodeMat seed keys (fun c i => if hi : i ∈ Q then vals c i else u c ⟨i, hi⟩) r) =
      (PMF.uniformOfFintype ({p : Fin C × Fin n // p ∉ Q'} → R)).map fun u =>
        O.cosetEncodeMat seed keys (fun c i => if hi : i ∈ Q then vals c i else eu u c ⟨i, hi⟩) r :=
      fun r => by relabel_uniform eu with u
    simp_rw [hrew]
    pmf_swap with u r
    simp only [cosetEncodeMat, hok, ↓reduceDIte, cosetEncode]
    have hcol : ∀ c, (fun i => (if hi : i ∈ Q then vals c i else eu u c ⟨i, hi⟩) -
        (O.okvsOfSeed seed).decode (r c) (keys i)) =
        fun i => ((fun p => if hp : p ∈ Q' then vals' p else u ⟨p, hp⟩) - f r) (c, i) := by
      intro c; funext i
      by_cases hi : i ∈ Q <;> simp [hi, Q', vals', eu, f, decodeMatAddHom]
    simp only [hcol, hs, Option.map_some, Option.get_some]
    exact congrArg (fun x => PMF.pure (some x)) (funext fun c => add_comm (r c) _)
  let eT : {T : Fin C → Fin m → R // ∀ p ∈ Q', f T p = vals' p} ≃
      {T : Fin C → Fin m → R //
        ∀ c, ∀ i ∈ Q, (O.okvsOfSeed seed).decode (T c) (keys i) = vals c i} :=
    Equiv.subtypeEquivRight fun T =>
      ⟨fun h c i hi => h (c, i) (Finset.mem_product.mpr ⟨Finset.mem_univ c, hi⟩),
       fun h p hp => h p.1 p.2 (Finset.mem_product.mp hp).2⟩
  have : Nonempty {T : Fin C → Fin m → R // ∀ p ∈ Q', f T p = vals' p} :=
    ⟨⟨sMat vals', fun p _ => congrFun (hsMat_ri vals') p⟩⟩
  have : Nonempty {T : Fin C → Fin m → R //
      ∀ c, ∀ i ∈ Q, (O.okvsOfSeed seed).decode (T c) (keys i) = vals c i} :=
    O.cosetEncodeMat_subset_nonempty Q hok
  rw [hlhs, hfib]
  relabel_uniform eT

/-- For an admissible seed (`hok : (O.detEncode seed keys 0).isSome`), under a uniform additive pad
`pad` and uniform coset mask `r`, the OKVS matrix `O.cosetEncodeMat seed keys (vals + pad) r` is
uniformly distributed and determines `pad` via `decode T - vals`. -/
theorem cosetEncodeMat_joint_uniform (O : SeededLinearOKVS K R Seed n m) {C : ℕ} (seed : Seed)
    (keys : Fin n → K) (vals : Fin n → Fin C → R) (hok : (O.detEncode seed keys 0).isSome) :
    ((PMF.uniformOfFintype (Fin n → Fin C → R)).bind fun pad =>
      (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun r =>
        (O.cosetEncodeMat seed keys (fun col i => vals i col + pad i col) r, pad)) =
      (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun T =>
        (some T, fun i col => (O.okvsOfSeed seed).decode (T col) (keys i) - vals i col) := by
  classical
  obtain ⟨s, hs⟩ := O.exists_section hok
  let f : (Fin C → Fin m → R) → (Fin C → Fin n → R) :=
    fun T col i => (O.okvsOfSeed seed).decode (T col) (keys i)
  let sMat : (Fin C → Fin n → R) → (Fin C → Fin m → R) := fun w col => s (w col)
  have hf_add : ∀ T₁ T₂, f (T₁ + T₂) = f T₁ + f T₂ := fun T₁ T₂ =>
    funext fun col => funext fun i => (O.okvsOfSeed seed).decode_add (T₁ col) (T₂ col) (keys i)
  have hfs : ∀ w, f (sMat w) = w := fun w =>
    funext fun col => funext fun i =>
      O.detEncode_correct seed keys (w col) (s (w col)) (hs (w col)) i
  let ePad : (Fin n → Fin C → R) ≃ (Fin C → Fin n → R) :=
    { toFun := fun pad col i => vals i col + pad i col
      invFun := fun w i col => w col i - vals i col
      left_inv := fun pad => funext fun i => funext fun col => add_sub_cancel_left _ _
      right_inv := fun w => funext fun col => funext fun i => add_sub_cancel _ _ }
  have hstep1 :
      ((PMF.uniformOfFintype (Fin n → Fin C → R)).bind fun pad =>
        (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun r =>
          (O.cosetEncodeMat seed keys (fun col i => vals i col + pad i col) r, pad)) =
      ((PMF.uniformOfFintype (Fin C → Fin n → R)).bind fun w =>
        (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun r =>
          sMat (w - f r) + r).map fun T =>
        (some T, fun i col => f T col i - vals i col) := by
    simp only [PMF.map_bind, PMF.map_comp]
    relabel_uniform ePad with pad
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    have hT : O.cosetEncodeMat seed keys (fun col i => vals i col + pad i col) r =
        some (sMat (ePad pad - f r) + r) := by
      simp only [cosetEncodeMat, hok, ↓reduceDIte, cosetEncode]
      refine congrArg some (funext fun col => ?_)
      change (Option.map (r col + ·) (O.detEncode seed keys (ePad pad col - f r col))).get _ =
        s (ePad pad col - f r col) + r col
      simp [hs, add_comm]
    have hfT : f (sMat (ePad pad - f r) + r) = ePad pad := by rw [hf_add, hfs, sub_add_cancel]
    simp only [Function.comp_def, hT, hfT]
    exact Prod.ext rfl (ePad.left_inv pad).symm
  rw [hstep1, PMF.uniformOfFintype_bind_shifted_add_uniform f sMat]

private theorem cosetEncode_uniform_of_uniform (O : SeededLinearOKVS K R Seed n m) (seed : Seed)
    (keys : Fin n → K) (hok : (O.detEncode seed keys 0).isSome) :
    ((PMF.uniformOfFintype (Fin m → R)).bind fun r =>
      (PMF.uniformOfFintype (Fin n → R)).map fun vals =>
        O.cosetEncode seed keys vals r) =
      (PMF.uniformOfFintype (Fin m → R)).map some := by
  obtain ⟨s, hs⟩ := O.exists_section hok
  have hbase := congrArg (PMF.map some)
    (PMF.uniformOfFintype_bind_shifted_add_uniform
      (fun r : Fin m → R => fun i : Fin n => (O.okvsOfSeed seed).decode r (keys i)) s)
  rw [PMF.map_bind] at hbase
  rw [← hbase]
  pmf_swap with vals r
  simp only [cosetEncode, show (fun i => vals i - (O.okvsOfSeed seed).decode r (keys i)) =
      vals - fun i => (O.okvsOfSeed seed).decode r (keys i) from rfl,
    hs, Option.map_some, add_comm]

/-- **Seeded obliviousness**: sampling `seed ← O.seedDist`, a uniform mask `r : Fin m → R`, and
uniform values `vals : Fin n → R` makes `(seed, cosetEncode seed keys vals r)` statistically
`O.failBound`-close (`CloseTo`) to `(seed, some T)` with independent uniform `T : Fin m → R`. -/
theorem closeTo_cosetEncode_uniform (O : SeededLinearOKVS K R Seed n m)
    (keys : Fin n → K) (hinj : Function.Injective keys) :
    CloseTo
      (O.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin m → R)).bind fun r =>
          (PMF.uniformOfFintype (Fin n → R)).map fun vals =>
            (seed, O.cosetEncode seed keys vals r))
      (O.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin m → R)).map fun T => (seed, some T))
      O.failBound := by
  simpa only [add_zero] using
    O.closeTo_seedDist_bind_le_failBound keys hinj _ _ 0 fun seed hok => by
    have hpair := congrArg (PMF.map (seed, ·)) (O.cosetEncode_uniform_of_uniform seed keys hok)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hpair
    rw [hpair]
    exact CloseTo.refl _

end CosetUniformity

section Instances

/-- Generic constructor for `SeededLinearOKVS` over any ring `R` from any seeded `LinearOKVS`
family whose row-matrix surjectivity failure probability on injective keys is at most
`failBound`. -/
@[expose] noncomputable def ofFailBound {K R Seed : Type*} [Ring R] {n m : ℕ}
    (seedDist : PMF Seed) (okvsOfSeed : Seed → LinearOKVS K R m) (failBound : ℝ≥0∞)
    (hfail : ∀ keys : Fin n → K, Function.Injective keys →
      seedDist.toOuterMeasure {s | ¬ Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec} ≤
        failBound) :
    SeededLinearOKVS K R Seed n m where
  seedDist := seedDist
  okvsOfSeed := okvsOfSeed
  detEncode := fun s keys vals =>
    open Classical in
    if Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec then
      some (rightInvOrZero ((okvsOfSeed s).rowMatrix keys) *ᵥ vals)
    else
      none
  detEncode_isSome_indep := fun s keys vals => by
    classical
    by_cases hs : Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec <;> simp [hs]
  detEncode_correct := fun s keys vals T henc i => by
    classical
    split_ifs at henc with hs
    · cases henc
      change ((okvsOfSeed s).rowMatrix keys *ᵥ
        (rightInvOrZero ((okvsOfSeed s).rowMatrix keys) *ᵥ vals)) i = vals i
      rw [Matrix.mulVec_mulVec,
        mul_rightInvOrZero (mulVec_surjective_iff_exists_right_inverse.mp hs), Matrix.one_mulVec]
  failBound := failBound
  encode_fail_le := fun keys hinj => by
    classical
    have hset : {s : Seed | (if Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec then
        some (rightInvOrZero ((okvsOfSeed s).rowMatrix keys) *ᵥ 0) else none).isNone} =
        {s | ¬ Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec} := by
      ext s
      by_cases hs : Function.Surjective ((okvsOfSeed s).rowMatrix keys).mulVec <;> simp [hs]
    rw [hset]
    exact hfail keys hinj

/-- Concrete zero-failure `SeededLinearOKVS` instantiated from `vandermondeOKVS F m` for `n ≤ m`. -/
@[expose] noncomputable def ofVandermonde (F : Type*) [Field F] {n m : ℕ} (hnm : n ≤ m) :
    SeededLinearOKVS F F Unit n m :=
  ofFailBound (PMF.pure ()) (fun _ => vandermondeOKVS F m) 0 fun keys hinj => by
    have hs : Function.Surjective ((vandermondeOKVS F m).rowMatrix keys).mulVec :=
      mulVec_surjective_iff_exists_right_inverse.mpr (vandermondeOKVS_exists_rightInv hinj hnm)
    simp [hs]

/-- Concrete seeded, fallible `SeededLinearOKVS` instantiated from `sparseOKVS` and
`sparseOKVS_failProb_le`: draws uniformly random key weights `w : K → Fin m → F` as the seed and
fails on injective keys with probability at most `n / |F|`. The hypothesis `hmatch` is required for
every injective key list `keys`, so support maps that admit a left-perfect matching only with high
probability are not covered. -/
@[expose] noncomputable def ofSparse {K F : Type*} [Field F] [Fintype F] [Fintype K]
    [DecidableEq K] {n m : ℕ} (hashSet : K → Finset (Fin m))
    (hmatch : ∀ keys : Fin n → K, Function.Injective keys →
      HasLeftPerfectMatching (hashSet ∘ keys)) :
    SeededLinearOKVS K F (K → Fin m → F) n m :=
  ofFailBound (PMF.uniformOfFintype (K → Fin m → F)) (sparseOKVS hashSet)
    ((n : ℝ≥0∞) / Fintype.card F) fun keys hinj =>
      sparseOKVS_failProb_le hashSet hinj (hmatch keys hinj)

end Instances

end SeededLinearOKVS

end Cslib.Crypto.OKVS
