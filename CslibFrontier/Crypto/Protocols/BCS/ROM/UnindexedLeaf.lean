/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.SuppCases

/-!
# Un-indexed salted leaf framing, nonce collisions, and lazy-RO overlay for BCS

When a BCS-style Merkle commitment hashes salted leaves as `H(nonce || col)` without a column
index or explicit domain-separation prefix tag, hiding and domain separation rely on fixed-width
length separation between leaf preimages and internal-node or public-symbol preimages.

This file provides four building blocks in the two-channel BCS lazy random-oracle model
(`CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol`):

1. **Fixed-width framing and length separation**: `FixedWidthEncoder`, `fintypeFixedWidthEncoder`
   (built from `BitString.equivFin`), raw concatenation `encUnindexedLeaf`, joint injectivity in
   `(nonce, col)`, and disjointness from raw `l ++ r` and delimited `encProd encBits encBits (l, r)`
   internal-node preimages via `Encoding.length_encProd`.
2. **Inter-column leaf-collision bound in `ℝ≥0∞`**: `unindexedLeaf_collision_prob_le` specializes
   `Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le` to bound the
   collision probability of `fun i => encUnindexedLeaf colEnc (nu i) (cols i)` by
   `C(|ι|, 2) / 2 ^ nonceBits`, even when all column payloads are equal.
3. **Un-indexed lazy-RO hidden-overlay bound**: `closeTo_runWith_unindexedOverlayBCS` shows that
   overlaying `|U|` hidden Merkle-channel entries keyed by per-column nonce-injective keys (no
   column index required) shifts any `q_MT`-query distinguisher (with unbounded Fiat–Shamir queries)
   by at most `q_MT * |U| / |Nonce|`, specializing to `q_MT * (|I| - t) / |Nonce|` outside an opened
   set of size at least `t` (`closeTo_runWith_unindexedOverlay_unopened`).
4. **Length-separated Merkle safety**: `LengthSafeMT` tracks oracle programs on `MerkleHashSpec`
   that avoid queries of length `leafLen` and preserve `σ`-bit cached digests, proved for
   `merkleParentsProg`, `merkleRootFromLvlProg`, `merklePathLoopProg`, `merkleRootProg`, and
   `merklePathProg` on any oracle table whose encoded leaves all have length `≠ leafLen`.

These are information-theoretic bounds in the lazy random-oracle model; evaluation cost is tracked
only by `bcsMTCost` query counts. The framing and overlay lemmas are original supporting results
for salted-leaf BCS compilation (see [BenSassonChiesaSpooner2016] (locator not verified) and
[ChiesaYogev2024], Chapter 25, Section 25.1 Construction 25.1.1, printed pp. 274-275 / PDF
pp. 290-291, and Section 25.2 Theorem 25.2.1, printed p. 278 / PDF p. 294, which uses indexed
Merkle trees `MT_i`; un-indexed length-separated salted-leaf framing is original to this
library).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.FixedWidthEncoder`,
  `Cslib.Crypto.Protocols.BCS.fintypeFixedWidthEncoder`: injective fixed-length bit-list encoders.
* `Cslib.Crypto.Protocols.BCS.encUnindexedLeaf`: tagless, un-indexed `nonce || col` leaf preimage.
* `Cslib.Crypto.Protocols.BCS.cacheOverlay`, `Cslib.Crypto.Protocols.BCS.idxCache`: partial-cache
  overlay and indexed partial cache.
* `Cslib.Crypto.Protocols.BCS.LengthSafeMT`: length-based Merkle-channel safety predicate.
* `Cslib.Crypto.Protocols.BCS.merkleRootFromLvlProg`: depth-`d` Merkle root from pre-hashed leaf
  digests.

## Main results

* `Cslib.Crypto.Protocols.BCS.encUnindexedLeaf_inj`,
  `Cslib.Crypto.Protocols.BCS.encUnindexedLeaf_ne_rawNode`,
  `Cslib.Crypto.Protocols.BCS.encUnindexedLeaf_ne_encProdNode`: injectivity and length separation.
* `Cslib.Crypto.Protocols.BCS.unindexedLeaf_collision_prob_le`: leaf-preimage birthday collision
  bound in `ℝ≥0∞`.
* `Cslib.Crypto.Protocols.BCS.unindexed_nonce_hit_prob_le`,
  `Cslib.Crypto.Protocols.BCS.closeTo_runWith_unindexedOverlayBCS`,
  `Cslib.Crypto.Protocols.BCS.closeTo_runWith_unindexedOverlay_unopened`: hidden-overlay `CloseTo`
  bounds.
* `Cslib.Crypto.Protocols.BCS.idxCache_split`,
  `Cslib.Crypto.Protocols.BCS.lengthSafeMT_merkleParentsProg`,
  `Cslib.Crypto.Protocols.BCS.lengthSafeMT_merkleRootFromLvlProg`,
  `Cslib.Crypto.Protocols.BCS.lengthSafeMT_merklePathLoopProg`,
  `Cslib.Crypto.Protocols.BCS.lengthSafeMT_merkleRootProg`,
  `Cslib.Crypto.Protocols.BCS.lengthSafeMT_merklePathProg`: cache splitting and Merkle safety.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 25, Section 25.1 Construction 25.1.1 (printed pp. 274-275,
  PDF pp. 290-291) and Section 25.2 Theorem 25.2.1 (printed p. 278, PDF p. 294; uses indexed
  Merkle trees `MT_i`, whereas un-indexed salted-leaf framing is a library adaptation).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open Cslib.OracleComp Cslib.RandomOracle Turing.MultiTapeTM
open scoped ENNReal BigOperators

/-! ### Fixed-width framing and length separation -/

section LengthSeparation

/-- Fixed-width injective bit-list encoder of exact output length `width`. -/
structure FixedWidthEncoder (α : Type*) (width : ℕ) where
  /-- Encode a value into a bit list of length `width`. -/
  encode : α → List Bool
  /-- Every encoded value has exact bit length `width`. -/
  encode_length : ∀ a, (encode a).length = width
  /-- The encoding map is injective. -/
  encode_injective : Function.Injective encode

/-- Canonical fixed-width injective encoder for any finite type of cardinality at most
`2 ^ width`, routing through `BitString.equivFin`. -/
@[expose] noncomputable def fintypeFixedWidthEncoder (α : Type*) [Fintype α] (width : ℕ)
    (hw : Fintype.card α ≤ 2 ^ width) : FixedWidthEncoder α width where
  encode a :=
    List.ofFn ((BitString.equivFin width).symm (Fin.castLE hw (Fintype.equivFin α a)))
  encode_length _ := List.length_ofFn
  encode_injective _ _ h :=
    (Fintype.equivFin α).injective
      (Fin.castLE_injective hw ((BitString.equivFin width).symm.injective (List.ofFn_injective h)))

/-- Raw un-indexed, tagless salted leaf preimage `nonce || enc(col)` (no column index and no
domain-separation prefix bits). -/
@[expose] def encUnindexedLeaf {Col : Type*} {nonceBits colBits : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (nonce : BitString nonceBits) (col : Col) :
    List Bool :=
  List.ofFn nonce ++ colEnc.encode col

/-- Exact bit length of an un-indexed salted leaf preimage `nonce || enc(col)`. -/
@[simp] theorem encUnindexedLeaf_length {Col : Type*} {nonceBits colBits : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (nonce : BitString nonceBits) (col : Col) :
    (encUnindexedLeaf colEnc nonce col).length = nonceBits + colBits := by
  simp only [encUnindexedLeaf, List.length_append, List.length_ofFn, colEnc.encode_length]

/-- `encUnindexedLeaf` is jointly injective in `(nonce, col)`. -/
theorem encUnindexedLeaf_inj {Col : Type*} {nonceBits colBits : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) {nu₁ nu₂ : BitString nonceBits} {c₁ c₂ : Col}
    (h : encUnindexedLeaf colEnc nu₁ c₁ = encUnindexedLeaf colEnc nu₂ c₂) :
    nu₁ = nu₂ ∧ c₁ = c₂ := by
  obtain ⟨hnu, hc⟩ := List.append_inj h (by simp only [List.length_ofFn])
  exact ⟨List.ofFn_injective hnu, colEnc.encode_injective hc⟩

/-- Whenever per-column nonces are pairwise distinct, un-indexed leaf keys are pairwise distinct
even if all column payloads `cols i` are equal. -/
theorem encUnindexedLeaf_injective_of_nonce_inj {ι Col : Type*} {nonceBits colBits : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (cols : ι → Col)
    {nu : ι → BitString nonceBits} (hnu : Function.Injective nu) :
    Function.Injective (fun i => encUnindexedLeaf colEnc (nu i) (cols i)) :=
  fun _ _ h => hnu (encUnindexedLeaf_inj colEnc h).1

/-- Any bit string whose length differs from `nonceBits + colBits` is distinct from every
un-indexed leaf preimage. -/
theorem encUnindexedLeaf_ne_of_length_ne {Col : Type*} {nonceBits colBits : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (nonce : BitString nonceBits) (col : Col)
    {msg : List Bool} (hlen : msg.length ≠ nonceBits + colBits) :
    encUnindexedLeaf colEnc nonce col ≠ msg :=
  fun h => hlen (h ▸ encUnindexedLeaf_length colEnc nonce col)

/-- Length separation against raw concatenated internal Merkle nodes `l ++ r` of length `2 * σ`. -/
theorem encUnindexedLeaf_ne_rawNode {Col : Type*} {nonceBits colBits σ : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (hsep : 2 * σ ≠ nonceBits + colBits)
    (nonce : BitString nonceBits) (col : Col) {l r : List Bool}
    (hl : l.length = σ) (hr : r.length = σ) :
    encUnindexedLeaf colEnc nonce col ≠ l ++ r :=
  encUnindexedLeaf_ne_of_length_ne colEnc nonce col (by
    rw [List.length_append, hl, hr]; omega)

/-- Length separation against `merkleParentsProg` internal-node preimages of length `3 * σ + 1`. -/
theorem encUnindexedLeaf_ne_encProdNode {Col : Type*} {nonceBits colBits σ : ℕ}
    (colEnc : FixedWidthEncoder Col colBits) (hsep : nonceBits + colBits ≠ 3 * σ + 1)
    (nonce : BitString nonceBits) (col : Col) {l r : List Bool}
    (hl : l.length = σ) (hr : r.length = σ) :
    encUnindexedLeaf colEnc nonce col ≠ encProd encBits encBits (l, r) :=
  encUnindexedLeaf_ne_of_length_ne colEnc nonce col (by enc_len [hl, hr])

end LengthSeparation

/-! ### Inter-column leaf-collision probability -/

section NonceCollision

/-- For any column family `cols` (including all-equal constant columns), two distinct indices
produce the same un-indexed leaf preimage `nonce || enc(col)` with probability at most
`C(|ι|, 2) / 2 ^ nonceBits`. -/
theorem unindexedLeaf_collision_prob_le {ι Col : Type*} [Fintype ι] [DecidableEq ι]
    {nonceBits colBits : ℕ} (colEnc : FixedWidthEncoder Col colBits) (cols : ι → Col) :
    (PMF.uniformOfFintype (ι → BitString nonceBits)).toOuterMeasure
        {nu | ¬ Function.Injective (fun i => encUnindexedLeaf colEnc (nu i) (cols i))} ≤
      ((Fintype.card ι).choose 2 : ℝ≥0∞) / 2 ^ nonceBits := by
  have hsub : {nu : ι → BitString nonceBits |
        ¬ Function.Injective (fun i => encUnindexedLeaf colEnc (nu i) (cols i))} ⊆
      {nu | ¬ Function.Injective nu} :=
    fun _ hbad hinj => hbad (encUnindexedLeaf_injective_of_nonce_inj colEnc cols hinj)
  refine (MeasureTheory.measure_mono hsub).trans ?_
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    toOuterMeasure_not_injective_uniformOfFintype_le ι (BitString nonceBits)

end NonceCollision

/-! ### Un-indexed lazy-RO overlay bound -/

section UnindexedOverlay

universe u in
/-- Overlay partial cache `ov` on top of base cache `c` (`ov` takes precedence when `some`). -/
@[expose] def cacheOverlay {ι : Type u} {spec : ι → Type u} (c ov : Cache spec) : Cache spec :=
  fun q => (ov q).or (c q)

/-- Answering a query outside the support of `ov` commutes with `cacheOverlay`. -/
private theorem answer_cacheOverlay_of_none {ι : Type} [DecidableEq ι] {spec : ι → Type}
    (dist : (q : ι) → PMF (spec q)) (c ov : Cache spec) {q : ι} (hq : ov q = none) :
    answer dist q (cacheOverlay c ov) =
      (answer dist q c).map fun p => (p.1, cacheOverlay p.2 ov) := by
  have hlook : cacheOverlay c ov q = c q := by simp only [cacheOverlay, hq, Option.none_or]
  cases hc : c q with
  | some v =>
    rw [answer_of_some dist _ q v (hlook.trans hc), answer_of_some dist c q v hc, PMF.pure_map]
  | none =>
    rw [answer_of_none dist _ q (hlook.trans hc), answer_of_none dist c q hc, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun q' => ?_))
    rcases eq_or_ne q' q with rfl | h
    · simp only [Function.comp_apply, Function.update_self, cacheOverlay, hq, Option.none_or]
    · simp only [Function.comp_apply, Function.update_of_ne h, cacheOverlay]

universe u in
/-- Partial cache storing an indexed key-value family `(ks i, vs i)`. -/
@[expose] noncomputable def idxCache {ι : Type*} {Query Value : Type u}
    (ks : ι → Query) (vs : ι → Value) : Cache (fun _ : Query => Value) :=
  Function.extend ks (some ∘ vs) (fun _ => none)

universe u in
/-- `idxCache` returns `none` on any key outside the range of `ks`. -/
theorem idxCache_eq_none {ι : Type*} {Query Value : Type u}
    {ks : ι → Query} {vs : ι → Value} {q : Query}
    (h : ¬ ∃ i, ks i = q) : idxCache ks vs q = none :=
  Function.extend_apply' _ _ _ h

universe u in
/-- `idxCache` returns `some (vs i)` at `ks i` whenever `ks` is injective. -/
theorem idxCache_self {ι : Type*} {Query Value : Type u}
    {ks : ι → Query} {vs : ι → Value}
    (hinj : Function.Injective ks) (i : ι) : idxCache ks vs (ks i) = some (vs i) :=
  hinj.extend_apply (some ∘ vs) (fun _ => none) i

universe u in
/-- Any `some v` entry returned by `idxCache ks vs` comes from some index `i` with `ks i = q` and
`vs i = v` (no injectivity assumption required). -/
theorem idxCache_eq_some {ι : Type*} {Query Value : Type u}
    {ks : ι → Query} {vs : ι → Value} {q : Query} {v : Value}
    (h : idxCache ks vs q = some v) : ∃ i, ks i = q ∧ vs i = v := by
  classical
  rw [idxCache, Function.extend_def] at h
  split_ifs at h with hex
  exact ⟨hex.choose, hex.choose_spec, Option.some.inj h⟩

universe u in
/-- Split an injective `idxCache` into an opened subset `S` and a hidden complement overlay. -/
theorem idxCache_split {ι : Type*} {Query Value : Type u}
    (S : Finset ι) (ks : ι → Query) (vs : ι → Value)
    (hinj : Function.Injective ks) :
    idxCache ks vs = cacheOverlay
      (idxCache (fun s : ↥S => ks s.val) (fun s : ↥S => vs s.val))
      (idxCache (fun u : {i : ι // i ∉ S} => ks u.val) (fun u => vs u.val)) := by
  funext q
  dsimp only [cacheOverlay]
  by_cases hex : ∃ i : ι, ks i = q
  · rcases hex with ⟨i, rfl⟩
    rw [idxCache_self hinj i]
    by_cases hi : i ∈ S
    · rw [idxCache_eq_none (fun ⟨u, hu⟩ => u.property (hinj hu ▸ hi)), Option.none_or,
        idxCache_self (fun _ _ h => Subtype.ext (hinj h)) (⟨i, hi⟩ : ↥S)]
    · rw [idxCache_self (fun _ _ h => Subtype.ext (hinj h))
        (⟨i, hi⟩ : {j : ι // j ∉ S}), Option.some_or]
  · rw [idxCache_eq_none hex, idxCache_eq_none (fun ⟨u, hu⟩ => hex ⟨u.val, hu⟩),
      idxCache_eq_none (fun ⟨s, hs⟩ => hex ⟨s.val, hs⟩), Option.none_or]

/-- Single-query hit probability for un-indexed salted keys: assuming only per-column injectivity
in the nonce (so distinct columns may share the same payload), any fixed query `msg` hits some
hidden column `u : U` with probability at most `|U| / |Nonce|`. -/
theorem unindexed_nonce_hit_prob_le {U Nonce Query : Type*} [Fintype U] [DecidableEq U]
    [Fintype Nonce] [Nonempty Nonce]
    (key : U → Nonce → Query) (hkinj : ∀ u, Function.Injective (key u)) (msg : Query) :
    (PMF.uniformOfFintype (U → Nonce)).toOuterMeasure {nu | ∃ u : U, key u (nu u) = msg} ≤
      (Fintype.card U : ℝ≥0∞) / Fintype.card Nonce := by
  classical
  have hcov : {nu : U → Nonce | ∃ u : U, key u (nu u) = msg} ⊆
      ⋃ u ∈ (Finset.univ : Finset U), {nu : U → Nonce | key u (nu u) = msg} :=
    fun _ ⟨u, hu⟩ => Set.mem_biUnion (Finset.mem_univ u) hu
  refine (MeasureTheory.measure_mono hcov).trans <|
    (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
  have hterm (u : U) (_ : u ∈ (Finset.univ : Finset U)) :
      (PMF.uniformOfFintype (U → Nonce)).toOuterMeasure {nu | key u (nu u) = msg} ≤
        (Fintype.card Nonce : ℝ≥0∞)⁻¹ := by
    by_cases hex : ∃ r₀, key u r₀ = msg
    · obtain ⟨r₀, hr₀⟩ := hex
      have hset : {nu : U → Nonce | key u (nu u) = msg} = {nu | r₀ = nu u} :=
        Set.ext fun nu => ⟨fun h => hkinj u (hr₀.trans h.symm),
          fun h => (congrArg (key u) (show r₀ = nu u from h)).symm.trans hr₀⟩
      rw [hset, ← bind_pure_decide_apply_true]
      exact (eval_uniformOfFintype_pi_eq_const u r₀).le
    · have hemp : {nu : U → Nonce | key u (nu u) = msg} = ∅ :=
        Set.eq_empty_of_forall_notMem fun nu hu => hex ⟨nu u, hu⟩
      rw [hemp, MeasureTheory.measure_empty]
      exact zero_le
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

/-- **Un-indexed post-proof-adaptive hidden-leaf overlay bound**: overlaying `|U|` hidden
Merkle-channel entries keyed by per-column nonce-injective keys (without column indices) shifts any
`q_MT`-query distinguisher (with unbounded Fiat–Shamir queries) by at most
`q_MT * |U| / |Nonce|`. -/
theorem closeTo_runWith_unindexedOverlayBCS {Stmt Chal U Nonce β : Type} [DecidableEq Stmt]
    [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] [Fintype U] [DecidableEq U]
    [Fintype Nonce] [Nonempty Nonce] {σ q_MT : ℕ}
    (key : U → Nonce → List Bool) (hkinj : ∀ u, Function.Injective (key u))
    (val : U → List Bool)
    {D : OracleComp (BCSROMSpec Stmt Chal) β} (hMT : IsCostBounded bcsMTCost D q_MT)
    (c : Cache (BCSROMSpec Stmt Chal)) :
    CloseTo
      ((PMF.uniformOfFintype (U → Nonce)).bind fun nu =>
        (runWith (answer (bcsOracleDist Stmt Chal σ)) D
          (cacheOverlay c (Cache.sum (idxCache (fun u => key u (nu u)) val)
            (fun _ => none)))).map Prod.fst)
      ((runWith (answer (bcsOracleDist Stmt Chal σ)) D c).map Prod.fst)
      (((q_MT * Fintype.card U : ℕ) : ℝ≥0∞) / Fintype.card Nonce) := by
  let ovOf (nu : U → Nonce) : Cache (BCSROMSpec Stmt Chal) :=
    Cache.sum (idxCache (fun u => key u (nu u)) val) (fun _ => none)
  induction hMT generalizing c with
  | pure a Q =>
    simp only [runWith_pure, PMF.pure_map, PMF.bind_const]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont Q _ ih =>
    cases q with
    | inr fsq =>
      change CloseTo
        ((PMF.uniformOfFintype _).bind fun nu =>
          (runWith (answer (bcsOracleDist Stmt Chal σ)) (query (.inr fsq) >>= cont)
            (cacheOverlay c (ovOf nu))).map Prod.fst)
        ((runWith (answer (bcsOracleDist Stmt Chal σ)) (query (.inr fsq) >>= cont) c).map Prod.fst)
        (((Q * Fintype.card U : ℕ) : ℝ≥0∞) / Fintype.card Nonce)
      simp only [runWith_bind, runWith_query, PMF.map_bind]
      simp_rw [fun nu => answer_cacheOverlay_of_none (bcsOracleDist Stmt Chal σ) c (ovOf nu)
        (q := .inr fsq) rfl, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm]
      exact CloseTo.bind_right _ fun p _ => ih p.1 p.2
    | inl msg =>
      change CloseTo
        ((PMF.uniformOfFintype _).bind fun nu =>
          (runWith (answer (bcsOracleDist Stmt Chal σ)) (query (.inl msg) >>= cont)
            (cacheOverlay c (ovOf nu))).map Prod.fst)
        ((runWith (answer (bcsOracleDist Stmt Chal σ)) (query (.inl msg) >>= cont) c).map Prod.fst)
        ((((Q + 1) * Fintype.card U : ℕ) : ℝ≥0∞) / Fintype.card Nonce)
      simp only [runWith_bind, runWith_query, PMF.map_bind]
      let lhs (nu : U → Nonce) : PMF β :=
        (answer (bcsOracleDist Stmt Chal σ) (.inl msg) (cacheOverlay c (ovOf nu))).bind fun p =>
          (runWith (answer (bcsOracleDist Stmt Chal σ)) (cont p.1) p.2).map Prod.fst
      let mid (nu : U → Nonce) : PMF β :=
        (answer (bcsOracleDist Stmt Chal σ) (.inl msg) c).bind fun p =>
          (runWith (answer (bcsOracleDist Stmt Chal σ)) (cont p.1)
            (cacheOverlay p.2 (ovOf nu))).map Prod.fst
      have h1 : CloseTo ((PMF.uniformOfFintype _).bind lhs) ((PMF.uniformOfFintype _).bind mid)
          ((Fintype.card U : ℝ≥0∞) / Fintype.card Nonce) := by
        until_bad {nu | ∃ u, key u (nu u) = msg} using unindexed_nonce_hit_prob_le key hkinj msg
        intro nu _ hnu
        dsimp only [lhs, mid]
        rw [answer_cacheOverlay_of_none _ c (ovOf nu) (q := .inl msg) (idxCache_eq_none hnu),
          PMF.bind_map, Function.comp_def]
      refine (h1.trans (δ := ((Q * Fintype.card U : ℕ) : ℝ≥0∞) / Fintype.card Nonce) ?_).mono
        (le_of_eq ?_)
      · dsimp only [mid]
        rw [PMF.bind_comm]
        exact CloseTo.bind_right _ fun p _ => ih p.1 p.2
      · rw [Nat.succ_mul, Nat.add_comm, Nat.cast_add, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, add_mul]

/-- Un-indexed overlay bound specialized to the unopened columns outside an opened set
`S : Finset I` of cardinality at least `t`, giving error at most `q_MT * (|I| - t) / |Nonce|`. -/
theorem closeTo_runWith_unindexedOverlay_unopened {Stmt Chal I Nonce β : Type} [DecidableEq Stmt]
    [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] [Fintype I] [DecidableEq I]
    [Fintype Nonce] [Nonempty Nonce] {t σ q_MT : ℕ}
    (S : Finset I) (hS : t ≤ S.card)
    (key : {i : I // i ∉ S} → Nonce → List Bool)
    (hkinj : ∀ u, Function.Injective (key u))
    (val : {i : I // i ∉ S} → List Bool)
    {D : OracleComp (BCSROMSpec Stmt Chal) β} (hMT : IsCostBounded bcsMTCost D q_MT)
    (c : Cache (BCSROMSpec Stmt Chal)) :
    CloseTo
      ((PMF.uniformOfFintype ({i : I // i ∉ S} → Nonce)).bind fun nu =>
        (runWith (answer (bcsOracleDist Stmt Chal σ)) D
          (cacheOverlay c (Cache.sum (idxCache (fun u => key u (nu u)) val)
            (fun _ => none)))).map Prod.fst)
      ((runWith (answer (bcsOracleDist Stmt Chal σ)) D c).map Prod.fst)
      (((q_MT * (Fintype.card I - t) : ℕ) : ℝ≥0∞) / Fintype.card Nonce) := by
  refine (closeTo_runWith_unindexedOverlayBCS key hkinj val hMT c).mono ?_
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  exact ENNReal.div_le_div_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_left q_MT (Nat.sub_le_sub_left hS _))) _

end UnindexedOverlay

/-! ### Length-separated Merkle safety -/

section LengthSafeMT

/-- Length-based Merkle-channel safety: `P` commutes with any overlay supported solely on queries
of length `leafLen`, ensures `post` on its output, and preserves the invariant that every cached
digest has length `σ`. -/
@[expose] def LengthSafeMT {α : Type} (σ leafLen : ℕ) (P : OracleComp MerkleHashSpec α)
    (post : α → Prop) : Prop :=
  ∀ (c : Cache MerkleHashSpec), (∀ q v, c q = some v → v.length = σ) →
    (∀ ov : Cache MerkleHashSpec, (∀ q, (ov q).isSome → q.length = leafLen) →
      runWith (answer (fun _ => BitString.uniformList σ)) P (cacheOverlay c ov) =
        (runWith (answer (fun _ => BitString.uniformList σ)) P c).map
          fun p => (p.1, cacheOverlay p.2 ov)) ∧
    (∀ a c', (a, c') ∈ (runWith (answer (fun _ => BitString.uniformList σ)) P c).support →
      post a ∧ ∀ q v, c' q = some v → v.length = σ)

/-- `pure` satisfies `LengthSafeMT` whenever its value satisfies `post`. -/
theorem lengthSafeMT_pure {α : Type} {σ leafLen : ℕ} {a : α} {post : α → Prop} (ha : post a) :
    LengthSafeMT σ leafLen (pure a) post := fun _ hc =>
  ⟨fun _ _ => by simp only [runWith_pure, PMF.pure_map], fun _ _ hm => by
    supp_cases hm [runWith_pure] with ⟨rfl, rfl⟩
    exact ⟨ha, hc⟩⟩

/-- Querying any message of length `≠ leafLen` satisfies `LengthSafeMT` and returns a `σ`-bit
digest. -/
theorem lengthSafeMT_query {σ leafLen : ℕ} {q : List Bool} (hq : q.length ≠ leafLen) :
    LengthSafeMT σ leafLen (OracleComp.query q) (fun v => v.length = σ) := fun c hc => by
  refine ⟨fun ov hov => ?_, fun a c' hm => ?_⟩
  · have hn : ov q = none := by
      cases h : ov q with
      | none => rfl
      | some _ => exact absurd (hov q (by simp [h])) hq
    simp only [runWith_query, answer_cacheOverlay_of_none _ c ov hn]
  · rw [runWith_query] at hm
    cases hl : c q with
    | some v =>
      supp_cases hm [answer_of_some _ c q v hl] with ⟨rfl, rfl⟩
      exact ⟨hc q a hl, hc⟩
    | none =>
      supp_cases hm [answer_of_none _ c q hl] with ⟨v, hv, rfl, rfl⟩
      have hvl := BitString.length_of_mem_support_uniformList hv
      refine ⟨hvl, fun q' v' h' => ?_⟩
      rcases eq_or_ne q' q with rfl | hqq
      · rw [Function.update_self] at h'
        exact Option.some.inj h' ▸ hvl
      · rw [Function.update_of_ne hqq] at h'
        exact hc q' v' h'

/-- `LengthSafeMT` is closed under monadic bind. -/
theorem lengthSafeMT_bind {α β : Type} {σ leafLen : ℕ} {P : OracleComp MerkleHashSpec α}
    {f : α → OracleComp MerkleHashSpec β} {p₁ : α → Prop} {p₂ : β → Prop}
    (hP : LengthSafeMT σ leafLen P p₁) (hf : ∀ a, p₁ a → LengthSafeMT σ leafLen (f a) p₂) :
    LengthSafeMT σ leafLen (P >>= f) p₂ := fun c hc => by
  rcases hP c hc with ⟨hPov, hPsp⟩
  refine ⟨fun ov hov => ?_, fun b c'' hm => ?_⟩
  · rw [runWith_bind, runWith_bind, PMF.map_bind, hPov ov hov, PMF.bind_map]
    exact bind_congr_on_support _ _ _ fun ⟨a, c'⟩ hm =>
      ((hf a (hPsp a c' hm).1) c' (hPsp a c' hm).2).1 ov hov
  · supp_cases hm [runWith_bind] with ⟨⟨a, c'⟩, hm₁, hm₂⟩
    exact ((hf a (hPsp a c' hm₁).1) c' (hPsp a c' hm₁).2).2 b c'' hm₂

/-- `LengthSafeMT` is closed under `List.mapM`. -/
theorem lengthSafeMT_mapM {α β : Type} {σ leafLen : ℕ} {f : α → OracleComp MerkleHashSpec β}
    {p : β → Prop} : ∀ (xs : List α), (∀ x ∈ xs, LengthSafeMT σ leafLen (f x) p) →
      LengthSafeMT σ leafLen (xs.mapM f) (fun ys => ∀ y ∈ ys, p y)
  | [], _ => by rw [List.mapM_nil]; exact lengthSafeMT_pure fun _ h => nomatch h
  | x :: xs, hf => by
    rw [List.mapM_cons]
    exact lengthSafeMT_bind (hf x List.mem_cons_self) fun _ hy =>
      lengthSafeMT_bind (lengthSafeMT_mapM xs fun z hz => hf z (List.mem_cons_of_mem _ hz))
        fun _ hys => lengthSafeMT_pure fun w hw =>
          (List.mem_cons.mp hw).elim (fun h => h ▸ hy) (hys w)

/-- `merkleParentsProg` avoids length-`leafLen` queries whenever `leafLen ≠ 3 * σ + 1`. -/
theorem lengthSafeMT_merkleParentsProg {σ leafLen : ℕ} (hsep : leafLen ≠ 3 * σ + 1)
    {lvl : List (List Bool)} (hl : ∀ x ∈ lvl, x.length = σ) :
    LengthSafeMT σ leafLen (merkleParentsProg lvl) (fun ys => ∀ y ∈ ys, y.length = σ) :=
  lengthSafeMT_mapM _ fun i hi => by
    have hlt : i < lvl.length / 2 := List.mem_range.mp hi
    have hget (k : ℕ) (hk : k < lvl.length) : (lvl.getD k []).length = σ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hl _ (List.getElem_mem _)
    exact lengthSafeMT_query (by
      enc_len [hget (2 * i) (by omega), hget (2 * i + 1) (by omega)])

/-- Compute a depth-`d` Merkle root from an already-hashed leaf level `lvl`. -/
@[expose] def merkleRootFromLvlProg :
    ℕ → List (List Bool) → OracleComp MerkleHashSpec (List Bool)
  | 0, lvl => pure (lvl.headD [])
  | d + 1, lvl => do
    let parents ← merkleParentsProg lvl
    merkleRootFromLvlProg d parents

/-- Pure-oracle semantics of `merkleRootFromLvlProg`. -/
theorem evalPure_merkleRootFromLvlProg (h : List Bool → List Bool) :
    ∀ d lvl, evalPure h (merkleRootFromLvlProg d lvl) =
      ((merkleParents (fun _ => h) [])^[d] lvl).headD []
  | 0, _ => rfl
  | d + 1, lvl => by
    simp only [merkleRootFromLvlProg, evalPure_bind, evalPure_merkleParentsProg,
      evalPure_merkleRootFromLvlProg h d, Function.iterate_succ_apply]

/-- `merkleRootFromLvlProg` satisfies `LengthSafeMT` on any length-`σ` leaf level. -/
theorem lengthSafeMT_merkleRootFromLvlProg {σ leafLen : ℕ} (hsep : leafLen ≠ 3 * σ + 1) :
    ∀ d {lvl : List (List Bool)}, (∀ x ∈ lvl, x.length = σ) →
      LengthSafeMT σ leafLen (merkleRootFromLvlProg d lvl) (fun _ => True)
  | 0, _, _ => lengthSafeMT_pure trivial
  | d + 1, _, hl =>
    lengthSafeMT_bind (lengthSafeMT_merkleParentsProg hsep hl) fun _ hp =>
      lengthSafeMT_merkleRootFromLvlProg hsep d hp

/-- `merklePathLoopProg` satisfies `LengthSafeMT` on any length-`σ` level. -/
theorem lengthSafeMT_merklePathLoopProg {σ leafLen : ℕ} (hsep : leafLen ≠ 3 * σ + 1) :
    ∀ d (st : List (List Bool) × ℕ × List (List Bool)), (∀ x ∈ st.1, x.length = σ) →
      LengthSafeMT σ leafLen (merklePathLoopProg d st) (fun _ => True)
  | 0, _, _ => lengthSafeMT_pure trivial
  | d + 1, (lvl, _, _), hl =>
    lengthSafeMT_bind (lengthSafeMT_bind (lengthSafeMT_merkleParentsProg hsep (lvl := lvl) hl)
      fun _ hp => lengthSafeMT_pure (post := fun s : List (List Bool) × ℕ × List (List Bool) =>
        ∀ x ∈ s.1, x.length = σ) hp) fun st' hs' =>
      lengthSafeMT_merklePathLoopProg hsep d st' hs'

/-- `merkleLeafLevelProg` on an oracle table whose encoded leaves all have length `≠ leafLen`
satisfies `LengthSafeMT`. -/
private theorem lengthSafeMT_oracleLeaves {Sym : Type} {σ leafLen d : ℕ}
    (enc : Sym → List Bool) (π : OracleTable d Sym)
    (hπ : ∀ i, (enc (π i)).length ≠ leafLen) :
    LengthSafeMT σ leafLen (merkleLeafLevelProg (oracleLeaves enc d π))
      (fun ys => ∀ y ∈ ys, y.length = σ) :=
  lengthSafeMT_mapM _ fun i hi => by
    rw [clog_length_oracleLeaves] at hi
    rw [getD_oracleLeaves enc d π ⟨i, List.mem_range.mp hi⟩]
    exact lengthSafeMT_query (hπ _)

/-- `merkleLevelProg` on an oracle table whose encoded leaves all have length `≠ leafLen`
satisfies `LengthSafeMT` at every level. -/
private theorem lengthSafeMT_merkleLevelProg {Sym : Type} {σ leafLen d : ℕ}
    (hsep : leafLen ≠ 3 * σ + 1) (enc : Sym → List Bool) (π : OracleTable d Sym)
    (hπ : ∀ i, (enc (π i)).length ≠ leafLen) : ∀ j,
    LengthSafeMT σ leafLen (merkleLevelProg (oracleLeaves enc d π) j)
      (fun ys => ∀ y ∈ ys, y.length = σ)
  | 0 => lengthSafeMT_oracleLeaves enc π hπ
  | j + 1 => lengthSafeMT_bind (lengthSafeMT_merkleLevelProg hsep enc π hπ j) fun _ hp =>
      lengthSafeMT_merkleParentsProg hsep hp

/-- `merkleRootProg` on an oracle table whose encoded leaves all have length `≠ leafLen` satisfies
`LengthSafeMT`. -/
theorem lengthSafeMT_merkleRootProg {Sym : Type} {σ leafLen d : ℕ} (hsep : leafLen ≠ 3 * σ + 1)
    (enc : Sym → List Bool) (π : OracleTable d Sym)
    (hπ : ∀ i, (enc (π i)).length ≠ leafLen) :
    LengthSafeMT σ leafLen (merkleRootProg (oracleLeaves enc d π)) (fun _ => True) :=
  lengthSafeMT_bind (lengthSafeMT_merkleLevelProg hsep enc π hπ _) fun _ _ =>
    lengthSafeMT_pure trivial

/-- `merklePathProg` on an oracle table whose encoded leaves all have length `≠ leafLen` satisfies
`LengthSafeMT`. -/
theorem lengthSafeMT_merklePathProg {Sym : Type} {σ leafLen d : ℕ} (hsep : leafLen ≠ 3 * σ + 1)
    (enc : Sym → List Bool) (π : OracleTable d Sym)
    (hπ : ∀ i, (enc (π i)).length ≠ leafLen) (i : ℕ) :
    LengthSafeMT σ leafLen (merklePathProg (oracleLeaves enc d π) i) (fun _ => True) :=
  lengthSafeMT_bind (lengthSafeMT_oracleLeaves enc π hπ) fun lvl hl =>
    lengthSafeMT_bind (lengthSafeMT_merklePathLoopProg hsep _ (lvl, i, []) hl) fun _ _ =>
      lengthSafeMT_pure trivial

end LengthSafeMT

/-! ### Concrete non-vacuity witness -/

-- Non-vacuity witness for un-indexed leaf collision and length separation: two constant `Unit`
-- columns encoded with `colBits = 3` and `nonceBits = 2` (total leaf length `5`, separated from
-- both raw `2`-bit and delimited `4`-bit `σ = 1` internal nodes) collide with probability strictly
-- between `0` and `1`, bounded by `1 / 4`.
private example :
    let colEnc := fintypeFixedWidthEncoder Unit 3 (by decide)
    let prob := (PMF.uniformOfFintype (Fin 2 → BitString 2)).toOuterMeasure
      {nu | ¬ Function.Injective (fun i => encUnindexedLeaf colEnc (nu i) ())}
    0 < prob ∧ prob ≤ (1 : ℝ≥0∞) / 4 ∧ (1 : ℝ≥0∞) / 4 < 1 ∧
      (∀ (nu : BitString 2) (l r : List Bool), l.length = 1 → r.length = 1 →
        encUnindexedLeaf colEnc nu () ≠ l ++ r ∧
        encUnindexedLeaf colEnc nu () ≠ encProd encBits encBits (l, r)) := by
  intro colEnc prob
  refine ⟨?_, ?_, ?_, fun nu l r hl hr =>
    ⟨encUnindexedLeaf_ne_rawNode colEnc (σ := 1) (by omega) nu () hl hr,
     encUnindexedLeaf_ne_encProdNode colEnc (σ := 1) (by omega) nu () hl hr⟩⟩
  · have hsub : {nu : Fin 2 → BitString 2 | ¬ Function.Injective nu} ⊆
        {nu | ¬ Function.Injective (fun i => encUnindexedLeaf colEnc (nu i) ())} :=
      fun _ hnu hinj => hnu fun _ _ hij => hinj (by simp [hij])
    exact (toOuterMeasure_not_injective_uniformOfFintype_pos (Fin 2) (BitString 2)
      (by simp)).trans_le (MeasureTheory.measure_mono hsub)
  · have h := unindexedLeaf_collision_prob_le (ι := Fin 2) (nonceBits := 2) colEnc (fun _ => ())
    simp only [Fintype.card_fin, Nat.choose_self, Nat.cast_one] at h
    exact h.trans_eq (by norm_num)
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num

end Cslib.Crypto.Protocols.BCS
