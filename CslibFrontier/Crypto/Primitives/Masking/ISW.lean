/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Masking.Basic
public import CslibFrontier.Crypto.Primitives.Masking.Composition

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Non-Adaptive Finite-Ring ISW Masking Gadget Abstractions

This module formalizes intermediate **non-adaptive, glitch-free, distribution-level (`PMF`)**
probing-security steps for additive masking gadgets of arbitrary order `t` (`t + 1` shares) over any
finite commutative group or ring `F`, motivated by the Ishai–Sahai–Wagner masking constructions,
together with a checked single-probe attack (`Game.advantage = 1`) on a gadget that recombines the
unmasked product `decode a * decode b` internally.

All security theorems here are intermediate non-adaptive steps rather than registered published
adaptive or hardware-glitch-extended endpoints (adaptive and glitch-extended extensions and endpoint
registration are tracked in `#18294`). Specifically, `RefreshWire.partialSum` and
`MulWire.partialSum` accumulate row columns `j ≤ k` left-to-right in fixed index order, and no
separate `-r p` negation wire is exposed alongside `rand p` over non-characteristic-2 rings.

* **Sharewise masked addition (`maskedAdd`)**: deterministic sharewise addition over
  `[AddCommMonoid F]`. Exact correctness (`maskedAdd_correct`) and non-adaptive `t`-PINI for every
  masking order `d` and probe bound `t` (`maskedAdd_isTPINI`).
* **ISW-style mask refresh (`iswRefresh`)**: pairwise fresh masking over
  `[AddCommGroup F] [Fintype F]` using `PairIdx d` random masks `r_{i, j}` (`i < j`). Exact
  correctness (`decode_iswRefresh`) and intermediate non-adaptive, glitch-free `t`-SNI for arbitrary
  order `t` (`iswRefresh_isTSNI`, motivated by Barthe et al.; adaptive and glitch-extended endpoints
  are tracked in `#18294`).
* **ISW-style masked multiplication (`iswMul`)**: arbitrary-order `t` masked multiplication over any
  `[CommRing F] [Fintype F]` exposing input wires `a_i`, `b_i`, cross-products `a_i * b_j`, random
  masks `r_{i, j}`, intermediate masked terms `r_{i, j} + a_i * b_j`, full masked cross-terms
  `z_{i, j} = (r_{i, j} + a_i * b_j) + a_j * b_i`, and left-to-right row partial sums
  `partialSum i k` (with no separate `-r_{i, j}` negation wire over non-characteristic-2 rings).
  Exact correctness (`decode_iswMul`) and intermediate non-adaptive, glitch-free `t`-SNI
  (`iswMul_isTSNI`, motivated by Ishai–Sahai–Wagner and Barthe et al.; adaptive and glitch-extended
  endpoints are tracked in `#18294`).
* **Refresh-protected masked squaring (`iswSquare`)**: wires `iswRefresh` and `iswMul` through
  `BinaryGadget.fanoutWithRefresh`, giving non-adaptive `t`-SNI (`iswSquare_isTSNI`) and
  non-adaptive `t`-probing security (`iswSquare_isTProbingSecure`) with exact squaring correctness
  (`decode_iswSquare`).
* **Checked negative attack witness (`brokenMul`)**: a functionally correct masked multiplication
  gadget whose output shares alone are uniformly distributed (`brokenMul_outputDist`), yet which
  recombines the unmasked product `decode a * decode b` internally on
  `BrokenMulWire.unmaskedProd` before re-sharing. A single internal probe (`t = 1`) distinguishes
  secret `0` from secret `1` with exact `Game.advantage = 1` (`brokenMul_attack_advantage_one`),
  refuting `1`-probing security (`not_brokenMul_isTProbingSecure`).

## Main definitions

* `Cslib.Crypto.Primitives.Masking.PairIdx`: strictly ordered pairs `(lo, hi)` of share indices.
* `Cslib.Crypto.Primitives.Masking.AddWire`, `Cslib.Crypto.Primitives.Masking.maskedAdd`:
  sharewise masked addition gadget.
* `Cslib.Crypto.Primitives.Masking.RefreshWire`, `Cslib.Crypto.Primitives.Masking.iswRefreshOutput`,
  `Cslib.Crypto.Primitives.Masking.iswRefresh`: ISW-style pairwise mask refresh gadget.
* `Cslib.Crypto.Primitives.Masking.MulWire`, `Cslib.Crypto.Primitives.Masking.iswMulOutput`,
  `Cslib.Crypto.Primitives.Masking.iswMul`: ISW-style masked multiplication gadget.
* `Cslib.Crypto.Primitives.Masking.iswSquare`: refresh-protected `t`-SNI masked squaring gadget.
* `Cslib.Crypto.Primitives.Masking.BrokenMulWire`, `Cslib.Crypto.Primitives.Masking.brokenMul`:
  functionally correct multiplication gadget recombining `decode a * decode b` internally, broken by
  1 probe.

## Main results

* `Cslib.Crypto.Primitives.Masking.maskedAdd_correct`,
  `Cslib.Crypto.Primitives.Masking.maskedAdd_isTPINI`: correctness and non-adaptive `t`-PINI of
  `maskedAdd`.
* `Cslib.Crypto.Primitives.Masking.decode_iswRefresh`,
  `Cslib.Crypto.Primitives.Masking.iswRefresh_isTSNI`: correctness and non-adaptive arbitrary-order
  `t`-SNI step for `iswRefresh`.
* `Cslib.Crypto.Primitives.Masking.decode_iswMul`,
  `Cslib.Crypto.Primitives.Masking.iswMul_isTSNI`: correctness and non-adaptive arbitrary-order
  `t`-SNI step for `iswMul`.
* `Cslib.Crypto.Primitives.Masking.iswSquare_isTSNI`,
  `Cslib.Crypto.Primitives.Masking.iswSquare_isTProbingSecure`,
  `Cslib.Crypto.Primitives.Masking.decode_iswSquare`: composed non-adaptive `t`-SNI masked squaring.
* `Cslib.Crypto.Primitives.Masking.brokenMul_correct`,
  `Cslib.Crypto.Primitives.Masking.brokenMul_attack_advantage_one`,
  `Cslib.Crypto.Primitives.Masking.not_brokenMul_isTProbingSecure`: checked single-probe attack
  with exact `Game.advantage = 1`.

## Background

The definitions and theorems in this module formalize intermediate non-adaptive, glitch-free
finite-ring probing-security steps motivated by the following literature, rather than registered
published endpoints (adaptive and glitch-extended extensions are tracked in `#18294`):

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

open Cslib.Crypto Cslib.Probability

/-! ### Pair indices and shared algebraic/bijection helpers -/

/-- Strictly ordered pair `(lo, hi)` of share indices (`lo < hi`) indexing one fresh random mask
`r_{lo, hi}` in ISW refresh and multiplication gadgets. -/
@[ext]
structure PairIdx (d : ℕ) where
  /-- Smaller share index. -/
  lo : Fin (d + 1)
  /-- Larger share index. -/
  hi : Fin (d + 1)
  /-- Strict ordering `lo < hi`. -/
  lt : lo < hi
deriving DecidableEq

instance instFintypePairIdx (d : ℕ) : Fintype (PairIdx d) :=
  Fintype.ofEquiv { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 }
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.lo, p.hi), p.lt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical ordered pair from two distinct share indices `i ≠ j`. -/
private def mkPair {d : ℕ} (i j : Fin (d + 1)) (hne : i ≠ j) : PairIdx d :=
  if h : i < j then
    ⟨i, j, h⟩
  else
    ⟨j, i, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private theorem mkPair_of_lt {d : ℕ} {i j : Fin (d + 1)} (h : i < j) :
    mkPair i j h.ne = ⟨i, j, h⟩ := by
  simp [mkPair, h]

private theorem mkPair_of_gt {d : ℕ} {i j : Fin (d + 1)} (h : j < i) :
    mkPair i j h.ne' = ⟨j, i, h⟩ := by
  simp [mkPair, not_lt.mpr h.le]

private theorem mkPair_eq_iff {d : ℕ} {i j : Fin (d + 1)} (hne : i ≠ j) (p : PairIdx d) :
    mkPair i j hne = p ↔ (i = p.lo ∧ j = p.hi) ∨ (i = p.hi ∧ j = p.lo) := by
  by_cases h : i < j
  · simp only [mkPair, h, ↓reduceDIte, PairIdx.ext_iff]
    exact ⟨Or.inl, fun hp => hp.elim id fun ⟨h1, h2⟩ => absurd (h1 ▸ h2 ▸ p.lt) h.asymm⟩
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp only [mkPair, h, ↓reduceDIte, PairIdx.ext_iff]
    exact ⟨fun hp => Or.inr ⟨hp.2, hp.1⟩, fun hp => hp.elim
      (fun ⟨h1, h2⟩ => absurd (h1 ▸ h2 ▸ p.lt) hji.asymm) fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

private theorem eq_of_mkPair_eq_pad {d : ℕ} {O_out : Finset (Fin (d + 1))}
    {x y j k : Fin (d + 1)} (hx : x ∈ O_out) (hk : k ∉ O_out)
    (hne₁ : x ≠ j) (hne₂ : y ≠ k) (h : mkPair y k hne₂ = mkPair x j hne₁) :
    y = x ∧ k = j := by
  have h1 := (mkPair_eq_iff hne₂ (mkPair x j hne₁)).mp h
  have h2 := (mkPair_eq_iff hne₁ (mkPair x j hne₁)).mp rfl
  rcases h1 with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · rcases h2 with ⟨hl', hr'⟩ | ⟨hr', hl'⟩
    · exact ⟨hl.trans hl'.symm, hr.trans hr'.symm⟩
    · exact absurd (hr.trans hr'.symm ▸ hx) hk
  · rcases h2 with ⟨hl', hr'⟩ | ⟨hr', hl'⟩
    · exact absurd (hl.trans hl'.symm ▸ hx) hk
    · exact ⟨hr.trans hr'.symm, hl.trans hl'.symm⟩

private theorem sum_lt_eq_sum_pairs {F : Type*} [AddCommMonoid F] {d : ℕ}
    (f : Fin (d + 1) → Fin (d + 1) → F) :
    ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j =
      ∑ p : PairIdx d, f p.lo p.hi := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x hx => ⟨x.1, x.2, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    exact Sigma.ext (congrArg PairIdx.lo h) (heq_of_eq (congrArg PairIdx.hi h))
  · intro p _
    exact ⟨⟨p.lo, p.hi⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.lt⟩⟩, rfl⟩

/-- Double sum over `Fin (d + 1) × Fin (d + 1)` splits into diagonal entries plus paired
off-diagonal sums `f p.lo p.hi + f p.hi p.lo`. -/
private theorem sum_fin_sq_eq_diag_add_pairs {F : Type*} [AddCommMonoid F] {d : ℕ}
    (f : Fin (d + 1) → Fin (d + 1) → F) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), f i j =
      (∑ i : Fin (d + 1), f i i) + ∑ p : PairIdx d, (f p.lo p.hi + f p.hi p.lo) := by
  have hsplit : ∀ i : Fin (d + 1),
      ∑ j : Fin (d + 1), f i j =
        f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdisj : Disjoint (Finset.univ.filter fun j => i < j)
        (Finset.univ.filter fun j => j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl _)
    have hunion : Finset.univ.erase i =
        (Finset.univ.filter fun j => i < j) ∪ (Finset.univ.filter fun j => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_gt_or_lt
    rw [hunion, Finset.sum_union hdisj, add_assoc]
  have hgt : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j =
      ∑ p : PairIdx d, f p.hi p.lo := by
    calc ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if j < i then f i j else 0 := by
            simp only [Finset.sum_filter]
      _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1), if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin (d + 1), ∑ i ∈ Finset.univ.filter (fun i => j < i), f i j := by
            simp only [Finset.sum_filter]
      _ = ∑ p : PairIdx d, f p.hi p.lo := sum_lt_eq_sum_pairs fun j i => f i j
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [add_assoc, sum_lt_eq_sum_pairs, hgt]

/-- Sign involution on an additive commutative group (`true ↦ -x`, `false ↦ x`). -/
private def signed {F : Type*} [AddCommGroup F] (b : Bool) (x : F) : F :=
  if b then -x else x

private theorem signed_signed {F : Type*} [AddCommGroup F] (b : Bool) (x : F) :
    signed b (signed b x) = x := by
  cases b <;> simp [signed]

private theorem card_biUnion_toFinset_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Option β) :
    (s.biUnion fun a => (f a).toFinset).card ≤ s.card :=
  (Finset.card_biUnion_le_card_mul s _ 1 fun a _ => by cases f a <;> simp).trans_eq (mul_one _)

/-- Stage-2 partner selection: whenever `|O_out| + |A| + |P_used| ≤ t`, every index `i` has a
partner `k ∉ O_out ∪ A` whose pair `{i, k}` avoids `P_used`. -/
private theorem exists_pad_partner {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) (hbound : O_out.card + A.card + P_used.card ≤ t)
    (i : Fin (t + 1)) :
    ∃ k : Fin (t + 1), k ∉ O_out ∧ k ∉ A ∧
      ∀ hne : i ≠ k, mkPair i k hne ∉ P_used := by
  let incident : Finset (Fin (t + 1)) :=
    P_used.biUnion fun p =>
      (if p.lo = i then some p.hi else if p.hi = i then some p.lo else none).toFinset
  have hinc : incident.card ≤ P_used.card := card_biUnion_toFinset_le P_used _
  obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), k ∉ O_out ∪ A ∪ incident := by
    finset_card [O_out, A, incident]
  simp only [Finset.mem_union, not_or] at hk
  refine ⟨k, hk.1.1, hk.1.2, fun hne hmem => ?_⟩
  apply hk.2
  refine Finset.mem_biUnion.mpr ⟨mkPair i k hne, hmem, ?_⟩
  by_cases hlt : i < k
  · simp [mkPair_of_lt hlt]
  · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp [mkPair_of_gt hgt, hgt.ne]

/-- Bundled private-pad assignment for output indices `O_out \ A` avoiding `A` and `P_used`. -/
private structure PadAssignment {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) where
  partner : ↥(O_out \ A) → Fin (t + 1)
  not_mem_out : ∀ x, partner x ∉ O_out
  not_mem_rows : ∀ x, partner x ∉ A
  ne_self : ∀ x, x.val ≠ partner x
  pair_not_used : ∀ x, mkPair x.val (partner x) (ne_self x) ∉ P_used

private noncomputable def mkPadAssignment {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) (hbound : O_out.card + A.card + P_used.card ≤ t) :
    PadAssignment O_out A P_used where
  partner x := Classical.choose (exists_pad_partner O_out A P_used hbound x.val)
  not_mem_out x := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).1
  not_mem_rows x := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).2.1
  ne_self x h := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).1
    (h ▸ (Finset.mem_sdiff.mp x.property).1)
  pair_not_used x :=
    (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).2.2 _

private def PadAssignment.padPair {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (x : ↥(O_out \ A)) : PairIdx t :=
  mkPair x.val (P.partner x) (P.ne_self x)

private theorem PadAssignment.padPair_injective {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used) :
    Function.Injective P.padPair := fun x y hxy =>
  Subtype.ext (eq_of_mkPair_eq_pad (Finset.mem_sdiff.mp y.property).1 (P.not_mem_out x)
    (P.ne_self y) (P.ne_self x) hxy).1

private theorem PadAssignment.padPair_nonA {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (y : ↥(O_out \ A)) {q : PairIdx t} (hq : P.padPair y = q) :
    q.lo ∉ A ∧ q.hi ∉ A := by
  have hyA : y.val ∉ A := (Finset.mem_sdiff.mp y.property).2
  have hpkA : P.partner y ∉ A := P.not_mem_rows y
  rcases (mkPair_eq_iff (P.ne_self y) q).mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hyA, h2 ▸ hpkA⟩
  · exact ⟨h2 ▸ hpkA, h1 ▸ hyA⟩

private theorem PadAssignment.nonpad_other {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (x : ↥(O_out \ A)) (j : Fin (t + 1)) (hne : x.val ≠ j) (hjk : j ≠ P.partner x)
    (y : ↥(O_out \ A)) : P.padPair y ≠ mkPair x.val j hne := by
  intro hy
  obtain ⟨hyx, hkj⟩ := eq_of_mkPair_eq_pad (Finset.mem_sdiff.mp x.property).1 (P.not_mem_out y)
    hne (P.ne_self y) hy
  have hyx' : y = x := Subtype.ext hyx
  subst hyx'
  exact hjk hkj.symm

/-- Zero-extended sharing agreeing with `a` on `I` and `0` outside `I`. -/
private def zeroExtend {F : Type*} [Zero F] {d : ℕ} (I : Finset (Fin (d + 1)))
    (aI : ↥I → F) : Sharing F d :=
  fun i => if h : i ∈ I then aI ⟨i, h⟩ else 0

private theorem zeroExtend_restrict_eq {F : Type*} [Zero F] {d : ℕ}
    {I : Finset (Fin (d + 1))} (a : Sharing F d) {i : Fin (d + 1)} (hi : i ∈ I) :
    zeroExtend I (I.restrict a) i = a i := by
  simp [zeroExtend, hi]

/-! ### 1. Sharewise masked addition (`maskedAdd`) -/

/-- Probeable internal wires of sharewise masked addition: individual input shares `a_i`, `b_i`. -/
inductive AddWire (d : ℕ) where
  /-- Wire carrying share `a i` of the first input. -/
  | inA : Fin (d + 1) → AddWire d
  /-- Wire carrying share `b i` of the second input. -/
  | inB : Fin (d + 1) → AddWire d
deriving DecidableEq

/-- Share index touched by an `AddWire`. -/
private def addWireIdx {d : ℕ} : AddWire d → Fin (d + 1)
  | .inA i => i
  | .inB i => i

/-- Deterministic sharewise masked addition gadget over an additive commutative monoid `F`. -/
@[expose] noncomputable def maskedAdd (F : Type*) [AddCommMonoid F] (d : ℕ) :
    BinaryGadget F d (AddWire d) where
  eval a b :=
    PMF.pure ⟨fun
      | .inA i => a i
      | .inB i => b i,
    a + b⟩

/-- Every execution trace of `maskedAdd` decodes to `decode a + decode b`. -/
theorem maskedAdd_correct {F : Type*} [AddCommMonoid F] {d : ℕ} (a b : Sharing F d)
    {tr : GadgetTrace F d (AddWire d)} (htr : tr ∈ ((maskedAdd F d).eval a b).support) :
    decode tr.output = decode a + decode b := by
  simp only [maskedAdd, PMF.support_pure, Set.mem_singleton_iff] at htr
  subst htr
  exact decode_add a b

/-- Sharewise masked addition is `t`-PINI for every masking order `d` and probe bound `t`. -/
theorem maskedAdd_isTPINI (F : Type*) [AddCommMonoid F] (d t : ℕ) :
    (maskedAdd F d).IsTPINI t := by
  intro O_int O_out _
  let S : Finset (Fin (d + 1)) := O_int.image addWireIdx
  refine ⟨S, fun aS bS => PMF.pure
    ⟨fun w => match hw : w.val with
      | .inA i => aS ⟨i, Finset.mem_union_left O_out
          (Finset.mem_image.mpr ⟨.inA i, hw ▸ w.property, rfl⟩)⟩
      | .inB i => bS ⟨i, Finset.mem_union_left O_out
          (Finset.mem_image.mpr ⟨.inB i, hw ▸ w.property, rfl⟩)⟩,
     fun i => aS ⟨i.val, Finset.mem_union_right S i.property⟩ +
       bS ⟨i.val, Finset.mem_union_right S i.property⟩⟩,
    Finset.card_image_le, fun a b => ?_⟩
  simp only [BinaryGadget.observe, maskedAdd, PMF.pure_map]
  congr 1
  ext ⟨w, hw⟩
  · cases w with
    | inA _ => rfl
    | inB _ => rfl
  · rfl

/-! ### 2. ISW mask refresh (`iswRefresh`) -/

/-- Probeable internal wires of the ISW pairwise mask refresh gadget: input shares `a_i`, fresh
random masks `r_{i,j}`, and row partial sums `partialSum i k`. -/
inductive RefreshWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → RefreshWire d
  /-- Fresh random mask `r p` for ordered pair `p = (lo, hi)`. -/
  | rand : PairIdx d → RefreshWire d
  /-- Partial sum of row `i` accumulating columns `j ≤ k`. -/
  | partialSum : Fin (d + 1) → Fin (d + 1) → RefreshWire d
deriving DecidableEq

/-- Entry `(i, j)` of the ISW refresh matrix: `a i` on the diagonal, `-r_{i,j}` for `i < j`,
and `+r_{j,i}` for `j < i`. -/
@[expose] def refreshEntry {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) (i j : Fin (d + 1)) : F :=
  if h : i < j then
    -r ⟨i, j, h⟩
  else if h' : j < i then
    r ⟨j, i, h'⟩
  else
    a i

/-- Output sharing of ISW mask refresh on input `a` with pairwise randomness `r`. -/
@[expose] def iswRefreshOutput {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) : Sharing F d :=
  fun i => ∑ j : Fin (d + 1), refreshEntry a r i j

/-- Full execution trace of `iswRefresh` on input sharing `a` and randomness `r`.
The `partialSum i k` wires model left-to-right row accumulation `∑ j ≤ k` in fixed index order, and
no separate `-r p` negation wire is exposed alongside `rand p` over non-characteristic-2 groups. -/
@[expose] def iswRefreshTrace {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) : GadgetTrace F d (RefreshWire d) where
  wires
    | .inA i => a i
    | .rand p => r p
    | .partialSum i k => ∑ j ∈ Finset.univ.filter (· ≤ k), refreshEntry a r i j
  output := iswRefreshOutput a r

/-- ISW pairwise mask refresh gadget of order `d` over a finite additive commutative group `F`. -/
@[expose] noncomputable def iswRefresh (F : Type*) [AddCommGroup F] [Fintype F] (d : ℕ) :
    UnaryGadget F d (RefreshWire d) where
  eval a := (PMF.uniformOfFintype (PairIdx d → F)).map (iswRefreshTrace a)

/-- Exact correctness of ISW mask refresh for all inputs and all randomness: the output sharing
decodes to `decode a`. -/
theorem decode_iswRefresh {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) :
    decode (iswRefreshOutput a r) = decode a := by
  unfold decode iswRefreshOutput
  rw [sum_fin_sq_eq_diag_add_pairs (refreshEntry a r)]
  have hdiag : ∀ i : Fin (d + 1), refreshEntry a r i i = a i := fun i => by
    simp [refreshEntry]
  have hpairs : ∀ p : PairIdx d, refreshEntry a r p.lo p.hi + refreshEntry a r p.hi p.lo = 0 :=
    fun p => by
      simp [refreshEntry, p.lt, not_lt.mpr p.lt.le]
  simp [hdiag, hpairs]

/-- Every execution trace of `iswRefresh` decodes to `decode a`. -/
theorem iswRefresh_correct {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (a : Sharing F d) {tr : GadgetTrace F d (RefreshWire d)}
    (htr : tr ∈ ((iswRefresh F d).eval a).support) :
    decode tr.output = decode a := by
  simp only [iswRefresh, PMF.mem_support_map_iff] at htr
  obtain ⟨r, _, rfl⟩ := htr
  exact decode_iswRefresh a r

private theorem iswRefreshOutput_zero_add {F : Type*} [AddCommGroup F] {d : ℕ}
    (r₁ r₂ : PairIdx d → F) (i : Fin (d + 1)) :
    iswRefreshOutput 0 (r₁ + r₂) i = iswRefreshOutput 0 r₁ i + iswRefreshOutput 0 r₂ i := by
  simp only [iswRefreshOutput, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold refreshEntry
  split_ifs <;> simp [Pi.add_apply, add_comm]

private theorem iswRefreshOutput_eq_zero_add {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) (i : Fin (d + 1)) :
    iswRefreshOutput a r i = iswRefreshOutput 0 r i + iswRefreshOutput a 0 i := by
  simp only [iswRefreshOutput, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold refreshEntry
  split_ifs <;> simp

private theorem refreshEntry_zero_eq_signed {F : Type*} [AddCommGroup F] {d : ℕ}
    (r : PairIdx d → F) {i k : Fin (d + 1)} (hne : i ≠ k) :
    refreshEntry 0 r i k = signed (decide (i < k)) (r (mkPair i k hne)) := by
  by_cases hlt : i < k
  · simp [refreshEntry, hlt, signed, mkPair_of_lt hlt]
  · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp [refreshEntry, hlt, hgt, signed, mkPair_of_gt hgt]

/-- Shared Stage-2 private-pad relabeling used by both `iswRefresh_isTSNI` and `iswMul_isTSNI`:
given a coordinatewise Stage-1 shift `shift` preserving probed internal wires and `A`-row outputs
whenever `r'` agrees with `r + shift` on `A`-incident and `P_used` pairs, adds a private-pad
offset supported on `O_out \ A` so all output shares in `O_out` match as well. -/
private theorem observe_eq_of_iswPad {F : Type*} [AddCommGroup F] [Fintype F]
    {t : ℕ} {Wire : Type*}
    (tr₁ tr₂ : (PairIdx t → F) → GadgetTrace F t Wire)
    (O_int : Finset Wire) (O_out A : Finset (Fin (t + 1))) (P_used : Finset (PairIdx t))
    (hbound : O_out.card + A.card + P_used.card ≤ t)
    (shift : PairIdx t → F) (out₁ out₂ : Fin (t + 1) → F)
    (hout₁ : ∀ r i, (tr₁ r).output i = iswRefreshOutput 0 r i + out₁ i)
    (hout₂ : ∀ r i, (tr₂ r).output i = iswRefreshOutput 0 r i + out₂ i)
    (hwire : ∀ r r' (w : Wire), w ∈ O_int →
      (∀ q, q.lo ∈ A ∨ q.hi ∈ A ∨ q ∈ P_used → r' q = r q + shift q) →
      (tr₁ r).wires w = (tr₂ r').wires w)
    (houtA : ∀ r r' (i : Fin (t + 1)), i ∈ A →
      (∀ q, q.lo ∈ A ∨ q.hi ∈ A ∨ q ∈ P_used → r' q = r q + shift q) →
      (tr₁ r).output i = (tr₂ r').output i) :
    ((PMF.uniformOfFintype (PairIdx t → F)).map tr₁).map (GadgetTrace.observe O_int O_out) =
      ((PMF.uniformOfFintype (PairIdx t → F)).map tr₂).map (GadgetTrace.observe O_int O_out) := by
  classical
  let P := mkPadAssignment O_out A P_used hbound
  let padDelta : PairIdx t → F := Function.extend P.padPair
    (fun x => signed (decide (x.val < P.partner x))
      (out₁ x.val - out₂ x.val - iswRefreshOutput 0 shift x.val)) 0
  have hnonpad : ∀ q, (∀ y, P.padPair y ≠ q) → padDelta q = 0 := fun q hq =>
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hq y hy
  have hkeep : ∀ r q, q.lo ∈ A ∨ q.hi ∈ A ∨ q ∈ P_used →
      (r + (shift + padDelta)) q = r q + shift q := by
    intro r q hq
    have hpad0 : padDelta q = 0 := hnonpad q fun y hy => by
      rcases hq with hlo | hhi | hp
      · exact (P.padPair_nonA y hy).1 hlo
      · exact (P.padPair_nonA y hy).2 hhi
      · exact P.pair_not_used y (show P.padPair y ∈ P_used from hy ▸ hp)
    simp [Pi.add_apply, hpad0]
  relabel_uniform (Equiv.addRight (shift + padDelta)) with r
  apply ProbeView.ext
  · funext ⟨w, hw⟩
    exact hwire r (r + (shift + padDelta)) w hw (hkeep r)
  · funext ⟨i, hi⟩
    by_cases hiA : i ∈ A
    · exact houtA r (r + (shift + padDelta)) i hiA (hkeep r)
    · let x : ↥(O_out \ A) := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiA⟩⟩
      change (tr₁ r).output x.val = (tr₂ (r + (shift + padDelta))).output x.val
      rw [hout₁, hout₂, iswRefreshOutput_zero_add, iswRefreshOutput_zero_add]
      have hpadSum : iswRefreshOutput 0 padDelta x.val =
          out₁ x.val - out₂ x.val - iswRefreshOutput 0 shift x.val := by
        rw [iswRefreshOutput, Finset.sum_eq_single (P.partner x)]
        · rw [refreshEntry_zero_eq_signed padDelta (P.ne_self x)]
          change signed _ (padDelta (P.padPair x)) = _
          dsimp only [padDelta]
          rw [P.padPair_injective.extend_apply, signed_signed]
        · intro j _ hjk
          by_cases hlt : x.val < j
          · simp [refreshEntry, hlt,
              hnonpad _ (by simpa only [mkPair_of_lt hlt] using P.nonpad_other x j hlt.ne hjk)]
          · by_cases hgt : j < x.val
            · simp [refreshEntry, hlt, hgt,
                hnonpad _ (by simpa only [mkPair_of_gt hgt] using P.nonpad_other x j hgt.ne' hjk)]
            · simp [refreshEntry, hlt, hgt]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hpadSum]
      abel

/-- Intermediate non-adaptive, glitch-free `t`-SNI probing-security step for `iswRefresh` over any
finite additive commutative group `F` and arbitrary masking order `t` (motivated by Barthe et al.;
not a registered adaptive or glitch-extended endpoint, tracked in `#18294`). Uses left-to-right
`partialSum` accumulation and exposes `rand p` without a separate `-r p` negation wire over
non-characteristic-2 groups. -/
theorem iswRefresh_isTSNI (F : Type*) [AddCommGroup F] [Fintype F] (t : ℕ) :
    (iswRefresh F t).IsTSNI t := by
  intro O_int O_out hle
  classical
  let isRand : RefreshWire t → Prop := fun | .rand _ => True | _ => False
  let rowOf : RefreshWire t → Option (Fin (t + 1)) := fun | .partialSum i _ => some i | _ => none
  let idxOf : RefreshWire t → Option (Fin (t + 1)) :=
    fun | .inA i => some i | .partialSum i _ => some i | .rand _ => none
  let pairOf : RefreshWire t → Option (PairIdx t) := fun | .rand p => some p | _ => none
  let A : Finset (Fin (t + 1)) :=
    (O_int.filter fun w => ¬ isRand w).biUnion fun w => (rowOf w).toFinset
  let I : Finset (Fin (t + 1)) := O_int.biUnion fun w => (idxOf w).toFinset
  let P_used : Finset (PairIdx t) := (O_int.filter isRand).biUnion fun w => (pairOf w).toFinset
  have hI_card : I.card ≤ O_int.card := card_biUnion_toFinset_le O_int idxOf
  have hAP_card : A.card + P_used.card ≤ O_int.card := by
    have hA : A.card ≤ (O_int.filter fun w => ¬ isRand w).card := card_biUnion_toFinset_le _ rowOf
    have hP : P_used.card ≤ (O_int.filter isRand).card := card_biUnion_toFinset_le _ pairOf
    have hpart := Finset.card_filter_add_card_filter_not (s := O_int) isRand
    omega
  refine ⟨I, fun aI => (iswRefresh F t).observe O_int O_out (zeroExtend I aI), hI_card, fun a => ?_⟩
  let a₀ : Sharing F t := zeroExtend I (I.restrict a)
  have hAI : A ⊆ I := fun i hi => by
    obtain ⟨w, hw, hwi⟩ := Finset.mem_biUnion.mp hi
    refine Finset.mem_biUnion.mpr ⟨w, (Finset.mem_filter.mp hw).1, ?_⟩
    cases w <;> simp_all [rowOf, idxOf]
  have hrowA : ∀ r r' (i j : Fin (t + 1)), i ∈ A →
      (∀ q, q.lo ∈ A ∨ q.hi ∈ A ∨ q ∈ P_used → r' q = r q + 0) →
      refreshEntry a r i j = refreshEntry a₀ r' i j := by
    intro r r' i j hiA hr'
    by_cases hlt : i < j
    · simp [refreshEntry, hlt, hr' ⟨i, j, hlt⟩ (Or.inl hiA)]
    · by_cases hgt : j < i
      · simp [refreshEntry, hlt, hgt, hr' ⟨j, i, hgt⟩ (Or.inr (Or.inl hiA))]
      · simp [refreshEntry, hlt, hgt, a₀, zeroExtend_restrict_eq a (hAI hiA)]
  refine observe_eq_of_iswPad (iswRefreshTrace a) (iswRefreshTrace a₀) O_int O_out A P_used
    (by omega) 0 (iswRefreshOutput a 0) (iswRefreshOutput a₀ 0)
    (iswRefreshOutput_eq_zero_add a) (iswRefreshOutput_eq_zero_add a₀) (fun r r' w hw hr' => ?_)
    (fun r r' i hiA hr' =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hrowA r r' i j hiA hr')
  cases w with
  | inA i =>
    exact (zeroExtend_restrict_eq a (Finset.mem_biUnion.mpr ⟨.inA i, hw, by simp [idxOf]⟩)).symm
  | rand p =>
    have hpP : p ∈ P_used := Finset.mem_biUnion.mpr
      ⟨.rand p, Finset.mem_filter.mpr ⟨hw, trivial⟩, by simp [pairOf]⟩
    simpa [iswRefreshTrace] using (hr' p (Or.inr (Or.inr hpP))).symm
  | partialSum i k =>
    have hiA : i ∈ A := Finset.mem_biUnion.mpr
      ⟨.partialSum i k, Finset.mem_filter.mpr ⟨hw, by simp [isRand]⟩, by simp [rowOf]⟩
    exact Finset.sum_congr (s₁ := Finset.univ.filter (· ≤ k)) rfl fun j _ =>
      hrowA r r' i j hiA hr'

/-! ### 3. ISW masked multiplication (`iswMul`) -/

/-- Probeable internal wires of the ISW masked multiplication gadget for order `d`:
input shares `a_i`, `b_i`, all products `a_i * b_j`, random masks `r_{i,j}`, intermediate
sums `r_{i,j} + a_i * b_j`, masked cross-terms `z_{i,j} = (r_{i,j} + a_i * b_j) + a_j * b_i`,
and every row partial sum `partialSum i k`. -/
inductive MulWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → MulWire d
  /-- Input share `b j`. -/
  | inB : Fin (d + 1) → MulWire d
  /-- Cross or diagonal product `a i * b j`. -/
  | prod : Fin (d + 1) → Fin (d + 1) → MulWire d
  /-- Random mask `r p` for ordered pair `p = (lo, hi)`. -/
  | rand : PairIdx d → MulWire d
  /-- Intermediate masked cross-term `r p + a p.lo * b p.hi`. -/
  | midCross : PairIdx d → MulWire d
  /-- Full masked cross-term `z_p = (r p + a p.lo * b p.hi) + a p.hi * b p.lo`. -/
  | maskedCross : PairIdx d → MulWire d
  /-- Row partial sum accumulating columns `j ≤ k` of row `i`. -/
  | partialSum : Fin (d + 1) → Fin (d + 1) → MulWire d
deriving DecidableEq

/-- Entry `(i, j)` of the ISW multiplication matrix: `a i * b i` on the diagonal, `-r_{i,j}` for
`i < j`, and `z_{j,i} = (r_{j,i} + a j * b i) + a i * b j` for `j < i`. -/
@[expose] def mulEntry {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) (i j : Fin (d + 1)) : F :=
  if h : i < j then
    -r ⟨i, j, h⟩
  else if h' : j < i then
    (r ⟨j, i, h'⟩ + a j * b i) + a i * b j
  else
    a i * b i

/-- Output sharing of ISW masked multiplication on inputs `(a, b)` with pairwise randomness `r`. -/
@[expose] def iswMulOutput {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) : Sharing F d :=
  fun i => ∑ j : Fin (d + 1), mulEntry a b r i j

/-- Full execution trace of `iswMul` on inputs `(a, b)` and randomness `r`.
The `partialSum i k` wires model left-to-right row accumulation `∑ j ≤ k` in fixed index order, and
no separate `-r p` negation wire is exposed alongside `rand p` over non-characteristic-2 rings. -/
@[expose] def iswMulTrace {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) : GadgetTrace F d (MulWire d) where
  wires
    | .inA i => a i
    | .inB j => b j
    | .prod i j => a i * b j
    | .rand p => r p
    | .midCross p => r p + a p.lo * b p.hi
    | .maskedCross p => (r p + a p.lo * b p.hi) + a p.hi * b p.lo
    | .partialSum i k => ∑ j ∈ Finset.univ.filter (· ≤ k), mulEntry a b r i j
  output := iswMulOutput a b r

/-- ISW masked multiplication gadget of order `d` over any finite commutative ring `F`. -/
@[expose] noncomputable def iswMul (F : Type*) [CommRing F] [Fintype F] (d : ℕ) :
    BinaryGadget F d (MulWire d) where
  eval a b := (PMF.uniformOfFintype (PairIdx d → F)).map (iswMulTrace a b)

/-- Exact functional correctness of ISW masked multiplication for all inputs and all randomness:
`decode (iswMulOutput a b r) = decode a * decode b`. -/
theorem decode_iswMul {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) :
    decode (iswMulOutput a b r) = decode a * decode b := by
  unfold decode iswMulOutput
  rw [sum_fin_sq_eq_diag_add_pairs (mulEntry a b r), Finset.sum_mul_sum,
    sum_fin_sq_eq_diag_add_pairs (fun i j => a i * b j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [mulEntry]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mulEntry, p.lt, ↓reduceDIte, not_lt.mpr p.lt.le]
    abel

/-- Every execution trace of `iswMul` decodes to `decode a * decode b`. -/
theorem iswMul_correct {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (a b : Sharing F d) {tr : GadgetTrace F d (MulWire d)}
    (htr : tr ∈ ((iswMul F d).eval a b).support) :
    decode tr.output = decode a * decode b := by
  simp only [iswMul, PMF.mem_support_map_iff] at htr
  obtain ⟨r, _, rfl⟩ := htr
  exact decode_iswMul a b r

/-! #### Two-pass index selection helpers for `iswMul_isTSNI` -/

private def mulPairOf {d : ℕ} : MulWire d → Option (PairIdx d)
  | .rand p => some p
  | .midCross p => some p
  | .maskedCross p => some p
  | _ => none

private def mulRowOf {d : ℕ} : MulWire d → Option (Fin (d + 1))
  | .partialSum i _ => some i
  | _ => none

private def mulSideIdx {d : ℕ} (side : Bool) : MulWire d → Option (Fin (d + 1))
  | .inA i => if !side then some i else none
  | .inB j => if side then some j else none
  | .prod i j => some (if side then j else i)
  | .partialSum i _ => some i
  | _ => none

private def mulPairMask {F : Type*} [CommRing F] {d : ℕ} (a b : Sharing F d) : MulWire d → F
  | .midCross p => a p.lo * b p.hi
  | .maskedCross p => a p.lo * b p.hi + a p.hi * b p.lo
  | _ => 0

private theorem iswMulOutput_eq_zero_add {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) (i : Fin (d + 1)) :
    iswMulOutput a b r i = iswRefreshOutput 0 r i + iswMulOutput a b 0 i := by
  simp only [iswMulOutput, iswRefreshOutput, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mulEntry refreshEntry
  split_ifs <;> simp [add_assoc]

private def mulG₁ {t : ℕ} (O_int : Finset (MulWire t)) : Finset (MulWire t) :=
  O_int.filter fun w => ¬ (mulPairOf w).isSome

private def mulG₂ {t : ℕ} (O_int : Finset (MulWire t)) : Finset (MulWire t) :=
  O_int.filter fun w => (mulPairOf w).isSome

private def mulRows {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  (mulG₁ O_int).biUnion fun w => (mulRowOf w).toFinset

private def mulG₂p {t : ℕ} (O_int : Finset (MulWire t)) (p : PairIdx t) : Finset (MulWire t) :=
  (mulG₂ O_int).filter fun w => mulPairOf w = some p

private def mulExtra {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  Finset.univ.biUnion fun p : PairIdx t =>
    if 2 ≤ (mulG₂p O_int p).card then
      {p.lo, p.hi}
    else if (mulG₂p O_int p).card = 1 then
      if p.lo ∈ mulRows O_int then {p.hi}
      else if p.hi ∈ mulRows O_int then {p.lo}
      else ∅
    else
      ∅

private def mulInputIdx {t : ℕ} (side : Bool) (O_int : Finset (MulWire t)) :
    Finset (Fin (t + 1)) :=
  ((mulG₁ O_int).biUnion fun w => (mulSideIdx side w).toFinset) ∪ mulExtra O_int

private def mulPairUsed {t : ℕ} (O_int : Finset (MulWire t)) : Finset (PairIdx t) :=
  (mulG₂ O_int).biUnion fun w => (mulPairOf w).toFinset

private theorem card_mulExtra_le {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulExtra O_int).card ≤ (mulG₂ O_int).card := by
  have hsum : ∑ p : PairIdx t, (mulG₂p O_int p).card = (mulG₂ O_int).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := mulG₂ O_int)
      (t := Finset.univ.image some) (g := mulPairOf)
    have hfilter : (mulG₂ O_int).filter (fun w => mulPairOf w ∈ Finset.univ.image some) =
        mulG₂ O_int := Finset.filter_true_of_mem fun w hw => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hw).2
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩
    rwa [hfilter, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h
  rw [← hsum]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
  split_ifs with h2 h1 <;> simp [*, Finset.card_le_two.trans]

private theorem card_mulInputIdx_le {t : ℕ} (side : Bool) (O_int : Finset (MulWire t)) :
    (mulInputIdx side O_int).card ≤ O_int.card := by
  have h1 := card_biUnion_toFinset_le (mulG₁ O_int) (mulSideIdx side)
  have h2 := card_mulExtra_le O_int
  have hsplit := Finset.card_filter_add_card_filter_not (s := O_int) fun w => (mulPairOf w).isSome
  dsimp only [mulInputIdx, mulG₁, mulG₂] at *
  finset_card

private theorem mulRows_subset_mulInputIdx {t : ℕ} (side : Bool) (O_int : Finset (MulWire t)) :
    mulRows O_int ⊆ mulInputIdx side O_int :=
  (Finset.biUnion_mono fun w _ => by cases w <;> simp [mulRowOf, mulSideIdx]).trans
    Finset.subset_union_left

private theorem mulPair_covered {t : ℕ} (O_int : Finset (MulWire t)) (p : PairIdx t)
    (hw : 2 ≤ (if p.lo ∈ mulRows O_int then 1 else 0) +
      (if p.hi ∈ mulRows O_int then 1 else 0) + (mulG₂p O_int p).card) (side : Bool) :
    p.lo ∈ mulInputIdx side O_int ∧ p.hi ∈ mulInputIdx side O_int := by
  have hsub := mulRows_subset_mulInputIdx side O_int
  constructor <;> by_cases hlo : p.lo ∈ mulRows O_int <;> by_cases hhi : p.hi ∈ mulRows O_int
  all_goals first
    | exact hsub hlo
    | exact hsub hhi
    | exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, by
        split_ifs at hw ⊢
        all_goals simp_all
        omega⟩)

/-- Stage-1 coordinatewise randomness shift for `iswMul_isTSNI`. -/
private def mulShift₁ {F : Type*} [CommRing F] {t : ℕ}
    (O_int : Finset (MulWire t)) (a b a₀ b₀ : Sharing F t) (p : PairIdx t) : F :=
  if p.lo ∉ mulRows O_int ∧ p.hi ∈ mulRows O_int ∧ (mulG₂p O_int p).card = 0 then
    (a p.lo * b p.hi + a p.hi * b p.lo) - (a₀ p.lo * b₀ p.hi + a₀ p.hi * b₀ p.lo)
  else if p.lo ∉ mulRows O_int ∧ p.hi ∉ mulRows O_int ∧ (mulG₂p O_int p).card = 1 then
    ∑ w ∈ mulG₂p O_int p, (mulPairMask a b w - mulPairMask a₀ b₀ w)
  else
    0

/-- Intermediate non-adaptive, glitch-free `t`-SNI probing-security step for `iswMul` over any
finite commutative ring `F` and arbitrary masking order `t` (motivated by Ishai–Sahai–Wagner and
Barthe et al.; not a registered adaptive or glitch-extended endpoint, tracked in `#18294`). Uses
left-to-right `partialSum` accumulation and exposes `rand p` without a separate `-r p` negation wire
over non-characteristic-2 rings. For any fixed probe sets `(O_int, O_out)` with
`|O_int| + |O_out| ≤ t`, there exist input share index sets `I_a, I_b` of cardinality at most
`|O_int|` and an exact simulator depending only on `(a|_{I_a}, b|_{I_b})`. -/
theorem iswMul_isTSNI (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswMul F t).IsTSNI t := by
  intro O_int O_out hle
  classical
  let A := mulRows O_int
  let I_a := mulInputIdx false O_int
  let I_b := mulInputIdx true O_int
  refine ⟨I_a, I_b, fun aI bI =>
    (iswMul F t).observe O_int O_out (zeroExtend I_a aI) (zeroExtend I_b bI),
    card_mulInputIdx_le false O_int, card_mulInputIdx_le true O_int, fun a b => ?_⟩
  let a₀ : Sharing F t := zeroExtend I_a (I_a.restrict a)
  let b₀ : Sharing F t := zeroExtend I_b (I_b.restrict b)
  let shift := mulShift₁ O_int a b a₀ b₀
  have hcov_eq : ∀ p : PairIdx t,
      2 ≤ (if p.lo ∈ A then 1 else 0) + (if p.hi ∈ A then 1 else 0) + (mulG₂p O_int p).card →
      shift p = 0 ∧ a₀ p.lo = a p.lo ∧ a₀ p.hi = a p.hi ∧ b₀ p.lo = b p.lo ∧ b₀ p.hi = b p.hi := by
    intro p hw
    have ha := mulPair_covered O_int p hw false
    have hb := mulPair_covered O_int p hw true
    have hs : shift p = 0 := by
      dsimp only [shift, mulShift₁, A] at hw ⊢
      grind
    exact ⟨hs, zeroExtend_restrict_eq a ha.1, zeroExtend_restrict_eq a ha.2,
      zeroExtend_restrict_eq b hb.1, zeroExtend_restrict_eq b hb.2⟩
  have hrowA : ∀ r r' (i j : Fin (t + 1)), i ∈ A →
      (∀ q, q.lo ∈ A ∨ q.hi ∈ A ∨ q ∈ mulPairUsed O_int → r' q = r q + shift q) →
      mulEntry a b r i j = mulEntry a₀ b₀ r' i j := by
    intro r r' i j hiA hr'
    by_cases hlt : i < j
    · simp [mulEntry, hlt, hr' ⟨i, j, hlt⟩ (Or.inl hiA), shift, mulShift₁, A, hiA]
    · by_cases hgt : j < i
      · let p : PairIdx t := ⟨j, i, hgt⟩
        simp only [mulEntry, hlt, hgt, ↓reduceDIte, hr' ⟨j, i, hgt⟩ (Or.inr (Or.inl hiA))]
        by_cases h0 : j ∉ A ∧ (mulG₂p O_int p).card = 0
        · rw [show shift p = (a j * b i + a i * b j) - (a₀ j * b₀ i + a₀ i * b₀ j) from
            ite_eq_left ⟨h0.1, hiA, h0.2⟩]
          abel
        · obtain ⟨hs, h1, h2, h3, h4⟩ := hcov_eq p (by grind)
          rw [hs, add_zero, h1, h2, h3, h4]
      · simp only [mulEntry, hlt, hgt, ↓reduceDIte, a₀, b₀, I_a, I_b,
          zeroExtend_restrict_eq a (mulRows_subset_mulInputIdx false O_int hiA),
          zeroExtend_restrict_eq b (mulRows_subset_mulInputIdx true O_int hiA)]
  have hAP : A.card + (mulPairUsed O_int).card ≤ O_int.card := by
    have := card_biUnion_toFinset_le (mulG₁ O_int) mulRowOf
    have := card_biUnion_toFinset_le (mulG₂ O_int) mulPairOf
    have := Finset.card_filter_add_card_filter_not (s := O_int) fun w => (mulPairOf w).isSome
    dsimp only [A, mulRows, mulPairUsed, mulG₁, mulG₂] at *
    omega
  refine observe_eq_of_iswPad (iswMulTrace a b) (iswMulTrace a₀ b₀) O_int O_out A
    (mulPairUsed O_int) (by omega) shift (iswMulOutput a b 0) (iswMulOutput a₀ b₀ 0)
    (iswMulOutput_eq_zero_add a b) (iswMulOutput_eq_zero_add a₀ b₀) (fun r r' w hw hr' => ?_)
    (fun r r' i hiA hr' =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hrowA r r' i j hiA hr')
  by_cases hG₂ : (mulPairOf w).isSome
  · obtain ⟨p, hwp⟩ := Option.isSome_iff_exists.mp hG₂
    have hwGp : w ∈ mulG₂p O_int p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, hG₂⟩, hwp⟩
    have hpU : p ∈ mulPairUsed O_int := Finset.mem_biUnion.mpr
      ⟨w, (Finset.mem_filter.mp hwGp).1, Option.mem_toFinset.mpr hwp⟩
    have htr : ∀ (x y : Sharing F t) (f : PairIdx t → F),
        (iswMulTrace x y f).wires w = f p + mulPairMask x y w := fun x y f => by
      cases w <;> simp_all [mulPairOf, iswMulTrace, mulPairMask, add_assoc]
    rw [htr a b r, htr a₀ b₀ r', hr' p (Or.inr (Or.inr hpU))]
    by_cases h1 : p.lo ∉ A ∧ p.hi ∉ A ∧ (mulG₂p O_int p).card = 1
    · have hsing : mulG₂p O_int p = {w} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1.2.2
        exact (Finset.mem_singleton.mp (hu ▸ hwGp)) ▸ hu
      rw [show shift p = mulPairMask a b w - mulPairMask a₀ b₀ w by
        simp [shift, mulShift₁, A, h1.1, h1.2.1, hsing]]
      abel
    · have hc1 : 1 ≤ (mulG₂p O_int p).card := Finset.one_le_card.mpr ⟨_, hwGp⟩
      obtain ⟨hs, h1', h2', h3', h4'⟩ := hcov_eq p (by grind)
      rw [hs, add_zero]
      cases w <;> simp_all [mulPairOf, mulPairMask]
  · have hmem : ∀ side i, mulSideIdx side w = some i → i ∈ mulInputIdx side O_int := fun side i h =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hw, hG₂⟩, Option.mem_toFinset.mpr h⟩)
    cases w with
    | inA i => exact (zeroExtend_restrict_eq a (hmem false i rfl)).symm
    | inB j => exact (zeroExtend_restrict_eq b (hmem true j rfl)).symm
    | prod i j =>
      simp only [iswMulTrace, a₀, b₀, I_a, I_b,
        zeroExtend_restrict_eq a (hmem false i rfl), zeroExtend_restrict_eq b (hmem true j rfl)]
    | partialSum i k =>
      have hiA : i ∈ A := Finset.mem_biUnion.mpr
        ⟨.partialSum i k, Finset.mem_filter.mpr ⟨hw, hG₂⟩, by simp [mulRowOf]⟩
      exact Finset.sum_congr (s₁ := Finset.univ.filter (· ≤ k)) rfl fun j _ =>
        hrowA r r' i j hiA hr'
    | rand _ | midCross _ | maskedCross _ => simp [mulPairOf] at hG₂

/-! ### 4. Refresh-protected ISW squaring (`iswSquare`) -/

/-- Refresh-protected masked squaring gadget `a ↦ iswMul a (iswRefresh a)` of order `t`. -/
@[expose] noncomputable def iswSquare (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    UnaryGadget F t (SeqWire (RefreshWire t) (MulWire t) t) :=
  (iswMul F t).fanoutWithRefresh (iswRefresh F t)

/-- Intermediate non-adaptive, glitch-free `t`-SNI step for `iswSquare` at arbitrary masking order
`t`. -/
theorem iswSquare_isTSNI (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswSquare F t).IsTSNI t :=
  fanoutWithRefresh_isTSNI (iswRefresh_isTSNI F t) (iswMul_isTSNI F t)

/-- Intermediate non-adaptive, glitch-free `t`-probing security step for `iswSquare` on uniformly
masked inputs. -/
theorem iswSquare_isTProbingSecure (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswSquare F t).IsTProbingSecure t :=
  (iswSquare_isTSNI F t).toIsTNI.probingSecure_of_uniformSharing le_rfl

/-- Every execution trace of `iswSquare` decodes to `decode a * decode a`. -/
theorem decode_iswSquare {F : Type*} [CommRing F] [Fintype F] {t : ℕ} (a : Sharing F t)
    {tr : GadgetTrace F t (SeqWire (RefreshWire t) (MulWire t) t)}
    (htr : tr ∈ ((iswSquare F t).eval a).support) :
    decode tr.output = decode a * decode a := by
  dsimp only [iswSquare, BinaryGadget.fanoutWithRefresh] at htr
  supp_cases htr with ⟨tr₁, htr₁, tr₂, htr₂, rfl⟩
  have h1 := iswRefresh_correct a htr₁
  have h2 := iswMul_correct a tr₁.output htr₂
  simpa only [h1] using h2

/-! ### 5. Checked negative attack witness (`brokenMul`) -/

/-- Probeable wires of `brokenMul`: input shares plus an unmasked product recombination wire. -/
inductive BrokenMulWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → BrokenMulWire d
  /-- Input share `b i`. -/
  | inB : Fin (d + 1) → BrokenMulWire d
  /-- Unmasked recombination wire holding `decode a * decode b` before re-sharing. -/
  | unmaskedProd : BrokenMulWire d
deriving DecidableEq

/-- A functionally correct masked multiplication gadget whose output sharing is perfectly uniform
(`encodeSecret d (decode a * decode b)`), yet which recombines the unmasked product
`decode a * decode b` internally on `BrokenMulWire.unmaskedProd` before re-sharing. -/
@[expose] noncomputable def brokenMul (F : Type*) [CommRing F] [Fintype F] (d : ℕ) :
    BinaryGadget F d (BrokenMulWire d) where
  eval a b :=
    (encodeSecret d (decode a * decode b)).map fun out =>
      ⟨fun
        | .inA i => a i
        | .inB i => b i
        | .unmaskedProd => decode a * decode b,
      out⟩

/-- `brokenMul` is functionally correct for every input sharing pair. -/
theorem brokenMul_correct {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (a b : Sharing F d)
    {tr : GadgetTrace F d (BrokenMulWire d)} (htr : tr ∈ ((brokenMul F d).eval a b).support) :
    decode tr.output = decode a * decode b := by
  simp only [brokenMul, PMF.mem_support_map_iff] at htr
  obtain ⟨out, hout, rfl⟩ := htr
  exact decode_encodeSecret hout

/-- The output sharing of `brokenMul` alone is freshly uniformly distributed. -/
theorem brokenMul_outputDist {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (a b : Sharing F d) :
    (brokenMul F d).outputDist a b = encodeSecret d (decode a * decode b) := by
  simp only [BinaryGadget.outputDist, brokenMul, PMF.map_comp]
  exact PMF.map_id _

/-- **Single-probe attack witness with exact `Game.advantage = 1`**: probing only the single
internal wire `BrokenMulWire.unmaskedProd` (`|O_int| = 1`, `O_out = ∅`) distinguishes secret
`s_a = 1` from `s_a = 0` (with `s_b = 1`) with exact `Cslib.Crypto.Game.advantage = 1` over any
nontrivial finite commutative ring `F` and any masking order `d`. -/
theorem brokenMul_attack_advantage_one (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    [Nontrivial F] (d : ℕ) :
    let O_int : Finset (BrokenMulWire d) := {.unmaskedProd}
    let O_out : Finset (Fin (d + 1)) := ∅
    let D : ProbeView F O_int O_out → Bool :=
      fun view => decide (view.internal ⟨.unmaskedProd, Finset.mem_singleton_self _⟩ = 1)
    Game.advantage
      (((encodeSecret d (1 : F)).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D)
      (((encodeSecret d (0 : F)).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D) = 1 := by
  intro O_int O_out D
  have heval : ∀ s : F,
      (((encodeSecret d s).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D) =
        PMF.pure (decide (s = 1)) := by
    intro s
    have hinner : ∀ a b : Sharing F d,
        ((brokenMul F d).observe O_int O_out a b).map D =
          PMF.pure (decide (decode a * decode b = 1)) := by
      intro a b
      simp only [BinaryGadget.observe, brokenMul, PMF.map_comp]
      have hconst : (D ∘ GadgetTrace.observe O_int O_out ∘ fun out : Sharing F d =>
          ⟨fun | .inA i => a i | .inB i => b i | .unmaskedProd => decode a * decode b, out⟩) =
          Function.const _ (decide (decode a * decode b = 1)) := by
        funext out
        rfl
      rw [hconst, PMF.map_const]
    simp only [PMF.map_bind, hinner]
    have hstep : ∀ a ∈ (encodeSecret d s).support,
        (encodeSecret d (1 : F)).bind (fun b => PMF.pure (decide (decode a * decode b = 1))) =
          PMF.pure (decide (s = 1)) := by
      intro a ha
      have hda : decode a = s := decode_encodeSecret ha
      have hcongr : (encodeSecret d (1 : F)).bind
            (fun b => PMF.pure (decide (decode a * decode b = 1))) =
          (encodeSecret d (1 : F)).bind (fun _ => PMF.pure (decide (s = 1))) := by
        rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
        congr 1 with b hb : 2
        rw [hda, decode_encodeSecret hb, mul_one]
      rw [hcongr, PMF.bind_const]
    rw [← PMF.bindOnSupport_eq_bind]
    have hconst' : (encodeSecret d s).bindOnSupport (fun a _ =>
          (encodeSecret d (1 : F)).bind (fun b => PMF.pure (decide (decode a * decode b = 1)))) =
        (encodeSecret d s).bindOnSupport (fun _ _ => PMF.pure (decide (s = 1))) := by
      congr 1 with a ha : 2
      exact hstep a ha
    rw [hconst', PMF.bindOnSupport_eq_bind, PMF.bind_const]
  rw [heval 1, heval 0]
  simp [Game.advantage, Game.succProbability, one_ne_zero.symm]

/-- Over any nontrivial finite commutative ring `F`, `brokenMul` is not `t`-probing secure for
any `t ≥ 1`. -/
theorem not_brokenMul_isTProbingSecure (F : Type*) [CommRing F] [Fintype F]
    [Nontrivial F] {d t : ℕ} (ht : 1 ≤ t) :
    ¬ (brokenMul F d).IsTProbingSecure t := by
  classical
  intro hsec
  have hzero := hsec.advantage_eq_zero (O_int := {.unmaskedProd}) (O_out := ∅)
    (by simpa using ht)
    (fun view => decide (view.internal ⟨.unmaskedProd, Finset.mem_singleton_self _⟩ = 1))
    (1 : F) (1 : F) (0 : F) (1 : F)
  have hone := brokenMul_attack_advantage_one F d
  rw [hone] at hzero
  exact one_ne_zero hzero

/-! ### 6. Concrete `ZMod 2` (Boolean masking) non-vacuity checks -/

private example : (iswMul (ZMod 2) 2).IsTSNI 2 :=
  iswMul_isTSNI (ZMod 2) 2

private example : (iswMul (ZMod 2) 2).IsTProbingSecure 2 :=
  (iswMul_isTSNI (ZMod 2) 2).toIsTNI.probingSecure_of_uniformSharing le_rfl

private example : (iswSquare (ZMod 2) 2).IsTProbingSecure 2 :=
  iswSquare_isTProbingSecure (ZMod 2) 2

private example (r : PairIdx 2 → ZMod 2) :
    decode (iswMulOutput (![(1 : ZMod 2), 0, 0]) (![(0 : ZMod 2), 1, 0]) r) = 1 := by
  rw [decode_iswMul]
  decide

private example : ¬ (brokenMul (ZMod 2) 2).IsTProbingSecure 1 :=
  not_brokenMul_isTProbingSecure (ZMod 2) (by decide)

end Cslib.Crypto.Primitives.Masking
