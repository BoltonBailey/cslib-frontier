/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.ListOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Time.Polynomial
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional `PP ⊄ DLOGTIME-uniform TC⁰`, `PP ⊆ P/poly → CH ⊆ P/poly`, and `MAEXP ⊆ PEXP`

This module formalizes the polynomial-size `DLOGTIME`-uniform `TC⁰` lower bound for `PP`,
`¬ PP encBits ⊆ DLOGTIMEUniformTC0`, together with the structural inclusions linking `MAEXP`,
`PEXP`, the counting hierarchy `CountingLevel`, and `P/poly` [Allender1999],
[BarringtonImmermanStraubing1990], [BuhrmanFortnowThierauf1998], [Vereshchagin1992], [Vollmer1999].
Allender [Allender1999] proves a stronger subexponential uniform `TC⁰` lower bound for the
permanent and `PP`; this module establishes the polynomial-size separation directly on the
library's canonical `Turing.MultiTapeTM` / `Turing.MultiTapePTM` and `Unbounded.extSignature`
models.

## Proof outline

1. **Collapse of the counting hierarchy under `PP ⊆ P/poly`**
   (`Cslib.Complexity.PPWithOracle_subset_PPolyOn_of_PP_subset_PPolyOn`,
   `Cslib.Complexity.CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn`):
   for `A ∈ PPolyOn encBits`, Meyer's characterization gives a sparse oracle `S ∈ SPARSE encBits`
   with `A ∈ PWithOracle S encBits`. Replacing `S` with the polynomial-length advice listing all
   members of `S` up to the verifier's query-length polynomial `Q(|x|)` (`shortMembers`) reduces
   every `L ∈ PPWithOracle A encBits` to an oracle-free `PP` problem, which lies in `P/poly` by
   hypothesis; hardwiring the advice (`PPoly.of_advice`) yields `L ∈ PPolyOn encBits`. Induction on
   `d` lifts this to every level `CountingLevel d encBits`.
2. **Exponential unbounded-error probabilistic time (`PEXP`) and `MAEXP ⊆ PEXP`**
   (`Cslib.Complexity.PEXP`, `Cslib.Complexity.MAEXP_subset_PEXP`):
   `PEXP enc` is `⋃ k, PPTIME enc (fun n => 2 ^ n ^ k)`, matching the `2 ^ n ^ k` clock family of
   `EXP`, `NEXP`, and `MAEXP`. Exponential unary padding
   `ArthurMerlin.expPadWord k x = encProd encBits encUnary (x, 2 ^ x.length ^ k)` maps every
   language in `MATIME encBits (2 ^ n ^ k)` into `MA encBits ⊆ PP encBits` (`MA_subset_PP`), and
   sequential composition of the deterministic padding machine with the `MultiTapePTM` decider
   places the original language in `PEXP encBits`. Conversely, replaying the coins of a `PEXP`
   machine places `ArthurMerlin.expPadWord k '' A` in `PP encBits`.
3. **Canonical `DLOGTIME`-uniform `TC⁰`** (`Cslib.Circuits.Boolean.DLOGTIMEUniformTC0`, imported
   from `CslibFrontier.Computability.Circuit.Boolean.UniformTC0`):
   a language belongs to `DLOGTIMEUniformTC0` when it is decided by a constant-depth family
   `C : ∀ n, Circuit Unbounded.extSignature n 1` (with `Unbounded.extInterpretation majority`)
   of polynomially bounded gate count and fan-in (`(C n).size ≤ s n`, `(C n).FanInAtMost (s n)`)
   whose direct connection language `directConnectionLanguage C` is decidable in deterministic
   linear time `DTIME encTC0DCLQuery id`. Every numeric field of `TC0DCLQuery`—including the input
   length `inputLen`—is encoded in **binary** (`encNat`), so linear time in `|encTC0DCLQuery q|` is
   `O(log n)` time on polynomial-size circuits [BarringtonImmermanStraubing1990], [Vollmer1999].
   `Language.ofSlices majority` is a concrete non-`AC⁰` member (`majority_mem_DLOGTIMEUniformTC0`).
4. **Exponential-padding simulation into `CountingLevel`**
   (`Cslib.Complexity.exists_mem_CountingLevel_of_expPadWord_mem_DLOGTIMEUniformTC0`):
   if `ArthurMerlin.expPadWord k '' A ∈ DLOGTIMEUniformTC0` with depth `d`, evaluating wire `u` of
   `C (|expPadWord k x|)` up to depth `ℓ` lies in `CountingLevel (2 * ℓ) encBits`. Each layer uses
   one `PPWithOracle` level (combined via `taggedUnion_mem_CountingLevel`) to resolve indexed edge
   existence and child wire values over `v < 2 ^ W(|x|)`, and one `PPWithOracle` level using
   wire-doubling (`2 * f(u) ≤ 2 ^ (r + 1)` with exact half-`true`/half-`false` padding for unused
   wire slots and one tie-breaking offset aligning `majority` `≥` with `DecidesByMajority` `>`) to
   evaluate `NOT`, `AND`, `OR`, and `MAJ` gates of arbitrary fan-in `f(u) ≤ 2 ^ r` (including
   `f(u) = 0`).
5. **Unconditional separation (`Cslib.Complexity.not_PP_subset_DLOGTIMEUniformTC0`)**:
   assuming `PP encBits ⊆ DLOGTIMEUniformTC0`, we get `PP encBits ⊆ PPolyOn encBits` (via
   `DLOGTIMEUniformTC0 ⊆ NC 1 ⊆ PPoly`), hence `∀ d, CountingLevel d encBits ⊆ PPolyOn encBits`,
   and `MAEXP encBits ⊆ PEXP encBits ⊆ ⋃ d, CountingLevel d encBits ⊆ PPolyOn encBits`,
   contradicting `not_MAEXP_subset_PPolyOn` [BuhrmanFortnowThierauf1998].

## Main definitions

* `Cslib.Complexity.PEXP`: exponential unbounded-error probabilistic time
  `⋃ k, PPTIME enc (fun n => 2 ^ n ^ k)`.

## Main results

* `Cslib.Complexity.PPWithOracle_subset_PPolyOn_of_PP_subset_PPolyOn`:
  if `PP ⊆ P/poly` and `A ∈ P/poly`, then `PP^A ⊆ P/poly`.
* `Cslib.Complexity.CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn`:
  if `PP ⊆ P/poly`, then `CountingLevel d ⊆ P/poly` for every `d`.
* `Cslib.Complexity.MAEXP_subset_PEXP`: `MAEXP encBits ⊆ PEXP encBits`.
* `Cslib.Complexity.exists_expPadWord_image_mem_PP_of_mem_PEXP`: padding a `PEXP` language by
  `ArthurMerlin.expPadWord k` places its image in `PP`.
* `Cslib.Complexity.exists_mem_CountingLevel_of_expPadWord_mem_DLOGTIMEUniformTC0`:
  exponential padding translates `DLOGTIMEUniformTC0` membership into `CountingLevel`.
* `Cslib.Complexity.exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0`:
  `PP ⊆ DLOGTIMEUniformTC0` places every language in `PEXP` inside some `CountingLevel d`.
* `Cslib.Complexity.not_PP_subset_DLOGTIMEUniformTC0`: unconditional
  `¬ PP encBits ⊆ DLOGTIMEUniformTC0`.

## References

* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Buhrman, L. Fortnow, T. Thierauf, *Nonrelativizing Separations*][BuhrmanFortnowThierauf1998]
* [N. K. Vereshchagin, *On the power of PP*][Vereshchagin1992]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset Filter
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Counting-hierarchy collapse under `PP ⊆ P/poly` -/

namespace Cslib.Complexity

/-- Ignoring trailing coin bits preserves the strict-majority acceptance condition. -/
private theorem strictMajority_take_iff {α β : Type} {V : β × List Bool → Bool}
    {V' : α × List Bool → Bool} {a : α} {b : β} {k K : ℕ} (hk : k ≤ K)
    (hV : ∀ w, V' (a, w) = V (b, w.take k)) :
    (2 ^ K < 2 * acceptCount V' a K) ↔ (2 ^ k < 2 * acceptCount V b k) := by
  rw [acceptCount_eq_two_pow_mul_of_take hk hV, ← pow_sub_mul_pow 2 hk, mul_left_comm 2]
  exact Nat.mul_lt_mul_left (by positivity)

/-- **One relativized step of the counting-hierarchy collapse**: if `PP encBits ⊆ PPolyOn encBits`
and `A ∈ PPolyOn encBits`, then `PPWithOracle A encBits ⊆ PPolyOn encBits`.

By Meyer's characterization `P/poly = P^SPARSE`, `A` is decided in polynomial time relative to a
sparse set `S`. The verifier's queries on `(x, r)` with `|r| = p(|x|)` all have length at most
`Q(|x|)` for a single polynomial `Q`; bundling `shortMembers S (Q(|x|))` into polynomial-length
advice reduces `L` to an oracle-free `PP` language, which lies in `P/poly` by hypothesis, and
`PPoly.of_advice` hardwires the advice. -/
theorem PPWithOracle_subset_PPolyOn_of_PP_subset_PPolyOn {A : Set (List Bool)}
    (hPP : PP encBits ⊆ PPolyOn encBits) (hA : A ∈ PPolyOn encBits) :
    PPWithOracle A encBits ⊆ PPolyOn encBits := by
  obtain ⟨S, hS, hAS⟩ := mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle.mp hA
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨F, q, hF, hFS⟩ := (hV.of_mem_PWithOracle hAS).exists_listOracle_bool
  let encAdvIn : List (List Bool) × List Bool ↪ List Bool := encProd (encList encBits) encBits
  let W : (List (List Bool) × List Bool) × List Bool → Bool :=
    fun z => F ((z.1.2, z.2.take (p.eval z.1.2.length)), z.1.1)
  have hW : ComputableInPolyTime W (encProd encAdvIn encBits) encBool := by
    polytime [W, encAdvIn]
  let M_pair : Set (List (List Bool) × List Bool) :=
    {lx | 2 ^ p.eval (encAdvIn lx).length < 2 * acceptCount W lx (p.eval (encAdvIn lx).length)}
  have hM_PP : encAdvIn '' M_pair ∈ PP encBits :=
    mem_PP_image ((Decoder.list Decoder.bits).pair Decoder.bits) ⟨p, W, hW, fun _ => Iff.rfl⟩
  have hM_PPoly : (encAdvIn '' M_pair : Language Bool) ∈ PPoly :=
    mem_PPolyOn_encBits_iff.mp (hPP hM_PP)
  let Q : Polynomial ℕ := q.comp (Polynomial.C 2 * Polynomial.X + 1 + p)
  obtain ⟨c, d, hadv⟩ := exists_length_encList_shortMembers_le hS
  let adv : ℕ → List Bool := fun n => encList encBits (shortMembers S (Q.eval n))
  have hadvPoly : PolynomiallyBounded fun n => (adv n).length :=
    PolynomiallyBounded.mono_of_le (g := fun n => c * (Q.eval n + 1) ^ d) (by fun_prop)
      fun _ => hadv _
  refine mem_PPolyOn_encBits_iff.mpr (PPoly.of_advice hM_PPoly adv hadvPoly fun x => ?_)
  change x ∈ L ↔ encAdvIn (shortMembers S (Q.eval x.length), x) ∈ encAdvIn '' M_pair
  rw [encAdvIn.injective.mem_set_image, hL x]
  have hp_le : p.eval x.length ≤ p.eval (encAdvIn (shortMembers S (Q.eval x.length), x)).length :=
    Polynomial.eval_mono p (by enc_len [encAdvIn])
  simp only [encBits_apply, M_pair, Set.mem_ofPred_eq]
  rw [strictMajority_take_iff (V := fun xr : List Bool × List Bool =>
      F (xr, shortMembers S (Q.eval x.length))) hp_le fun _ => rfl]
  refine Iff.of_eq (congrArg (fun k => 2 ^ p.eval x.length < 2 * k)
    (congrArg Finset.card (Finset.filter_congr fun r _ => ?_)))
  have hq_eq : q.eval (encProd encBits encBits (x, List.ofFn r)).length = Q.eval x.length := by
    simp only [length_encProd, encBits_apply, List.length_ofFn, Q, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
  exact Iff.of_eq (congrArg (· = true) (hFS (x, List.ofFn r) (shortMembers S (Q.eval x.length))
    fun w hw => by
      rw [hq_eq] at hw
      simp only [mem_shortMembers, hw, and_true]).symm)

/-- **Counting-hierarchy collapse under `PP ⊆ P/poly`**: if `PP encBits ⊆ PPolyOn encBits`, then
every decision level `CountingLevel d encBits` of the counting hierarchy is contained in
`PPolyOn encBits`. -/
theorem CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn
    (hPP : PP encBits ⊆ PPolyOn encBits) (d : ℕ) :
    CountingLevel d encBits ⊆ PPolyOn encBits := by
  induction d with
  | zero => exact P_subset_PPolyOn
  | succ d ih =>
    rintro L ⟨A, hA, hL⟩
    exact PPWithOracle_subset_PPolyOn_of_PP_subset_PPolyOn hPP (ih hA) hL

/-! ### `PEXP`, exponential padding, and `MAEXP ⊆ PEXP` -/

/-- **Exponential unbounded-error probabilistic time (`PEXP`)**: the union
`⋃ k, PPTIME enc (fun n => 2 ^ n ^ k)`, matching the `2 ^ n ^ k` clock family of `EXP`, `NEXP`,
and `MAEXP`. -/
def PEXP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, PPTIME enc fun n => 2 ^ n ^ k

/-- Membership characterization for `PEXP`. -/
theorem mem_PEXP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ PEXP enc ↔ ∃ k, A ∈ PPTIME enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

private theorem PPTIME_mono_of_le_mul_add {α : Type*} {enc : α ↪ List Bool}
    {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    PPTIME enc t₁ ⊆ PPTIME enc t₂ := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine, hA.mono fun a => by
    have := h (enc a).length
    nlinarith⟩

private theorem PPTIME_mono_of_eventually_le {α : Type*} {enc : α ↪ List Bool}
    {t₁ t₂ : ℕ → ℕ} (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) :
    PPTIME enc t₁ ⊆ PPTIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  PPTIME_mono_of_le_mul_add hC

private theorem PPTIME_two_pow_subset_PEXP {α : Type*} {enc : α ↪ List Bool}
    {h : ℕ → ℕ} (hh : PolynomiallyBounded h) :
    PPTIME enc (fun n => 2 ^ h n) ⊆ PEXP enc := fun _ hA => by
  obtain ⟨k, hk⟩ := hh
  exact mem_PEXP_iff.mpr ⟨k, PPTIME_mono_of_eventually_le
    (hk.mono fun _ hn => Nat.pow_le_pow_right (by norm_num) hn) hA⟩

private theorem linear_exp_le_eval_expPadWord (c₁ c₂ k : ℕ) (x : List Bool) :
    c₁ * 2 ^ x.length ^ k + c₂ ≤
      (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).eval
        (encBits (ArthurMerlin.expPadWord k x)).length := by
  simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, ArthurMerlin.length_expPadWord]
  nlinarith

/-- Padding a `MATIME (2 ^ n ^ k)` language by `ArthurMerlin.expPadWord k` places its image in
`MA encBits`. -/
private theorem expPadWord_image_mem_MA_of_mem_MATIME {A : Set (List Bool)} {k : ℕ}
    (hA : A ∈ MATIME encBits fun n => 2 ^ n ^ k) :
    ArthurMerlin.expPadWord k '' A ∈ MA encBits := by
  obtain ⟨V, c, hV, hAV⟩ := mem_MATIME_iff.mp hA
  let q : Polynomial ℕ := Polynomial.C c * Polynomial.X + Polynomial.C c
  let W : List Bool × List Bool → Bool := fun z =>
    let L := q.eval z.1.length
    ArthurMerlin.isValidExpPad k z.1 &&
      V ((ArthurMerlin.expPadDec.decode z.1).1, (z.2.take L, z.2.drop L))
  have _ : ComputableInPolyTime V (encProd encBits (encProd encBits encBits)) encBool :=
    hV.computableInPolyTime (by growth_poly) (by growth_poly)
  have _ := ArthurMerlin.computableInPolyTime_isValidExpPad k
  have _ := ArthurMerlin.expPadDec.computableInPolyTime
  have hW : ComputableInPolyTime W (encProd encBits encBits) encBool := by
    polytime [W]
  have hW_valid (x : List Bool) (y r : Fin (q.eval (encBits (ArthurMerlin.expPadWord k x)).length) →
      Bool) :
      W (ArthurMerlin.expPadWord k x, List.ofFn y ++ List.ofFn r) =
        V (x, (List.ofFn y, List.ofFn r)) := by
    have hlen : (List.ofFn y).length = q.eval (ArthurMerlin.expPadWord k x).length :=
      List.length_ofFn
    simp only [W, (ArthurMerlin.isValidExpPad_eq_true_iff k _).mpr ⟨x, rfl⟩,
      ArthurMerlin.expPadDec_expPadWord, Bool.true_and,
      List.take_left' hlen, List.drop_left' hlen]
  refine ⟨q, q, W, hW, fun w => ⟨?_, fun hw y => boundedErrorAt_false_iff.mpr ?_⟩⟩
  · rintro ⟨x, hxA, rfl⟩
    obtain ⟨y, hy⟩ := (hAV x _ (linear_exp_le_eval_expPadWord c c k x)).1 hxA
    exact ⟨y, boundedErrorAt_true_iff.mpr (by simpa only [acceptCount, hW_valid] using hy)⟩
  · by_cases hval : ArthurMerlin.isValidExpPad k w = true
    · obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff k w).mp hval
      have htot := acceptCount_add_card_filter_eq_false
        (V := fun z : List Bool × List Bool => W (z.1, List.ofFn y ++ z.2))
        (a := ArthurMerlin.expPadWord k x)
        (n := q.eval (encBits (ArthurMerlin.expPadWord k x)).length)
      have hno := (hAV x (q.eval (encBits (ArthurMerlin.expPadWord k x)).length)
        (linear_exp_le_eval_expPadWord c c k x)).2 (fun hxA => hw ⟨x, hxA, rfl⟩) y
      dsimp only at htot
      simp_rw [hW_valid] at htot
      omega
    · simp only [acceptCount, W, Bool.eq_false_iff.mpr hval, Bool.false_and, Bool.false_eq_true,
        Finset.filter_false, Finset.card_empty, mul_zero, Nat.zero_le]

/-- Closed fair-coin execution of a deterministic machine produces a point-mass configuration. -/
private theorem eval_runClosedConfigFrom_ofDeterministic {k : ℕ} {State : Type}
    (m : MultiTapeTM k Bool State) (t : ℕ) (input : List Bool) :
    let p := MultiTapePTM.ofDeterministic (Oracle := Empty) m
    ProbComp.eval (p.runClosedConfigFrom t (p.initialConfig input)) =
      PMF.pure { p.initialConfig input with tapes := m.runFrom (m.initCfg input) t } := by
  intro p
  have h := MultiTapePTM.run_interpret_runConfigFrom_ofDeterministic (Oracle := Empty) m
    (ProbComp.uniform Bool) Empty.elim
    (fun q (s : Unit) => (fun b => (b, s)) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool)
    (fun s => by
      rw [OracleComp.run_interpret_stateless]
      exact congrArg (PMF.map (fun b => (b, s))) (ProbComp.eval_uniform Bool))
    t (p.initialConfig input) ()
  rw [OracleComp.run_interpret_stateless] at h
  have hfst := congrArg (PMF.map Prod.fst) h
  rwa [PMF.monad_map_eq_map, Probability.PMF.map_map_eq_self _ fun _ => rfl, PMF.pure_map,
    ← OracleComp.evalWith_eq_interpret] at hfst

/-- Deterministic preimage of a `PPTIME` language under a `ComputableInOWithOutput` function. -/
private theorem preimage_mem_PPTIME {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {B : Set β} {t' t : ℕ → ℕ} {g : α → β} {T S : α → ℕ} {C : ℕ}
    (hB : B ∈ PPTIME encB t') (hg : ComputableInOWithOutput g encA encB T S)
    (ht : ∀ a, T a + t' (encB (g a)).length ≤ C * t (encA a).length + C) :
    g ⁻¹' B ∈ PPTIME encA t := by
  obtain ⟨c₁, c₂, k₁, State₁, hfin₁, m₁, hm₁⟩ := hB
  obtain ⟨c₀, ⟨k₀, State₀, hfin₀, m₀, hm₀⟩, -⟩ := hg
  let p₀ := MultiTapePTM.ofDeterministic (Oracle := Empty) m₀
  let compM := m₁.comp p₀ false
  refine PPTIME_mono_of_le_mul_add (C := (2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5))
    (fun _ => le_rfl) ?_
  refine ⟨1, 0, k₁ + k₀ + 2, _, inferInstance, compM, fun a => ?_⟩
  let t0 := c₀ * (T a + 1)
  let t1 := c₁ * t' (encB (g a)).length + c₂
  have hrun0 := hm₀ a
  have hhalt0 : (m₀.runFrom (m₀.initCfg (encA a)) t0).state = none :=
    hrun0.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic m₀ (encA a) t0) le_rfl
  have hout0 : (m₀.runFrom (m₀.initCfg (encA a)) t0).output = encB (g a) := by
    obtain ⟨u, hu, hout⟩ := hrun0.1
    rcases le_total u t0 with hle | hle
    · rw [m₀.runFrom_eq_of_halt _ hle hu, hout]
    · rw [← m₀.runFrom_eq_of_halt _ hle hhalt0, hout]
  have hp0_cfg := eval_runClosedConfigFrom_ofDeterministic m₀ t0 (encA a)
  have hp0_out : ProbComp.eval (p₀.runClosed t0 (encA a)) = PMF.pure (encB (g a)) := by
    rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout0]
  have hfirst : ∀ final ∈ (ProbComp.eval
      (p₀.runClosedConfigFrom t0 (p₀.initialConfig (encA a)))).support,
      final.tapes.state = none := fun final hf => by
    rw [hp0_cfg, PMF.mem_support_pure_iff] at hf
    exact hf ▸ hhalt0
  have hsecond : ∀ word ∈ (ProbComp.eval (p₀.runClosed t0 (encA a))).support,
      ∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t1 (m₁.initialConfig word))).support,
        final.tapes.state = none := fun word hw => by
    rw [hp0_out, PMF.mem_support_pure_iff] at hw
    exact hw ▸ (hm₁ (g a)).1
  have htot_le : t0 + (t0 + 4 + t1) ≤
      1 * (((2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5)) * t (encA a).length +
        ((2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5))) + 0 := by
    have := ht a
    dsimp only [t0, t1]
    nlinarith
  have hcomp_halt := MultiTapePTM.comp_halted p₀ m₁ false (encA a) t0 t1 hfirst hsecond
  have hcomp_eval := MultiTapePTM.eval_comp p₀ m₁ false (encA a) t0 t1 hfirst hsecond
  rw [hp0_out, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind] at hcomp_eval
  exact ⟨compM.eval_runClosedConfigFrom_eq_of_halted _ htot_le hcomp_halt ▸ hcomp_halt,
    compM.eval_runClosed_eq_of_halted _ htot_le hcomp_halt ▸ hcomp_eval ▸ (hm₁ (g a)).2⟩

private theorem padLen_le_two_pow (k n : ℕ) :
    2 * n + 1 + 2 ^ n ^ k ≤ 2 ^ (n ^ k + n + 3) := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have ha : 2 ^ n ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 ^ n ^ k ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 2 ^ (n ^ k + n + 3) = 8 * 2 ^ (n ^ k + n) := by ring
  omega

private theorem expPad_time_le_two_pow (C D d k n : ℕ) :
    C * 2 ^ (D * n ^ k) * (n + 1) ^ D + (2 * n + 1 + 2 ^ n ^ k) ^ d ≤
      2 ^ (C + D * n ^ k + D * (n + 1) + d * (n ^ k + n + 3) + 1) := by
  set M := C + D * n ^ k + D * (n + 1) + d * (n ^ k + n + 3)
  have h1 : C * 2 ^ (D * n ^ k) * (n + 1) ^ D ≤ 2 ^ M :=
    calc C * 2 ^ (D * n ^ k) * (n + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * n ^ k) * (2 ^ (n + 1)) ^ D := by
          gcongr
          · exact Nat.lt_two_pow_self.le
          · exact Nat.lt_two_pow_self.le
      _ = 2 ^ (C + D * n ^ k + D * (n + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm (n + 1) D]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 * n + 1 + 2 ^ n ^ k) ^ d ≤ 2 ^ M :=
    ((Nat.pow_le_pow_left (padLen_le_two_pow k n) d).trans_eq
      (by rw [← pow_mul, Nat.mul_comm])).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact (Nat.add_le_add h1 h2).trans_eq (by rw [← two_mul, pow_succ'])

/-- **`MAEXP ⊆ PEXP`**: exponential padding of `MA_subset_PP` [Vereshchagin1992] using the exact
`2 ^ n ^ k` clock family of `MAEXP` and `PEXP`. -/
theorem MAEXP_subset_PEXP : MAEXP encBits ⊆ PEXP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_MAEXP_iff.mp hA
  have hpad_PP : ArthurMerlin.expPadWord k '' A ∈ PP encBits :=
    MA_subset_PP (expPadWord_image_mem_MA_of_mem_MATIME hk)
  obtain ⟨d, hpad_PPTIME⟩ := mem_PP_iff_exists_mem_PPTIME.mp hpad_PP
  have hid_pt : ComputableInPolyTime (fun p : List Bool × ℕ => ArthurMerlin.expPadEnc p)
      ArthurMerlin.expPadEnc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  obtain ⟨C, D, hpad_inO⟩ := hid_pt.exists_computableInO_pad
    (by polytime : ComputableInPolyTime (fun x : List Bool => x.length ^ k) encBits encUnary)
  have hpre : ArthurMerlin.expPadWord k ⁻¹' (ArthurMerlin.expPadWord k '' A) ∈
      PPTIME encBits fun n =>
        C * 2 ^ (D * n ^ k) * (n + 1) ^ D + (2 * n + 1 + 2 ^ n ^ k) ^ d := by
    refine preimage_mem_PPTIME (C := 1) hpad_PPTIME hpad_inO fun x => ?_
    enc_len [ArthurMerlin.length_expPadWord]
  have hA_eq : A = ArthurMerlin.expPadWord k ⁻¹' (ArthurMerlin.expPadWord k '' A) :=
    Set.ext fun _ => (ArthurMerlin.expPadWord_injective k).mem_set_image.symm
  rw [hA_eq]
  exact PPTIME_two_pow_subset_PEXP
    (h := fun n => C + D * n ^ k + D * (n + 1) + d * (n ^ k + n + 3) + 1) (by fun_prop)
    (PPTIME_mono (expPad_time_le_two_pow C D d k) hpre)

/-- Padding a `PEXP encBits` language by `ArthurMerlin.expPadWord k` places its image in
`PP encBits`. -/
theorem exists_expPadWord_image_mem_PP_of_mem_PEXP {A : Set (List Bool)} (hA : A ∈ PEXP encBits) :
    ∃ k, ArthurMerlin.expPadWord k '' A ∈ PP encBits := by
  obtain ⟨k, c₁, c₂, tapes, State, hfin, machine, hm⟩ := mem_PEXP_iff.mp hA
  let V : List Bool × List Bool → Bool := fun z =>
    ArthurMerlin.isValidExpPad k z.1 &&
      decide (machine.runClosedCoins
        (z.2.take (c₁ * (ArthurMerlin.expPadDec.decode z.1).2 + c₂))
        (ArthurMerlin.expPadDec.decode z.1).1 = [true])
  have hval_pt := ArthurMerlin.computableInPolyTime_isValidExpPad k
  have hdec_pt := ArthurMerlin.expPadDec.computableInPolyTime
  have hrun_pt := MultiTapePTM.computableInPolyTime_decide_runClosedCoins (enc := encBits) machine
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    polytime [V]
  refine ⟨k, Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂, V, hV, fun w => ?_⟩
  set K := (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).eval (encBits w).length
  by_cases hval : ArthurMerlin.isValidExpPad k w = true
  · obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff k w).mp hval
    rw [(ArthurMerlin.expPadWord_injective k).mem_set_image]
    have hTK : c₁ * 2 ^ x.length ^ k + c₂ ≤ K := linear_exp_le_eval_expPadWord c₁ c₂ k x
    have hxm := ((MultiTapePTM.decidesByMajorityInTime_iff.mp hm) x).2
    simp only [encBits_apply] at hxm
    rw [hxm]
    exact (strictMajority_take_iff
      (V := fun p : List Bool × List Bool => decide (machine.runClosedCoins p.2 p.1 = [true]))
      hTK fun _ => by simp only [V, hval, ArthurMerlin.expPadDec_expPadWord, Bool.true_and]).symm
  · have hnotmem : w ∉ ArthurMerlin.expPadWord k '' A := fun ⟨x, _, hx⟩ =>
      hval ((ArthurMerlin.isValidExpPad_eq_true_iff k w).mpr ⟨x, hx.symm⟩)
    have hzero : acceptCount V w K = 0 := by
      simp [acceptCount, V, Bool.eq_false_iff.mpr hval]
    rw [hzero]
    exact iff_of_false hnotmem (Nat.not_lt_zero _)

/-! ### Exponential-padding simulation `DLOGTIMEUniformTC0 → CountingLevel` -/

/-- Bounded-depth recursive wire evaluation for a `TC⁰` circuit `C` on `N` input bits.
Input wires `u < N` evaluate directly to `inp ⟨u, _⟩`; gate wires `N + g` (`g < C.size`) at
budget `ℓ + 1` evaluate gate `g` on the depth-`ℓ` values of its child wires; all other pairs return
`false`. -/
private def evalWireBounded {N : ℕ} (C : Circuit Unbounded.extSignature N 1)
    (inp : Fin N → Bool) : ℕ → ℕ → Bool
  | 0, u => if h : u < N then inp ⟨u, h⟩ else false
  | ℓ + 1, u =>
    if h : u < N then inp ⟨u, h⟩
    else if hg : u - N < C.size then
      let line := C.program.lines ⟨u - N, hg⟩
      Unbounded.extInterpretation majority line.op
        (fun j => evalWireBounded C inp ℓ (line.wires j).toNat)
    else false

/-- `evalWireBounded` agrees with `Program.trace` on every wire of depth at most `ℓ`. -/
private theorem evalWireBounded_eq_trace {N : ℕ} (C : Circuit Unbounded.extSignature N 1)
    (inp : Fin N → Bool) :
    ∀ (ℓ : ℕ) (w : Wire N C.size),
      C.program.wireDepths w ≤ ℓ →
      evalWireBounded C inp ℓ w.toNat =
        C.program.trace (Unbounded.extInterpretation majority) inp w
  | 0, .input i, _ => by
    simp only [evalWireBounded, Wire.toNat_input, i.isLt, ↓reduceDIte, Program.trace_input]
  | 0, .gate g, h => by
    have := C.program.depths_pos g
    simp only [Program.wireDepths_gateWire] at h
    omega
  | ℓ + 1, .input i, _ => by
    simp only [evalWireBounded, Wire.toNat_input, i.isLt, ↓reduceDIte, Program.trace_input]
  | ℓ + 1, .gate g, h => by
    have hnotlt : ¬ (N + g.val < N) := by omega
    have hglt : N + g.val - N < C.size := by omega
    simp only [evalWireBounded, Wire.toNat_gate, hnotlt, ↓reduceDIte, hglt]
    rw [show (⟨N + g.val - N, hglt⟩ : Fin C.size) = g from
      Fin.ext (Nat.add_sub_cancel_left N g.val)]
    simp only [Program.wireDepths_gateWire] at h
    rw [show (fun j => evalWireBounded C inp ℓ ((C.program.lines g).wires j).toNat) =
        fun j => C.program.trace (Unbounded.extInterpretation majority) inp
          ((C.program.lines g).wires j) from
      funext fun j => evalWireBounded_eq_trace C inp ℓ ((C.program.lines g).wires j)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (C.program.wireDepths_lines_lt g j) h))]
    exact Program.lines_eval C.program (Unbounded.extInterpretation majority) inp g

/-- Every gate in a `FanInAtMost B` program has arity at most `B`. -/
private theorem arity_lines_le_of_fanInAtMost {σ : Signature} {n g B : ℕ}
    (p : Program σ n g) (hp : p.FanInAtMost B) (k : Fin g) :
    σ.Arity (p.lines k).op ≤ B := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    rcases hp with ⟨hp', hline⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [Program.lines_gate_last, Line.mapWires_op] using hline
    · simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using ih hp' j

/-- Reading bit `u` of `ArthurMerlin.expPadWord k x` without materializing the exponential unary
tail. -/
private def expPadBit (k : ℕ) (x : List Bool) (u : ℕ) : Bool :=
  let pref := delimit x
  if u < pref.length then pref.getD u false
  else decide (u < pref.length + 2 ^ x.length ^ k)

private theorem expPadBit_eq_getElem (k : ℕ) (x : List Bool) (u : ℕ)
    (hu : u < (ArthurMerlin.expPadWord k x).length) :
    expPadBit k x u = (ArthurMerlin.expPadWord k x)[u] := by
  have hexp : ArthurMerlin.expPadWord k x = delimit x ++ List.replicate (2 ^ x.length ^ k) true :=
    rfl
  simp only [expPadBit]
  split_ifs with hlt
  · simp only [hexp, List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
  · have hu' : u < (delimit x).length + 2 ^ x.length ^ k := by
      simpa only [ArthurMerlin.length_expPadWord, length_delimit] using hu
    simp only [decide_eq_true hu', hexp, List.getElem_append_right (Nat.not_lt.mp hlt),
      List.getElem_replicate]

private theorem computableInPolyTime_expPadBit (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => expPadBit k p.1 p.2)
      (encProd encBits encNat) encBool := by
  have hpref : ComputableInPolyTime (fun p : List Bool × ℕ => delimit p.1)
      (encProd encBits encNat) encBits :=
    (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1, ([] : List Bool)))
      (encProd encBits encNat) (encProd encBits encBits)).of_enc_eq fun _ => by
      simp [encProd_apply, encBits_apply]
  have _ : ComputableInPolyTime
      (fun p : List Bool × ℕ => (delimit p.1).getD (min (delimit p.1).length p.2) false)
      (encProd encBits encNat) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hpref
      (ComputableInPolyTime.binary_min_unary' (by polytime) (.snd _ _)) false
  refine (by polytime : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        if p.2 < (delimit p.1).length then
          (delimit p.1).getD (min (delimit p.1).length p.2) false
        else decide (p.2 < (delimit p.1).length + 2 ^ p.1.length ^ k))
      (encProd encBits encNat) encBool).of_enc_eq fun ⟨x, u⟩ => ?_
  dsimp only [expPadBit]
  split_ifs with h
  · simp only [Nat.min_eq_right h.le]
  · rfl

/-- Pulling back a `DTIME id` language along a `ComputableInPolyTime` map gives a language in `P`.
-/
private theorem preimage_mem_P_of_mem_DTIME_id {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {B : Set β}
    (hB : B ∈ DTIME encB id) {g : α → β} (hg : ComputableInPolyTime g encA encB) :
    g ⁻¹' B ∈ P encA := by
  obtain ⟨T, S, hT, -, hgO⟩ := hg.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hg.polyBounded_length).exists_le
  exact mem_P_iff_exists_mem_DTIME.mpr ⟨d, DTIME_succ_pow_eq encA d ▸
    preimage_mem_DTIME (C := c) hB hgO fun a => by
      have := hcd a
      dsimp only [id_eq]
      omega⟩

/-- Counting `Fin r → Bool` strings by their binary value `ofBits (List.ofFn s)` equals counting
over `Fin (2 ^ r)`. -/
private theorem card_filter_ofBits_ofFn (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun s : Fin r → Bool => P (ofBits (List.ofFn s))).card =
      (univ.filter fun v : Fin (2 ^ r) => P v.val).card :=
  Finset.card_equiv (BitString.equivFin r) fun s => by simp [ofBits_ofFn]

/-- Bounded existential quantification `∃ v < 2 ^ r b, P (b, v) = true` lies in `PPWithOracle O`
whenever `P` is computable in polynomial time relative to `O` and `r` is computable in unary in
polynomial time. -/
private theorem exists_lt_two_pow_mem_PPWithOracle {β : Type} {encB : β ↪ List Bool}
    {O : Set (List Bool)} {P : β × ℕ → Bool}
    (hP : ComputableInPolyTimeWithOracle O P (encProd encB encNat) encBool)
    {r : β → ℕ} (hr : ComputableInPolyTime r encB encUnary) :
    {b : β | ∃ v < 2 ^ r b, P (b, v) = true} ∈ PPWithOracle O encB := by
  obtain ⟨c, d, hcd⟩ := hr.polyBounded.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d + 1
  let V : β × List Bool → Bool := fun z =>
    if z.2.headD false then true else P (z.1, ofBits (z.2.tail.take (r z.1)))
  have hV : ComputableInPolyTimeWithOracle O V (encProd encB encBits) encBool :=
    (hP.preprocess (input := encProd encB encBits)
      (g := fun z : β × List Bool => (z.1, ofBits (z.2.tail.take (r z.1))))
      (by polytime)).map_with
      (g := fun (z : β × List Bool) (pv : Bool) => if z.2.headD false then true else pv)
      (by polytime)
  refine ⟨q, V, hV, fun b => ?_⟩
  have hle : r b + 1 ≤ q.eval (encB b).length := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (hcd b) 1
  have htake_eq : ∀ w : List Bool, V (b, w) = V (b, w.take (r b + 1)) := by
    rintro (_ | ⟨_, _⟩)
    · rfl
    · simp only [V, List.take_succ_cons, List.headD_cons, List.tail_cons, List.take_take,
        Nat.min_self]
      rfl
  rw [Set.mem_ofPred_eq, strictMajority_take_iff hle htake_eq, acceptCount,
    BitString.card_filter_ofFn_succ (r b) fun w => V (b, w) = true]
  have htrue_card : (univ.filter fun s : Fin (r b) → Bool =>
      V (b, true :: List.ofFn s) = true).card = 2 ^ r b := by
    simp [V]
  have hfalse_card : (univ.filter fun s : Fin (r b) → Bool =>
      V (b, false :: List.ofFn s) = true).card =
      (univ.filter fun v : Fin (2 ^ r b) => P (b, v.val) = true).card := by
    rw [← card_filter_ofBits_ofFn (r b) fun v => P (b, v) = true]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    simp only [V, List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
      List.take_of_length_le List.length_ofFn.le]
  rw [htrue_card, hfalse_card, pow_succ']
  have hiff : 2 * 2 ^ r b < 2 * (2 ^ r b +
      (univ.filter fun v : Fin (2 ^ r b) => P (b, v.val) = true).card) ↔
      0 < (univ.filter fun v : Fin (2 ^ r b) => P (b, v.val) = true).card := by omega
  rw [hiff, Finset.card_pos]
  simp [Finset.Nonempty, Fin.exists_iff]

/-- Image of a `PPWithOracle O` problem under an encoding with a polynomial-time decoder lies in
`PPWithOracle O encBits`. -/
private theorem mem_PPWithOracle_image {β : Type} {encB : β ↪ List Bool} {O : Set (List Bool)}
    (D : Decoder encB) {B : Set β} (hB : B ∈ PPWithOracle O encB) :
    encB '' B ∈ PPWithOracle O encBits := by
  obtain ⟨p, V, hV, hBV⟩ := hB
  let V' : List Bool × List Bool → Bool :=
    fun z => decide (encB (D.decode z.1) = z.1) && V (D.decode z.1, z.2)
  have _ := D.computableInPolyTime
  have _ : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  have hV' : ComputableInPolyTimeWithOracle O V' (encProd encBits encBits) encBool :=
    (hV.preprocess (by polytime)).map_with
      (g := fun (z : List Bool × List Bool) (v : Bool) => decide (encB (D.decode z.1) = z.1) && v)
      (by polytime)
  have hacc_enc (b : β) :
      acceptCount V' (encB b) (p.eval (encB b).length) =
        acceptCount V b (p.eval (encB b).length) :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => by
      simp only [V', D.decode_enc, decide_true, Bool.true_and])
  refine ⟨p, V', hV', fun w => ?_⟩
  simp only [encBits_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hacc_enc b ▸ (hBV b).mp hb
  · intro hgt
    have hpos : 0 < acceptCount V' w (p.eval w.length) := by
      have : 0 < 2 ^ p.eval w.length := by positivity
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    have hr' := (Finset.mem_filter.mp hr).2
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hr'
    refine ⟨D.decode w, (hBV _).mpr ?_, hr'.1⟩
    rw [← hr'.1] at hgt
    rwa [hacc_enc] at hgt

/-! #### Wire-doubling majority/AND/OR counting identities -/

/-- Splitting a `(r + 2)`-bit string into its first two control bits and the `r`-bit binary index
`v < 2 ^ r`. -/
private theorem card_filter_fin_add_two (r : ℕ) (step : Bool → Bool → ℕ → Bool) :
    (univ.filter fun s : Fin (r + 2) → Bool =>
      step (s 0) (s ⟨1, by omega⟩)
        (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) = true).card =
      ∑ c₁ : Bool, ∑ c₂ : Bool,
        (univ.filter fun v : Fin (2 ^ r) => step c₁ c₂ v.val = true).card := by
  let e : (Fin (r + 2) → Bool) ≃ Bool × Bool × (Fin r → Bool) :=
    (Fin.consEquiv fun _ : Fin (r + 2) => Bool).symm.trans
      (Equiv.prodCongr (.refl Bool) (Fin.consEquiv fun _ : Fin (r + 1) => Bool).symm)
  refine (Finset.card_equiv e (t := univ.filter fun t : Bool × Bool × (Fin r → Bool) =>
      step t.1 t.2.1 (ofBits (List.ofFn t.2.2)) = true) fun s => ?_).trans ?_
  · have htl : Fin.tail (Fin.tail s) = fun i : Fin r => s ⟨i.val + 2, by omega⟩ :=
      funext fun _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Fin.consEquiv_symm_apply,
      Fin.tail, htl]
    rfl
  · rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [← Finset.card_filter]
    exact card_filter_ofBits_ofFn r fun v => step c₁ c₂ v = true

private theorem card_filter_fin_eq_zero (r : ℕ) :
    (univ.filter fun v : Fin (2 ^ r) => decide (v.val = 0) = true).card = 1 := by
  have heq : (univ.filter fun v : Fin (2 ^ r) => decide (v.val = 0) = true) =
      {(⟨0, by positivity⟩ : Fin (2 ^ r))} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private theorem card_filter_maj_double_false {r m : ℕ} (hm : m ≤ 2 ^ r)
    (hasSlot slotTrue : ℕ → Bool)
    (hslot : ∀ j < 2 ^ r, hasSlot j = decide (j < m)) :
    (univ.filter fun v : Fin (2 ^ r) =>
        (if hasSlot v.val then slotTrue v.val else false) = true).card +
      (univ.filter fun v : Fin (2 ^ r) =>
        (if hasSlot v.val then slotTrue v.val else true) = true).card =
      2 * (univ.filter fun j : Fin m => slotTrue j.val = true).card + (2 ^ r - m) := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (fun v : Fin (2 ^ r) => v.val < m)]
  congr 1
  · rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun (j : Fin m) _ => (⟨j.val, j.isLt.trans_le hm⟩ : Fin (2 ^ r)))
      (fun j _ => by simp [j.isLt])
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun v hv => ⟨⟨v.val, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩)
      (fun j _ => by
        cases slotTrue j.val <;> simp [hslot j.val (j.isLt.trans_le hm), j.isLt])).symm
  · have hsum : (∑ v ∈ univ.filter fun v : Fin (2 ^ r) => ¬ v.val < m,
        ((if (if hasSlot v.val then slotTrue v.val else false) = true then 1 else 0) +
         (if (if hasSlot v.val then slotTrue v.val else true) = true then 1 else 0))) =
        (univ.filter fun v : Fin (2 ^ r) => ¬ v.val < m).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun v hv => by
        simp [hslot v.val v.isLt, (mem_filter.mp hv).2]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 ^ r)))) (p := fun v : Fin (2 ^ r) => v.val < m)
    rw [Fin.card_filter_val_lt, min_eq_right hm, Finset.card_univ, Fintype.card_fin] at hcomp
    omega

/-- Exact wire-doubling count for a majority gate of arbitrary fan-in `m ≤ 2 ^ r` (including
`m = 0`): duplicating each real wire `j < m`, padding each unused slot `m ≤ j < 2 ^ r` with one
`true` and one `false`, and adding one tie-breaking extra accepting input converts non-strict
`majority m` (`(m + 1) / 2 ≤ weight`) into strict majority over `2 ^ (r + 2)` coin strings. -/
private theorem card_filter_maj_double {r m : ℕ} (hm : m ≤ 2 ^ r)
    (hasSlot slotTrue : ℕ → Bool)
    (hslot : ∀ j < 2 ^ r, hasSlot j = decide (j < m)) :
    (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      (if s 0 then
        (if ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩) = 0 then true
         else s ⟨1, by omega⟩)
      else
        (if hasSlot (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) then
           slotTrue (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩))
         else s ⟨1, by omega⟩)) = true).card) ↔
      majority m (fun j : Fin m => slotTrue j.val) = true := by
  let step : Bool → Bool → ℕ → Bool := fun c₁ c₂ j =>
    if c₁ then (if j = 0 then true else c₂)
    else (if hasSlot j then slotTrue j else c₂)
  change (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      step (s 0) (s ⟨1, by omega⟩)
        (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) = true).card) ↔ _
  rw [card_filter_fin_add_two]
  simp only [Fintype.sum_bool, step, ↓reduceIte, Bool.false_eq_true, ite_self, Finset.filter_true,
    Finset.card_univ, Fintype.card_fin]
  have h0 : (univ.filter fun v : Fin (2 ^ r) =>
      (if v.val = 0 then true else false) = true).card = 1 := by
    rw [← card_filter_fin_eq_zero r]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => by split_ifs <;> simp_all)
  have hf := card_filter_maj_double_false hm hasSlot slotTrue hslot
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
  simp only [majority, threshold_eq_true_iff, BitString.weight, h0, hpow]
  omega

/-- Exact count for an unbounded-fan-in `AND` gate of fan-in `m ≤ 2 ^ r` (including `m = 0`). -/
private theorem card_filter_and_double {r m : ℕ} (hm : m ≤ 2 ^ r)
    (hasSlot slotTrue : ℕ → Bool)
    (hslot : ∀ j < 2 ^ r, hasSlot j = decide (j < m)) :
    (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      (if s 0 then
        decide (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩) = 0)
      else
        (!hasSlot (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) ||
          slotTrue (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)))) = true).card) ↔
      (∀ j : Fin m, slotTrue j.val = true) := by
  let step : Bool → Bool → ℕ → Bool := fun c₁ _ j =>
    if c₁ then decide (j = 0) else (!hasSlot j || slotTrue j)
  change (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      step (s 0) (s ⟨1, by omega⟩)
        (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) = true).card) ↔ _
  rw [card_filter_fin_add_two]
  simp only [Fintype.sum_bool, step, ↓reduceIte, Bool.false_eq_true, card_filter_fin_eq_zero]
  set S := univ.filter fun v : Fin (2 ^ r) => (!hasSlot v.val || slotTrue v.val) = true
  have hS_le : S.card ≤ 2 ^ r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
  have hiff : 2 ^ (r + 2) < 2 * (1 + 1 + (S.card + S.card)) ↔ S.card = 2 ^ r := by omega
  rw [hiff]
  constructor
  · intro hcard j
    have hmem : (⟨j.val, j.isLt.trans_le hm⟩ : Fin (2 ^ r)) ∈ S :=
      (Finset.eq_univ_of_card S (by simpa using hcard)).symm ▸ mem_univ _
    simpa [S, hslot j.val (j.isLt.trans_le hm), j.isLt] using hmem
  · intro hall
    have hS : S = univ := Finset.filter_true_of_mem fun v _ => by
      simp only [hslot v.val v.isLt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact if hv : v.val < m then Or.inr (hall ⟨v.val, hv⟩) else Or.inl hv
    simp [hS]

/-- Exact count for an unbounded-fan-in `OR` gate of fan-in `m ≤ 2 ^ r` (including `m = 0`). -/
private theorem card_filter_or_double {r m : ℕ} (hm : m ≤ 2 ^ r)
    (hasSlot slotTrue : ℕ → Bool)
    (hslot : ∀ j < 2 ^ r, hasSlot j = decide (j < m)) :
    (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      (if s 0 then true
      else
        (hasSlot (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) &&
          slotTrue (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)))) = true).card) ↔
      (∃ j : Fin m, slotTrue j.val = true) := by
  let step : Bool → Bool → ℕ → Bool := fun c₁ _ j =>
    if c₁ then true else (hasSlot j && slotTrue j)
  change (2 ^ (r + 2) < 2 * (univ.filter fun s : Fin (r + 2) → Bool =>
      step (s 0) (s ⟨1, by omega⟩)
        (ofBits (List.ofFn fun i : Fin r => s ⟨i.val + 2, by omega⟩)) = true).card) ↔ _
  rw [card_filter_fin_add_two]
  simp only [Fintype.sum_bool, step, ↓reduceIte, Bool.false_eq_true, Finset.filter_true,
    Finset.card_univ, Fintype.card_fin]
  set S := univ.filter fun v : Fin (2 ^ r) => (hasSlot v.val && slotTrue v.val) = true
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
  have hiff : 2 ^ (r + 2) < 2 * (2 ^ r + 2 ^ r + (S.card + S.card)) ↔ 0 < S.card := by omega
  rw [hiff, Finset.card_pos]
  exact ⟨fun ⟨v, hv⟩ => by
      simp only [S, mem_filter, mem_univ, true_and, Bool.and_eq_true, hslot v.val v.isLt,
        decide_eq_true_eq] at hv
      exact ⟨⟨v.val, hv.1⟩, hv.2⟩,
    fun ⟨j, hj⟩ => ⟨⟨j.val, j.isLt.trans_le hm⟩, by
      simp [S, hslot j.val (j.isLt.trans_le hm), j.isLt, hj]⟩⟩

/-! #### Layered simulation environment and inductive step -/

/-- Query record `(word, wire)` for wire evaluation at a fixed depth level (with `wire` in binary).
-/
private structure WireQuery where
  /-- Unpadded input word `x`. -/
  word : List Bool
  /-- Wire number `u` in `C (|expPadWord k x|)`, in binary. -/
  wire : ℕ
  deriving DecidableEq, Repr

private enc_structure encWireQuery : WireQuery where
  word : encBits,
  wire : encNat

private def wireQueryDecoder : Decoder encWireQuery :=
  (Decoder.bits.pair Decoder.nat).map
    (fun p => ⟨p.1, p.2⟩) (fun q => (q.word, q.wire))
    (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

/-- Query record `(word, gate, slot)` for indexed child-wire lookup (with `gate`, `slot` in binary).
-/
private structure SlotQuery where
  /-- Unpadded input word `x`. -/
  word : List Bool
  /-- Gate index `g` in `C (|expPadWord k x|)`, in binary. -/
  gate : ℕ
  /-- Argument slot index `j` of gate `g`, in binary. -/
  slot : ℕ
  deriving DecidableEq, Repr

private enc_structure encSlotQuery : SlotQuery where
  word : encBits,
  gate : encNat,
  slot : encNat

private def slotQueryDecoder : Decoder encSlotQuery :=
  (Decoder.bits.pair (Decoder.nat.pair Decoder.nat)).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun q => (q.word, q.gate, q.slot))
    (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)

private def padLen (k : ℕ) (x : List Bool) : ℕ :=
  2 * x.length + 1 + 2 ^ x.length ^ k

private theorem padLen_eq (k : ℕ) (x : List Bool) :
    padLen k x = (ArthurMerlin.expPadWord k x).length :=
  (ArthurMerlin.length_expPadWord k x).symm

private theorem computableInPolyTime_padLen (k : ℕ) :
    ComputableInPolyTime (padLen k) encBits encNat := by
  polytime [padLen]

private def padInp (k : ℕ) (x : List Bool) : Fin (padLen k x) → Bool := fun i =>
  (ArthurMerlin.expPadWord k x)[i.val]'(by rw [← padLen_eq k x]; exact i.isLt)

/-- Polynomial wire-index bit width bounding `padLen k x + s (padLen k x)` by `2 ^ W(|x|)`. -/
private theorem exists_wireWidth_poly (k : ℕ) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ W : Polynomial ℕ, ∀ x : List Bool, padLen k x + s (padLen k x) < 2 ^ W.eval x.length := by
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  let W : Polynomial ℕ :=
    Polynomial.C (cs + 1) + Polynomial.C (ds + 1) * (Polynomial.X ^ k + Polynomial.X + 4) + 1
  refine ⟨W, fun x => ?_⟩
  set n := x.length
  set E := (ds + 1) * (n ^ k + n + 4)
  have hN_le : padLen k x + 1 ≤ 2 ^ (n ^ k + n + 4) := by
    have hbase := padLen_le_two_pow k n
    have hpos : 1 ≤ 2 ^ (n ^ k + n + 3) := Nat.one_le_two_pow
    have h2 : 2 ^ (n ^ k + n + 4) = 2 * 2 ^ (n ^ k + n + 3) := by ring
    change 2 * n + 1 + 2 ^ n ^ k + 1 ≤ 2 ^ (n ^ k + n + 4)
    omega
  have hN_pow : padLen k x + 1 ≤ 2 ^ E :=
    hN_le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos ds)))
  have hs_le : s (padLen k x) ≤ cs * 2 ^ E :=
    (hcs (padLen k x)).trans <| Nat.mul_le_mul_left cs <|
      (Nat.pow_le_pow_left hN_le ds).trans <|
        (by rw [← pow_mul, Nat.mul_comm] :
          (2 ^ (n ^ k + n + 4)) ^ ds = 2 ^ (ds * (n ^ k + n + 4))) ▸
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ ds))
  have hsum : padLen k x + s (padLen k x) + 1 ≤ 2 ^ (cs + 1 + E) :=
    calc padLen k x + s (padLen k x) + 1
        ≤ 2 ^ E + cs * 2 ^ E := by omega
      _ = (cs + 1) * 2 ^ E := by ring
      _ ≤ 2 ^ (cs + 1) * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (cs + 1 + E) := by rw [← pow_add]
  have hW_eq : W.eval n = cs + 1 + E + 1 := by
    simp only [W, E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [hW_eq]
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))

/-- Bundled polynomial-time DCL deciders and size/fan-in bounds for layered `TC⁰` simulation. -/
private structure PadSimEnv (C : ∀ n, Circuit Unbounded.extSignature n 1) (k : ℕ) where
  s : ℕ → ℕ
  W : Polynomial ℕ
  hbound : ∀ x : List Bool, padLen k x + s (padLen k x) < 2 ^ W.eval x.length
  hsize : ∀ n, (C n).size ≤ s n
  hfan : ∀ n, (C n).FanInAtMost (s n)
  isOut : List Bool × ℕ → Bool
  hisOut_pt : ComputableInPolyTime isOut (encProd encBits encNat) encBool
  hisOut_spec : ∀ p : List Bool × ℕ,
    TC0DCLQuery.mk 0 (padLen k p.1) p.2 0 0 ∈ directConnectionLanguage C ↔ isOut p = true
  isKind : ℕ → List Bool × ℕ → Bool
  hisKind_pt : ∀ code, ComputableInPolyTime (isKind code) (encProd encBits encNat) encBool
  hisKind_spec : ∀ code (p : List Bool × ℕ),
    TC0DCLQuery.mk 1 (padLen k p.1) p.2 code 0 ∈ directConnectionLanguage C ↔
      isKind code p = true
  isEdge : SlotQuery × ℕ → Bool
  hisEdge_pt : ComputableInPolyTime isEdge (encProd encSlotQuery encNat) encBool
  hisEdge_spec : ∀ p : SlotQuery × ℕ,
    TC0DCLQuery.mk 2 (padLen k p.1.word) p.1.gate p.1.slot p.2 ∈ directConnectionLanguage C ↔
      isEdge p = true

private theorem exists_padSimEnv {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hDCL : directConnectionLanguage C ∈ DTIME encTC0DCLQuery id)
    (hsize : ∀ n, (C n).size ≤ s n) (hfan : ∀ n, (C n).FanInAtMost (s n)) :
    Nonempty (PadSimEnv C k) := by
  obtain ⟨W, hbound⟩ := exists_wireWidth_poly k hs
  have _ := computableInPolyTime_padLen k
  obtain ⟨isOut, hisOut_pt, hisOut_spec⟩ := preimage_mem_P_of_mem_DTIME_id
    (encA := encProd encBits encNat) hDCL
    (g := fun p : List Bool × ℕ => TC0DCLQuery.mk 0 (padLen k p.1) p.2 0 0) (by polytime)
  choose isKind hisKind_pt hisKind_spec using fun code => preimage_mem_P_of_mem_DTIME_id
    (encA := encProd encBits encNat) hDCL
    (g := fun p : List Bool × ℕ => TC0DCLQuery.mk 1 (padLen k p.1) p.2 code 0) (by polytime)
  obtain ⟨isEdge, hisEdge_pt, hisEdge_spec⟩ := preimage_mem_P_of_mem_DTIME_id
    (encA := encProd encSlotQuery encNat) hDCL
    (g := fun p : SlotQuery × ℕ => TC0DCLQuery.mk 2 (padLen k p.1.word) p.1.gate p.1.slot p.2)
    (by polytime)
  exact ⟨⟨s, W, hbound, hsize, hfan, isOut, hisOut_pt, hisOut_spec,
    isKind, hisKind_pt, hisKind_spec, isEdge, hisEdge_pt, hisEdge_spec⟩⟩

/-- Wire evaluation language at bounded depth `ℓ`, encoded onto raw bit words. -/
private def wireLang (C : ∀ n, Circuit Unbounded.extSignature n 1) (k ℓ : ℕ) : Set WireQuery :=
  {q | evalWireBounded (C (padLen k q.word)) (padInp k q.word) ℓ q.wire = true}

private def wireBits (C : ∀ n, Circuit Unbounded.extSignature n 1) (k ℓ : ℕ) : Set (List Bool) :=
  encWireQuery '' wireLang C k ℓ

private theorem wireBits_zero_mem_CountingLevel (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (k : ℕ) : wireBits C k 0 ∈ CountingLevel 0 encBits := by
  rw [CountingLevel_zero]
  refine mem_P_image wireQueryDecoder ?_
  have hN_pt := computableInPolyTime_padLen k
  have hbit_pt := computableInPolyTime_expPadBit k
  refine ⟨fun q => decide (q.wire < padLen k q.word) && expPadBit k q.word q.wire,
    by polytime, fun q => ?_⟩
  simp only [wireLang, Set.mem_ofPred_eq, evalWireBounded, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with hlt
  · simp only [hlt, true_and, padInp]
    rw [expPadBit_eq_getElem k q.word q.wire (by rw [← padLen_eq]; exact hlt)]
  · simp only [hlt, false_and]

/-- Combined level-`2 * ℓ + 1` oracle answering slot existence (`false :: _`) and child wire
truth (`true :: _`) relative to `wireBits C k ℓ`. -/
private def slotOracle {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) : Set (List Bool) :=
  taggedUnion
    (encSlotQuery '' {q : SlotQuery | ∃ v < 2 ^ env.W.eval q.word.length, env.isEdge (q, v) = true})
    (encSlotQuery '' {q : SlotQuery | ∃ v < 2 ^ env.W.eval q.word.length,
      env.isEdge (q, v) = true ∧ encWireQuery ⟨q.word, v⟩ ∈ wireBits C k ℓ})

private theorem slotOracle_mem_CountingLevel {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) {ℓ : ℕ} (ih : wireBits C k ℓ ∈ CountingLevel (2 * ℓ) encBits) :
    slotOracle env ℓ ∈ CountingLevel (2 * ℓ + 1) encBits := by
  classical
  let O := wireBits C k ℓ
  have hW_pt : ComputableInPolyTime (fun q : SlotQuery => env.W.eval q.word.length)
      encSlotQuery encUnary := by polytime
  have _ := env.hisEdge_pt
  have hslotTrue_P : ComputableInPolyTimeWithOracle O
      (fun p : SlotQuery × ℕ => env.isEdge p && decide (encWireQuery ⟨p.1.word, p.2⟩ ∈ O))
      (encProd encSlotQuery encNat) encBool :=
    ((computableInPolyTimeWithOracle_mem O).preprocess
      (ComputableInPolyTime.encoding_comp (by polytime))).map_with
      (g := fun p b => env.isEdge p && b) (by polytime)
  have hslotTrue_eq :
      {q : SlotQuery | ∃ v < 2 ^ env.W.eval q.word.length,
        (env.isEdge (q, v) && decide (encWireQuery ⟨q.word, v⟩ ∈ O)) = true} =
      {q : SlotQuery | ∃ v < 2 ^ env.W.eval q.word.length,
        env.isEdge (q, v) = true ∧ encWireQuery ⟨q.word, v⟩ ∈ O} := by
    ext q
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact taggedUnion_mem_CountingLevel
    ⟨O, ih, mem_PPWithOracle_image slotQueryDecoder
      (exists_lt_two_pow_mem_PPWithOracle (env.hisEdge_pt.computableInPolyTimeWithOracle O) hW_pt)⟩
    ⟨O, ih, mem_PPWithOracle_image slotQueryDecoder
      (hslotTrue_eq ▸ exists_lt_two_pow_mem_PPWithOracle hslotTrue_P hW_pt)⟩

private noncomputable def hasSlotFn {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) (g j : ℕ) : Bool :=
  @decide ((false :: encSlotQuery ⟨x, g, j⟩) ∈ slotOracle env ℓ) (Classical.propDecidable _)

private noncomputable def slotTrueFn {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) (g j : ℕ) : Bool :=
  @decide ((true :: encSlotQuery ⟨x, g, j⟩) ∈ slotOracle env ℓ) (Classical.propDecidable _)

private theorem wire_toNat_lt_two_pow {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (x : List Bool) (w : Wire (padLen k x) (C (padLen k x)).size) :
    w.toNat < 2 ^ env.W.eval x.length :=
  lt_of_lt_of_le (Wire.toNat_lt w)
    ((Nat.add_le_add_left (env.hsize (padLen k x)) _).trans (env.hbound x).le)

private theorem hasSlotFn_eq {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) {g : ℕ} (hg : g < (C (padLen k x)).size)
    (j : ℕ) :
    hasSlotFn env ℓ x g j = decide (j < ((C (padLen k x)).program.lines ⟨g, hg⟩).op.arity) := by
  rw [Bool.eq_iff_iff]
  simp only [hasSlotFn, slotOracle, taggedUnion, Set.mem_ofPred_eq, List.headD_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons, decide_eq_true_eq,
    encSlotQuery.injective.mem_set_image]
  constructor
  · rintro ⟨v, _, hv⟩
    have hdcl := (env.hisEdge_spec (⟨x, g, j⟩, v)).mpr hv
    dsimp only [directConnectionLanguage, Set.mem_ofPred_eq] at hdcl
    exact hdcl.2.1
  · intro hj
    let w := ((C (padLen k x)).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩
    exact ⟨w.toNat, wire_toNat_lt_two_pow env x w,
      (env.hisEdge_spec (⟨x, g, j⟩, w.toNat)).mp ⟨hg, hj, rfl⟩⟩

private theorem slotTrueFn_eq {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) {g : ℕ} (hg : g < (C (padLen k x)).size)
    {j : ℕ} (hj : j < ((C (padLen k x)).program.lines ⟨g, hg⟩).op.arity) :
    slotTrueFn env ℓ x g j =
      evalWireBounded (C (padLen k x)) (padInp k x) ℓ
        (((C (padLen k x)).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat := by
  rw [Bool.eq_iff_iff]
  simp only [slotTrueFn, slotOracle, taggedUnion, Set.mem_ofPred_eq, List.headD_cons, ↓reduceIte,
    List.tail_cons, decide_eq_true_eq, encSlotQuery.injective.mem_set_image,
    wireBits, encWireQuery.injective.mem_set_image, wireLang]
  constructor
  · rintro ⟨v, _, hv_edge, hv_eval⟩
    have hdcl := (env.hisEdge_spec (⟨x, g, j⟩, v)).mpr hv_edge
    dsimp only [directConnectionLanguage, Set.mem_ofPred_eq] at hdcl
    obtain ⟨_, _, hv_eq⟩ := hdcl
    rw [hv_eq]
    exact hv_eval
  · intro hev
    let w := ((C (padLen k x)).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩
    exact ⟨w.toNat, wire_toNat_lt_two_pow env x w,
      (env.hisEdge_spec (⟨x, g, j⟩, w.toNat)).mp ⟨hg, hj, rfl⟩, hev⟩

/-- Majority verifier for depth `ℓ + 1` wire evaluation relative to `slotOracle env ℓ`. -/
private noncomputable def wireStepVerifier {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (z : WireQuery × List Bool) : Bool :=
  let x := z.1.word
  let u := z.1.wire
  let r := env.W.eval x.length
  let c₁ := z.2.headD false
  let c₂ := z.2.tail.headD false
  let j := ofBits (z.2.tail.tail.take r)
  if u < padLen k x then expPadBit k x u
  else
    let g := u - padLen k x
    if env.isKind 0 (x, g) then !(slotTrueFn env ℓ x g 0)
    else if env.isKind 1 (x, g) then
      if c₁ then decide (j = 0) else (!(hasSlotFn env ℓ x g j) || slotTrueFn env ℓ x g j)
    else if env.isKind 2 (x, g) then
      if c₁ then true else (hasSlotFn env ℓ x g j && slotTrueFn env ℓ x g j)
    else if env.isKind 3 (x, g) then
      if c₁ then (if j = 0 then true else c₂)
      else (if hasSlotFn env ℓ x g j then slotTrueFn env ℓ x g j else c₂)
    else false

/-- Private input record `(query, witness, slotZero, hasSlot, slotTrue)` for `wireStepComb` and
its per-gate branch helpers, replacing `.1.1`/`.1.2`/`.2.2.1`/`.2.2.2` projection chains. -/
private structure WireStepIn where
  /-- Wire query `(word, wire)`. -/
  query : WireQuery
  /-- Verifier witness bitstring. -/
  witness : List Bool
  /-- Oracle bit for slot `0`. -/
  slotZero : Bool
  /-- Oracle bit testing whether the addressed slot exists. -/
  hasSlot : Bool
  /-- Oracle bit for the addressed slot's value. -/
  slotTrue : Bool

/-- Private right-nested encoding of `WireStepIn` (`query`, `witness`, `slotZero`, `hasSlot`,
`slotTrue`). -/
private enc_structure encWireStepIn : WireStepIn where
  query : encWireQuery,
  witness : encBits,
  slotZero : encBool,
  hasSlot : encBool,
  slotTrue : encBool

private def wireStepBrAnd {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (p : WireStepIn) : Bool :=
  if p.witness.headD false then
    decide (ofBits (p.witness.tail.tail.take (env.W.eval p.query.word.length)) = 0)
  else (!p.hasSlot || p.slotTrue)

private def wireStepBrOr (p : WireStepIn) : Bool :=
  if p.witness.headD false then true else (p.hasSlot && p.slotTrue)

private def wireStepBrMaj {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (p : WireStepIn) : Bool :=
  if p.witness.headD false then
    (if ofBits (p.witness.tail.tail.take (env.W.eval p.query.word.length)) = 0 then true
     else p.witness.tail.headD false)
  else (if p.hasSlot then p.slotTrue else p.witness.tail.headD false)

private def wireStepComb {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (p : WireStepIn) : Bool :=
  if p.query.wire < padLen k p.query.word then expPadBit k p.query.word p.query.wire
  else if env.isKind 0 (p.query.word, p.query.wire - padLen k p.query.word) then !p.slotZero
  else if env.isKind 1 (p.query.word, p.query.wire - padLen k p.query.word) then wireStepBrAnd env p
  else if env.isKind 2 (p.query.word, p.query.wire - padLen k p.query.word) then wireStepBrOr p
  else if env.isKind 3 (p.query.word, p.query.wire - padLen k p.query.word) then wireStepBrMaj env p
  else false

private theorem computableInPolyTime_wireStepComb {C : ∀ n, Circuit Unbounded.extSignature n 1}
    {k : ℕ} (env : PadSimEnv C k) :
    ComputableInPolyTime (wireStepComb env) encWireStepIn encBool := by
  have hN_pt := computableInPolyTime_padLen k
  have hbit_pt := computableInPolyTime_expPadBit k
  have hk0 := env.hisKind_pt 0
  have hk1 := env.hisKind_pt 1
  have hk2 := env.hisKind_pt 2
  have hk3 := env.hisKind_pt 3
  have hAnd : ComputableInPolyTime (wireStepBrAnd env) encWireStepIn encBool := by
    polytime [wireStepBrAnd]
  have hOr : ComputableInPolyTime wireStepBrOr encWireStepIn encBool := by
    polytime [wireStepBrOr]
  have hMaj : ComputableInPolyTime (wireStepBrMaj env) encWireStepIn encBool := by
    polytime [wireStepBrMaj]
  polytime [wireStepComb]

private theorem computableInPolyTimeWithOracle_wireStepVerifier
    {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) :
    ComputableInPolyTimeWithOracle (slotOracle env ℓ) (wireStepVerifier env ℓ)
      (encProd encWireQuery encBits) encBool := by
  classical
  let O' := slotOracle env ℓ
  have _ := computableInPolyTime_padLen k
  have _ : ComputableInPolyTime (fun s : SlotQuery => encSlotQuery s) encSlotQuery encBits :=
    .of_eq fun _ => rfl
  have htri :=
    ((computableInPolyTimeWithOracle_mem O').preprocess (input := encProd encWireQuery encBits)
      (g := fun z : WireQuery × List Bool =>
        true :: encSlotQuery ⟨z.1.word, z.1.wire - padLen k z.1.word, 0⟩) (by polytime)).prod <|
    ((computableInPolyTimeWithOracle_mem O').preprocess (input := encProd encWireQuery encBits)
      (g := fun z : WireQuery × List Bool => false :: encSlotQuery ⟨z.1.word,
        z.1.wire - padLen k z.1.word, ofBits (z.2.tail.tail.take (env.W.eval z.1.word.length))⟩)
      (by polytime)).prod <|
    (computableInPolyTimeWithOracle_mem O').preprocess (input := encProd encWireQuery encBits)
      (g := fun z : WireQuery × List Bool => true :: encSlotQuery ⟨z.1.word,
        z.1.wire - padLen k z.1.word, ofBits (z.2.tail.tail.take (env.W.eval z.1.word.length))⟩)
      (by polytime)
  exact htri.map_with (g := fun z t => wireStepComb env ⟨z.1, z.2, t.1, t.2.1, t.2.2⟩)
    ((computableInPolyTime_wireStepComb env).comp (by polytime))

private theorem wireStepVerifier_take_eq {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) (u : ℕ) (w : List Bool) :
    wireStepVerifier env ℓ (⟨x, u⟩, w) =
      wireStepVerifier env ℓ (⟨x, u⟩, w.take (env.W.eval x.length + 2)) := by
  rcases w with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
  · rfl
  · rfl
  · simp only [wireStepVerifier, show env.W.eval x.length + 2 = (env.W.eval x.length + 1) + 1 by
      omega, List.take_succ_cons, List.headD_cons, List.tail_cons, List.take_take, Nat.min_self]
    rfl

private theorem ofFn_add_two_parts (r : ℕ) (s : Fin (r + 2) → Bool) :
    (List.ofFn s).headD false = s 0 ∧
    (List.ofFn s).tail.headD false = s ⟨1, by omega⟩ ∧
    (List.ofFn s).tail.tail.take r =
      List.ofFn (fun i : Fin r => s ⟨i.val + 2, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.ofFn_succ]
    rfl
  · rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ]
    rfl
  · rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ, List.tail_cons,
      List.take_of_length_le List.length_ofFn.le]
    rfl

private theorem const_strictMajority_iff (n : ℕ) (b : Bool) :
    (2 ^ n < 2 * (univ.filter fun _ : Fin n → Bool => b = true).card) ↔ b = true := by
  cases b <;> simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

private theorem isKind_eq_of_lt {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (x : List Bool) {g : ℕ} (hg : g < (C (padLen k x)).size) (code : ℕ) :
    env.isKind code (x, g) =
      decide ((TC0GateKind.ofExtOp ((C (padLen k x)).program.lines ⟨g, hg⟩).op).toNat = code) := by
  rw [Bool.eq_iff_iff, ← env.hisKind_spec code (x, g), decide_eq_true_eq]
  exact ⟨fun ⟨_, hk, _⟩ => hk, fun hk => ⟨hg, hk, rfl⟩⟩

/-- Gate-wire case of `wireStepVerifier` correctness across `not`, `and`, `or`, and `maj` gates. -/
private theorem wireStepVerifier_gate_iff {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) (x : List Bool) {u : ℕ} (huN : ¬ u < padLen k x)
    (hg : u - padLen k x < (C (padLen k x)).size) :
    (2 ^ (env.W.eval x.length + 2) <
      2 * acceptCount (wireStepVerifier env ℓ) ⟨x, u⟩ (env.W.eval x.length + 2)) ↔
      Unbounded.extInterpretation majority ((C (padLen k x)).program.lines ⟨u - padLen k x, hg⟩).op
        (fun j => evalWireBounded (C (padLen k x)) (padInp k x) ℓ
          (((C (padLen k x)).program.lines ⟨u - padLen k x, hg⟩).wires j).toNat) = true := by
  set r := env.W.eval x.length
  set g := u - padLen k x
  have harity : ((C (padLen k x)).program.lines ⟨g, hg⟩).op.arity ≤ 2 ^ r :=
    (arity_lines_le_of_fanInAtMost (C (padLen k x)).program (env.hfan (padLen k x)) ⟨g, hg⟩).trans
      ((Nat.le_add_left _ _).trans (env.hbound x).le)
  have hkind := isKind_eq_of_lt env x hg
  have hslot := hasSlotFn_eq env ℓ x hg
  have htrue (j : Fin ((C (padLen k x)).program.lines ⟨g, hg⟩).op.arity) :
      slotTrueFn env ℓ x g j.val =
        evalWireBounded (C (padLen k x)) (padInp k x) ℓ
          (((C (padLen k x)).program.lines ⟨g, hg⟩).wires j).toNat :=
    slotTrueFn_eq env ℓ x hg j.isLt
  generalize hline : (C (padLen k x)).program.lines ⟨g, hg⟩ = line at harity hkind hslot htrue ⊢
  rcases line with ⟨op, wires⟩
  dsimp only at harity hkind hslot htrue ⊢
  have hk (c : ℕ) (b : Bool) (h : decide ((TC0GateKind.ofExtOp op).toNat = c) = b) :
      env.isKind c (x, g) = b := (hkind c).trans h
  cases op with
  | ac op =>
    cases op with
    | not =>
      simp only [acceptCount, wireStepVerifier, huN, ↓reduceIte, g, hk 0 true rfl,
        const_strictMajority_iff, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
      simpa only [Fin.val_zero] using Iff.of_eq (congrArg (fun b => (!b) = true) (htrue 0))
    | and m =>
      refine (iff_of_eq (congrArg (fun k => 2 ^ (r + 2) < 2 * k)
        (congrArg Finset.card (Finset.filter_congr fun s _ => by
          obtain ⟨hs0, -, hsr⟩ := ofFn_add_two_parts r s
          simp only [wireStepVerifier, huN, ↓reduceIte, g, hk 0 false rfl, hk 1 true rfl,
            Bool.false_eq_true, hs0, hsr, r])))).trans
        ((card_filter_and_double harity (hasSlotFn env ℓ x g) (slotTrueFn env ℓ x g)
            fun j _ => hslot j).trans ?_)
      simp only [Unbounded.extInterpretation_ac, Unbounded.interpretation_and, decide_eq_true_eq]
      exact forall_congr' fun j => by rw [htrue j]
    | or m =>
      refine (iff_of_eq (congrArg (fun k => 2 ^ (r + 2) < 2 * k)
        (congrArg Finset.card (Finset.filter_congr fun s _ => by
          obtain ⟨hs0, -, hsr⟩ := ofFn_add_two_parts r s
          simp only [wireStepVerifier, huN, ↓reduceIte, g, hk 0 false rfl, hk 1 false rfl,
            hk 2 true rfl, Bool.false_eq_true, hs0, hsr, r])))).trans
        ((card_filter_or_double harity (hasSlotFn env ℓ x g) (slotTrueFn env ℓ x g)
            fun j _ => hslot j).trans ?_)
      simp only [Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
      exact exists_congr fun j => by rw [htrue j]
  | gate m =>
    refine (iff_of_eq (congrArg (fun k => 2 ^ (r + 2) < 2 * k)
      (congrArg Finset.card (Finset.filter_congr fun s _ => by
        obtain ⟨hs0, hs1, hsr⟩ := ofFn_add_two_parts r s
        simp only [wireStepVerifier, huN, ↓reduceIte, g, hk 0 false rfl, hk 1 false rfl,
          hk 2 false rfl, hk 3 true rfl, Bool.false_eq_true, hs0, hs1, hsr, r])))).trans
      ((card_filter_maj_double harity (hasSlotFn env ℓ x g) (slotTrueFn env ℓ x g)
          fun j _ => hslot j).trans ?_)
    simp only [Unbounded.extInterpretation_gate]
    exact iff_of_eq (congrArg (fun b => b = true)
      (congrArg (majority m) (funext fun j => htrue j)))

private theorem wireBits_succ_mem_CountingLevel
    {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) {ℓ : ℕ} (ih : wireBits C k ℓ ∈ CountingLevel (2 * ℓ) encBits) :
    wireBits C k (ℓ + 1) ∈ CountingLevel (2 * (ℓ + 1)) encBits := by
  rw [show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 by omega]
  refine ⟨slotOracle env ℓ, slotOracle_mem_CountingLevel env ih,
    mem_PPWithOracle_image wireQueryDecoder
      ⟨env.W + 2, wireStepVerifier env ℓ, computableInPolyTimeWithOracle_wireStepVerifier env ℓ,
        fun ⟨x, u⟩ => ?_⟩⟩
  set r := env.W.eval x.length
  have hrle : r + 2 ≤ (env.W + 2).eval (encWireQuery ⟨x, u⟩).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat, r]
    exact Nat.add_le_add_right
      (Polynomial.eval_mono env.W (by enc_len [encWireQuery_apply, encWireQueryFields])) 2
  rw [strictMajority_take_iff hrle (wireStepVerifier_take_eq env ℓ x u)]
  simp only [wireLang, Set.mem_ofPred_eq, evalWireBounded]
  by_cases huN : u < padLen k x
  · simp only [huN, ↓reduceDIte, acceptCount, wireStepVerifier, ↓reduceIte,
      const_strictMajority_iff, padInp]
    rw [expPadBit_eq_getElem k x u (by rw [← padLen_eq]; exact huN)]
  · simp only [huN, ↓reduceDIte]
    by_cases hg : u - padLen k x < (C (padLen k x)).size
    · simp only [hg, ↓reduceDIte]
      exact (wireStepVerifier_gate_iff env ℓ x huN hg).symm
    · have hnoKind (code : ℕ) : env.isKind code (x, u - padLen k x) = false :=
        Bool.eq_false_iff.mpr fun h => hg ((env.hisKind_spec code (x, u - padLen k x)).mpr h).1
      simp only [hg, ↓reduceDIte, Bool.false_eq_true, acceptCount, wireStepVerifier, huN,
        ↓reduceIte, hnoKind, Finset.filter_false, Finset.card_empty]
      exact iff_of_false id (Nat.not_lt_zero _)

private theorem wireBits_mem_CountingLevel {C : ∀ n, Circuit Unbounded.extSignature n 1} {k : ℕ}
    (env : PadSimEnv C k) (ℓ : ℕ) :
    wireBits C k ℓ ∈ CountingLevel (2 * ℓ) encBits := by
  induction ℓ with
  | zero => exact wireBits_zero_mem_CountingLevel C k
  | succ ℓ ih => exact wireBits_succ_mem_CountingLevel env ih

/-- **Allender's exponential-padding simulation of `DLOGTIME`-uniform `TC⁰` into `CH`**:
if the exponentially padded language `ArthurMerlin.expPadWord k '' A` belongs to
`DLOGTIMEUniformTC0`, then `A` belongs to `CountingLevel d encBits` for a fixed finite level `d`
(specifically `2 * depth + 1`). -/
theorem exists_mem_CountingLevel_of_expPadWord_mem_DLOGTIMEUniformTC0
    {A : Set (List Bool)} {k : ℕ}
    (hpad : ArthurMerlin.expPadWord k '' A ∈ DLOGTIMEUniformTC0) :
    ∃ d, A ∈ CountingLevel d encBits := by
  classical
  obtain ⟨C, d, s, hs, hDCL, hC⟩ := hpad
  obtain ⟨env⟩ := exists_padSimEnv (k := k) hs hDCL (fun n => (hC n).2.2.1) (fun n => (hC n).2.2.2)
  refine ⟨2 * d + 1, wireBits C k d, wireBits_mem_CountingLevel env d, ?_⟩
  have _ := env.hisOut_pt
  have htop_P : ComputableInPolyTimeWithOracle (wireBits C k d)
      (fun p : List Bool × ℕ => env.isOut p && decide (encWireQuery ⟨p.1, p.2⟩ ∈ wireBits C k d))
      (encProd encBits encNat) encBool :=
    ((computableInPolyTimeWithOracle_mem (wireBits C k d)).preprocess
      (ComputableInPolyTime.encoding_comp (by polytime))).map_with
      (g := fun p b => env.isOut p && b) (by polytime)
  have htop := exists_lt_two_pow_mem_PPWithOracle htop_P
    (by polytime : ComputableInPolyTime (fun x : List Bool => env.W.eval x.length) encBits encUnary)
  have hA_eq : A = {x : List Bool | ∃ u < 2 ^ env.W.eval x.length,
      (env.isOut (x, u) && decide (encWireQuery ⟨x, u⟩ ∈ wireBits C k d)) = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, wireBits,
      encWireQuery.injective.mem_set_image, wireLang]
    have hofFn : List.ofFn (padInp k x) = ArthurMerlin.expPadWord k x :=
      List.ext_getElem (by rw [List.length_ofFn, padLen_eq]) fun _ _ _ => by simp [padInp]
    have hslice : Language.slice (ArthurMerlin.expPadWord k '' A : Language Bool)
        (padLen k x) (padInp k x) = true ↔
        List.ofFn (padInp k x) ∈ ArthurMerlin.expPadWord k '' A := Language.slice_eq_true_iff
    have hmem_slice : x ∈ A ↔
        (C (padLen k x)).eval (Unbounded.extInterpretation majority) (padInp k x) 0 = true := by
      rw [congrFun ((hC (padLen k x)).1 (padInp k x)) 0, single_apply, hslice, hofFn,
        (ArthurMerlin.expPadWord_injective k).mem_set_image]
    have heval_out : evalWireBounded (C (padLen k x)) (padInp k x) d
          ((C (padLen k x)).outputs 0).toNat =
        (C (padLen k x)).eval (Unbounded.extInterpretation majority) (padInp k x) 0 :=
      evalWireBounded_eq_trace (C (padLen k x)) (padInp k x) d ((C (padLen k x)).outputs 0)
        (((C (padLen k x)).outputDepths_le_depth 0).trans (hC (padLen k x)).2.1)
    rw [hmem_slice, ← heval_out]
    exact ⟨fun hx => ⟨((C (padLen k x)).outputs 0).toNat,
        wire_toNat_lt_two_pow env x ((C (padLen k x)).outputs 0),
        (env.hisOut_spec (x, _)).mp ⟨rfl, rfl, rfl⟩, hx⟩,
      fun ⟨u, _, hout, hev⟩ => ((env.hisOut_spec (x, u)).mpr hout).1 ▸ hev⟩
  rwa [hA_eq]

/-- If `PP encBits ⊆ DLOGTIMEUniformTC0`, then every language in `PEXP encBits` belongs to some
finite level `CountingLevel d encBits` of the counting hierarchy. -/
theorem exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0
    (h : PP encBits ⊆ DLOGTIMEUniformTC0) {A : Set (List Bool)} (hA : A ∈ PEXP encBits) :
    ∃ d, A ∈ CountingLevel d encBits := by
  obtain ⟨k, hk⟩ := exists_expPadWord_image_mem_PP_of_mem_PEXP hA
  exact exists_mem_CountingLevel_of_expPadWord_mem_DLOGTIMEUniformTC0 (h hk)

/-! ### Unconditional `PP ⊄ DLOGTIME-uniform TC⁰` -/

/-- **Unconditional separation `PP ⊄ DLOGTIME-uniform TC⁰`** [Allender1999],
[BuhrmanFortnowThierauf1998]: `PP encBits` is not contained in `DLOGTIMEUniformTC0`.

Assuming `PP encBits ⊆ DLOGTIMEUniformTC0`:
1. `PP encBits ⊆ PPolyOn encBits` via `DLOGTIMEUniformTC0_subset_PPoly`.
2. `CountingLevel d encBits ⊆ PPolyOn encBits` for every `d` via
   `CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn`.
3. Every `A ∈ MAEXP encBits` lies in `PEXP encBits` (`MAEXP_subset_PEXP`), hence in
   `CountingLevel d encBits` for some `d`
   (`exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0`), hence in
   `PPolyOn encBits`, contradicting `not_MAEXP_subset_PPolyOn`. -/
theorem not_PP_subset_DLOGTIMEUniformTC0 : ¬ PP encBits ⊆ DLOGTIMEUniformTC0 := by
  intro hPP_TC0
  have hPP_PPoly : PP encBits ⊆ PPolyOn encBits := fun _ hL =>
    mem_PPolyOn_encBits_iff.mpr (DLOGTIMEUniformTC0_subset_PPoly (hPP_TC0 hL))
  refine not_MAEXP_subset_PPolyOn fun _ hA => ?_
  obtain ⟨d, hd⟩ := exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0
    hPP_TC0 (MAEXP_subset_PEXP hA)
  exact CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn hPP_PPoly d hd

end Cslib.Complexity
