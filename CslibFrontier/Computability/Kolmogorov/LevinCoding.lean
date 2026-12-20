/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Algorithmic probability and Levin's coding theorem

For any description method `M : DescriptionMethod α`, the *algorithmic* (or *a priori*)
*probability* of `x : α` is the probability that a prefix-free program halts with output `x`:

  `M.universalProb x = ∑' p : {p : List Bool // M.Produces p x}, (2 : ℝ)⁻¹ ^ p.1.length`.

When `M` is prefix-free (`M.IsPrefixFree`), the fibers `{p // M.Produces p x}` partition
`M.haltingSet`, so `∑' x, M.universalProb x = M.chaitinOmega ≤ 1`
(`IsPrefixFree.tsum_universalProb_eq_chaitinOmega`).

A function `μ : α → ℝ` is *lower semicomputable* (`IsLowerSemicomputable μ`) when its strict
rational lower graph `{(x, a, b, c) | ((a : ℝ) - (b : ℝ)) / (c + 1) < μ x}` (`a, b, c : ℕ`,
ranging over all signed rationals `ℚ`) is recursively enumerable (`REPred`). For nonnegative
functions (`∀ x, 0 ≤ μ x`), testing nonnegative rationals (`b = 0`) is equivalent
(`isLowerSemicomputable_iff_nat_div_lt`), while signed numerators `a - b` properly reject strictly
negative uncomputable functions.

Using the online **Kraft–Chaitin theorem** (`CslibFrontier.Computability.Kolmogorov.KraftChaitin`),
every lower-semicomputable discrete semimeasure satisfies `K(x) ≤ -log₂ μ(x) + O(1)`
(`exists_le_two_pow_mul_universalPrefix_of_isLowerSemicomputable`,
`exists_complexity_universalPrefix_le_neg_logb_of_isLowerSemicomputable`). Since `universalProb` is
lower semicomputable for every prefix-free partial recursive machine (`universalPrefix`,
`universalPrefixBits`, and also the marginal semimeasure `fun x => ∑' y, m (Nat.pair x y)`),
this yields **Levin's coding theorem** [LiVitanyi2019, ShenUspenskyVereshchagin2017]:

  `2⁻¹ ^ K(x) ≤ m(x) ≤ 2 ^ c * 2⁻¹ ^ K(x)` and `|K(x) + log₂ m(x)| ≤ c`,

and universality of `universalPrefix.universalProb` and `universalPrefixBits.universalProb`
among all lower-semicomputable discrete semimeasures.

## Main definitions

* `Cslib.Kolmogorov.DescriptionMethod.universalProb`: algorithmic probability `m_M(x)`.
* `Cslib.Kolmogorov.IsLowerSemicomputable`: lower-semicomputability via r.e. rational lower graph.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.IsPrefixFree.tsum_universalProb_eq_chaitinOmega`:
  `∑' x, M.universalProb x = M.chaitinOmega`.
* `Cslib.Kolmogorov.DescriptionMethod.two_inv_pow_complexity_le_universalProb`:
  `2⁻¹ ^ K_M(x) ≤ M.universalProb x`.
* `Cslib.Kolmogorov.isLowerSemicomputable_universalProb_of_partrec_eval`,
  `Cslib.Kolmogorov.isLowerSemicomputable_universalProb_universalPrefix`,
  `Cslib.Kolmogorov.isLowerSemicomputable_universalProb_universalPrefixBits`,
  `Cslib.Kolmogorov.isLowerSemicomputable_universalProb_marginal`: lower semicomputability of
  algorithmic probability and its marginal.
* `Cslib.Kolmogorov.exists_le_complexity_of_isLowerSemicomputable`,
  `MinorizesPrefixPartrec.exists_le_two_pow_mul_complexity_of_isLowerSemicomputable`,
  `Cslib.Kolmogorov.exists_le_two_pow_mul_universalPrefix_of_isLowerSemicomputable`,
  `Cslib.Kolmogorov.exists_complexity_universalPrefix_le_neg_logb_of_isLowerSemicomputable`:
  coding upper bound `μ(x) ≤ 2^c · 2⁻¹ ^ K(x)` (`K(x) ≤ -log₂ μ(x) + c`).
* `Cslib.Kolmogorov.levin_coding_universalPrefix`,
  `Cslib.Kolmogorov.levin_coding_universalPrefixBits`,
  `Cslib.Kolmogorov.exists_abs_complexity_add_logb_universalProb_universalPrefix_le`,
  `Cslib.Kolmogorov.exists_abs_complexity_add_logb_universalProb_universalPrefixBits_le`,
  `Cslib.Kolmogorov.exists_mul_universalProb_universalPrefix_ge`,
  `Cslib.Kolmogorov.exists_mul_universalProb_universalPrefixBits_ge`: **Levin's coding theorem**
  and universality of the Solomonoff–Levin prior.

## References

* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators Filter Topology

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec Filter

namespace DescriptionMethod

/-! ### Algorithmic probability -/

/-- Algorithmic (*a priori*) probability `m_M(x) = ∑' {p // M.Produces p x}, 2⁻¹ ^ |p|`
[LiVitanyi2019]. -/
@[expose] noncomputable def universalProb {α : Type*} (M : DescriptionMethod α) (x : α) : ℝ :=
  ∑' p : {p : List Bool // M.Produces p x}, (2 : ℝ)⁻¹ ^ p.val.length

theorem universalProb_nonneg {α : Type*} (M : DescriptionMethod α) (x : α) :
    0 ≤ M.universalProb x :=
  tsum_nonneg fun _ => by positivity

theorem IsPrefixFree.summable_universalProb_program {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) (x : α) :
    Summable fun p : {p : List Bool // M.Produces p x} => (2 : ℝ)⁻¹ ^ p.val.length :=
  hM.summable_two_inv_pow_length.comp_injective
    (i := fun p : {p : List Bool // M.Produces p x} => (⟨p.val, x, p.property⟩ : M.haltingSet))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

private noncomputable def haltingSigmaEquiv {α : Type*} (M : DescriptionMethod α) :
    (x : α) × {p : List Bool // M.Produces p x} ≃ M.haltingSet :=
  Equiv.ofBijective (fun xp => ⟨xp.2.val, xp.1, xp.2.property⟩)
    ⟨fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ heq => by
      cases Subtype.mk.inj heq
      cases h₁.unique h₂
      rfl,
    fun ⟨p, x, hp⟩ => ⟨⟨x, p, hp⟩, rfl⟩⟩

private theorem summable_haltingSigmaEquiv {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) :
    Summable fun xp : (x : α) × {p : List Bool // M.Produces p x} =>
      (2 : ℝ)⁻¹ ^ xp.2.val.length :=
  (Equiv.summable_iff (haltingSigmaEquiv M)).mpr hM.summable_two_inv_pow_length

theorem IsPrefixFree.summable_universalProb {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) : Summable M.universalProb :=
  (summable_haltingSigmaEquiv hM).sigma

/-- The total algorithmic probability across all outputs equals Chaitin's halting probability
`Ω`. -/
theorem IsPrefixFree.tsum_universalProb_eq_chaitinOmega {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) : ∑' x : α, M.universalProb x = M.chaitinOmega :=
  ((summable_haltingSigmaEquiv hM).tsum_sigma' hM.summable_universalProb_program).symm.trans <|
    (haltingSigmaEquiv M).tsum_eq fun q => (2 : ℝ)⁻¹ ^ q.val.length

theorem IsPrefixFree.universalProb_le_chaitinOmega {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) (x : α) : M.universalProb x ≤ M.chaitinOmega :=
  (hM.summable_universalProb.le_tsum x fun _ _ => universalProb_nonneg M _).trans_eq
    hM.tsum_universalProb_eq_chaitinOmega

theorem IsPrefixFree.universalProb_le_one {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) (x : α) : M.universalProb x ≤ 1 :=
  (hM.universalProb_le_chaitinOmega x).trans hM.chaitinOmega_le_one

private theorem summable_universalProb_natPair {M : DescriptionMethod ℕ} (hM : M.IsPrefixFree) :
    Summable fun xy : ℕ × ℕ => M.universalProb (Nat.pair xy.1 xy.2) :=
  (Equiv.summable_iff Nat.pairEquiv).mpr hM.summable_universalProb

/-- Summability of `y ↦ M.universalProb (Nat.pair x y)` for a prefix-free method `M` on `ℕ`. -/
theorem IsPrefixFree.summable_universalProb_pair {M : DescriptionMethod ℕ}
    (hM : M.IsPrefixFree) (x : ℕ) :
    Summable fun y : ℕ => M.universalProb (Nat.pair x y) :=
  (summable_universalProb_natPair hM).prod_factor x

/-- Summability of the first-coordinate marginal `x ↦ ∑' y, M.universalProb (Nat.pair x y)` for a
prefix-free method `M` on `ℕ`. -/
theorem IsPrefixFree.summable_universalProb_marginal {M : DescriptionMethod ℕ}
    (hM : M.IsPrefixFree) :
    Summable fun x : ℕ => ∑' y : ℕ, M.universalProb (Nat.pair x y) :=
  (summable_universalProb_natPair hM).prod

/-- The iterated pair sum `∑' x, ∑' y, M.universalProb (Nat.pair x y)` of a prefix-free method on
`ℕ` is at most `1`. -/
theorem IsPrefixFree.tsum_universalProb_pair_le_one {M : DescriptionMethod ℕ}
    (hM : M.IsPrefixFree) :
    (∑' x : ℕ, ∑' y : ℕ, M.universalProb (Nat.pair x y)) ≤ 1 := by
  rw [← (summable_universalProb_natPair hM).tsum_prod' hM.summable_universalProb_pair]
  exact ((Nat.pairEquiv.tsum_eq M.universalProb).trans
    hM.tsum_universalProb_eq_chaitinOmega).trans_le hM.chaitinOmega_le_one

/-- Shortest-program lower bound: `2⁻¹ ^ K_M(x) ≤ M.universalProb x` for every prefix-free
method whenever `M.ecomplexity x ≠ ⊤`. -/
theorem two_inv_pow_complexity_le_universalProb {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) {x : α} (hx : M.ecomplexity x ≠ ⊤) :
    (2 : ℝ)⁻¹ ^ M.complexity x ≤ M.universalProb x := by
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity hx
  exact hlen ▸ (hM.summable_universalProb_program x).le_tsum ⟨p, hp⟩ fun _ _ => by positivity

theorem two_inv_pow_complexity_universalPrefix_le (x : ℕ) :
    (2 : ℝ)⁻¹ ^ universalPrefix.complexity x ≤ universalPrefix.universalProb x :=
  two_inv_pow_complexity_le_universalProb isPrefixFree_universalPrefix
    (ecomplexity_universalPrefix_ne_top x)

theorem two_inv_pow_complexity_universalPrefixBits_le (x : List Bool) :
    (2 : ℝ)⁻¹ ^ universalPrefixBits.complexity x ≤ universalPrefixBits.universalProb x :=
  two_inv_pow_complexity_le_universalProb isPrefixFree_universalPrefixBits
    (ecomplexity_universalPrefixBits_ne_top x)

theorem universalProb_universalPrefix_pos (x : ℕ) : 0 < universalPrefix.universalProb x :=
  lt_of_lt_of_le (by positivity) (two_inv_pow_complexity_universalPrefix_le x)

theorem universalProb_universalPrefixBits_pos (x : List Bool) :
    0 < universalPrefixBits.universalProb x :=
  lt_of_lt_of_le (by positivity) (two_inv_pow_complexity_universalPrefixBits_le x)

end DescriptionMethod

open DescriptionMethod

/-! ### Lower-semicomputable discrete semimeasures -/

/-- A function `μ : α → ℝ` is *lower semicomputable* when its strict signed-rational lower graph
`{(x, a, b, c) | ((a : ℝ) - (b : ℝ)) / (c + 1) < μ x}` (`a, b, c : ℕ`, testing all rationals `ℚ`
via `a - b ∈ ℤ` and denominator `c + 1 ≥ 1`) is recursively enumerable (`REPred`). -/
@[expose] def IsLowerSemicomputable {α : Type*} [Primcodable α] (μ : α → ℝ) : Prop :=
  REPred fun p : α × ℕ × ℕ × ℕ =>
    match p with
    | (x, a, b, c) => ((a : ℝ) - (b : ℝ)) / ((c + 1 : ℕ) : ℝ) < μ x

/-- On nonnegative functions (`∀ x, 0 ≤ μ x`), lower semicomputability is equivalent to recursive
enumerability of the nonnegative rational lower graph (`(a : ℝ) / (c + 1) < μ x`), since every
strictly negative rational `(a - b) / (c + 1)` (`a < b`) strictly precedes `0 ≤ μ x`. -/
theorem isLowerSemicomputable_iff_nat_div_lt {α : Type*} [Primcodable α] {μ : α → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) :
    IsLowerSemicomputable μ ↔
      REPred fun p : α × ℕ × ℕ =>
        match p with
        | (x, a, c) => (a : ℝ) / ((c + 1 : ℕ) : ℝ) < μ x := by
  refine ⟨fun h => (h.comp (.pair .fst (.pair (Computable.fst.comp .snd)
      (.pair (.const 0) (Computable.snd.comp .snd))))).of_eq fun ⟨_, _, _⟩ => by simp,
    fun hnat => ?_⟩
  have ha : Computable fun p : α × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp .snd
  have hb : Computable fun p : α × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp .snd)
  refine (Partrec.cond (Primrec.nat_lt.decide.to_comp.comp ha hb) (Computable.const ()).partrec
    (hnat.comp (.pair .fst (.pair (Primrec.nat_sub.to_comp.comp ha hb)
      (Computable.snd.comp (Computable.snd.comp .snd)))))).dom_re.of_eq fun ⟨x, a, b, c⟩ => ?_
  rcases lt_or_ge a b with hab | hab
  · simp only [hab, decide_true, Bool.cond_true]
    exact ⟨fun _ => (div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr hab))
      (Nat.cast_pos.mpr (Nat.succ_pos c))).trans_le (hnn x), fun _ => trivial⟩
  · simp [not_lt.mpr hab, Part.assert, Nat.cast_sub hab]

/-- A function approximated monotonically from below by computable natural fractions `num x t /
den x t` is lower semicomputable. -/
theorem isLowerSemicomputable_of_computable_monotone_tendsto {α : Type*} [Primcodable α]
    {μ : α → ℝ} {num den : α → ℕ → ℕ} (hnum : Computable₂ num) (hden : Computable₂ den)
    (hpos : ∀ x t, 0 < den x t)
    (hmono : ∀ x, Monotone fun t => (num x t : ℝ) / (den x t : ℝ))
    (htend : ∀ x, Tendsto (fun t => (num x t : ℝ) / (den x t : ℝ)) atTop (𝓝 (μ x))) :
    IsLowerSemicomputable μ := by
  rw [isLowerSemicomputable_iff_nat_div_lt fun x =>
    ge_of_tendsto' (htend x) fun t => by positivity]
  have hpred : ComputablePred (Function.uncurry fun (q : α × ℕ × ℕ) (t : ℕ) =>
        q.2.1 * den q.1 t < num q.1 t * (q.2.2 + 1)) :=
    ComputablePred.nat_lt
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp .fst))
        (hden.comp (Computable.fst.comp .fst) .snd))
      (Primrec.nat_mul.to_comp.comp (hnum.comp (Computable.fst.comp .fst) .snd)
        (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp .fst))))
  refine (ForMathlib.ComputablePred.rePred_exists hpred).of_eq fun ⟨x, a, c⟩ => ?_
  have hiff (t : ℕ) : a * den x t < num x t * (c + 1) ↔
      (a : ℝ) / ((c + 1 : ℕ) : ℝ) < (num x t : ℝ) / (den x t : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr (hpos x t))]
    exact_mod_cast Iff.rfl
  simp_rw [hiff]
  exact ⟨fun ⟨t, ht⟩ => ht.trans_le ((hmono x).ge_of_tendsto (htend x) t),
    fun hlt => ((htend x).eventually_const_lt hlt).exists⟩

/-! ### Enumerating algorithmic probability of a prefix-free code -/

private theorem primrec_prefixCand (c : Code) : Primrec (prefixCand c) := by
  have hev : Primrec fun qt : List Bool × ℕ => Code.evaln qt.2 c (encode qt.1) :=
    Code.primrec_evaln.comp ((Primrec.snd.pair (.const c)).pair (Primrec.encode.comp .fst))
  have hmap : Primrec fun qt : List Bool × ℕ =>
      (Code.evaln qt.2 c (encode qt.1)).map fun y => (qt.1, y) :=
    Primrec.option_map hev (Primrec.pair (Primrec.fst.comp .fst) .snd)
  exact Primrec.option_bind .decode (hmap.comp .snd).to₂

private theorem mem_prefixCand_table_produces {c : Code} {n : ℕ} {q : List Bool} {y : ℕ}
    (h : (q, y) ∈ Nat.distinctValues (prefixCand c) n) : (ofCode c).Produces q y := by
  obtain ⟨_, -, hk⟩ := Nat.mem_distinctValues.mp h
  simp only [prefixCand, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hk
  obtain ⟨⟨_, t⟩, -, _, hy', rfl, rfl⟩ := hk
  exact ofCode_produces_iff.mpr (Code.evaln_complete.mpr ⟨t, hy'⟩)

private theorem produces_iff_exists_mem_prefixCand_table {c : Code} {q : List Bool} {y : ℕ} :
    (ofCode c).Produces q y ↔ ∃ n, (q, y) ∈ Nat.distinctValues (prefixCand c) n := by
  refine ⟨fun hprod => ?_, fun ⟨_, hn⟩ => mem_prefixCand_table_produces hn⟩
  obtain ⟨t, ht⟩ := Code.evaln_complete.mp (ofCode_produces_iff.mp hprod)
  exact ⟨encode (q, t) + 1, Nat.mem_distinctValues.mpr ⟨encode (q, t), Nat.lt_succ_self _,
    by simp [prefixCand, Option.mem_def.mp ht]⟩⟩

private theorem nodup_map_fst_prefixCand_table (c : Code) (n : ℕ) :
    ((Nat.distinctValues (prefixCand c) n).map Prod.fst).Nodup :=
  (Nat.nodup_distinctValues (prefixCand c) n).map_on fun _ ha _ hb heq =>
    Prod.ext heq <|
      (mem_prefixCand_table_produces ha).unique (heq ▸ mem_prefixCand_table_produces hb)

/-- Maximum length among a finite list of binary codewords. -/
@[expose] def codeMaxLen (L : List (List Bool)) : ℕ :=
  (L.map List.length).foldl max 0

/-- Integer-scaled dyadic Kraft sum `∑ w ∈ L, 2 ^ (codeMaxLen L - |w|)`. -/
@[expose] def codeScaledSum (L : List (List Bool)) : ℕ :=
  (L.map fun w => 2 ^ (codeMaxLen L - w.length)).sum

theorem primrec_codeMaxLen : Primrec codeMaxLen :=
  Primrec.list_foldl (Primrec.list_map .id (Primrec.list_length.comp .snd).to₂) (.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem primrec_codeScaledSum : Primrec codeScaledSum :=
  Primrec.list_sum <| Primrec.list_map .id <| Primrec₂.mk <| primrec_two_pow.comp <|
    Primrec.nat_sub.comp (primrec_codeMaxLen.comp .fst) (Primrec.list_length.comp .snd)

/-- Casting `codeScaledSum L` to `ℝ` equals the dyadic Kraft sum of `L` scaled by
`2 ^ codeMaxLen L`. -/
theorem natCast_codeScaledSum (L : List (List Bool)) :
    (codeScaledSum L : ℝ) =
      (L.map fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length).sum * (2 : ℝ) ^ codeMaxLen L := by
  rw [codeScaledSum, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
  refine congrArg List.sum <| List.map_congr_left fun w hw => ?_
  have hle : w.length ≤ codeMaxLen L := List.mem_le_foldl_max (List.mem_map_of_mem hw)
  rw [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, inv_pow, inv_mul_eq_div,
    eq_div_iff (by positivity), pow_sub_mul_pow _ hle]

private theorem isLowerSemicomputable_code_filtered {β : Type*} [Primcodable β]
    {c : Code} (hpf : (ofCode c).IsPrefixFree)
    {flt : β → ℕ → Bool} (hflt : Primrec₂ flt) :
    IsLowerSemicomputable fun b : β =>
      ∑' p : {p : List Bool // ∃ y, (ofCode c).Produces p y ∧ flt b y = true},
        (2 : ℝ)⁻¹ ^ p.val.length := by
  classical
  let L : β → ℕ → List (List Bool) := fun b n =>
    ((Nat.distinctValues (prefixCand c) n).filter fun qy => decide (flt b qy.2 = true)).map Prod.fst
  have hR : PrimrecRel fun (qy : List Bool × ℕ) (b : β) => flt b qy.2 = true :=
    Primrec.eq.comp (hflt.comp .snd (Primrec.snd.comp .fst)) (.const true)
  have hL : Primrec fun bx : β × ℕ => L bx.1 bx.2 :=
    Primrec.list_map
      (hR.listFilter.comp
        (((Primrec.distinctValues (f := fun (_ : Unit) => prefixCand c)
          (Primrec₂.mk ((primrec_prefixCand c).comp .snd))).comp (.const ()) .id).comp .snd)
        .fst)
      (Primrec.fst.comp .snd).to₂
  have hsum_eq (b : β) (n : ℕ) :
      (codeScaledSum (L b n) : ℝ) / ((2 ^ codeMaxLen (L b n) : ℕ) : ℝ) =
        ∑ w ∈ (L b n).toFinset, (2 : ℝ)⁻¹ ^ w.length := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity), natCast_codeScaledSum,
      List.sum_toFinset _ ((nodup_map_fst_prefixCand_table c n).sublist
        (List.filter_sublist.map Prod.fst))]
  have hL_mono {b : β} {m n : ℕ} (hmn : m ≤ n) : (L b m).toFinset ⊆ (L b n).toFinset :=
    fun _ hw => List.mem_toFinset.mpr <|
      (((Nat.distinctValues_prefix (prefixCand c) hmn).sublist.filter _).map Prod.fst).subset
        (List.mem_toFinset.mp hw)
  have hmono (b : β) : Monotone fun n =>
      (codeScaledSum (L b n) : ℝ) / ((2 ^ codeMaxLen (L b n) : ℕ) : ℝ) := fun m n hmn =>
    ((hsum_eq b m).trans_le (Finset.sum_le_sum_of_subset_of_nonneg (hL_mono hmn)
      fun _ _ _ => by positivity)).trans_eq (hsum_eq b n).symm
  refine isLowerSemicomputable_of_computable_monotone_tendsto
    (num := fun b n => codeScaledSum (L b n)) (den := fun b n => 2 ^ codeMaxLen (L b n))
    (primrec_codeScaledSum.comp hL).to_comp.to₂
    ((primrec_two_pow.comp primrec_codeMaxLen).comp hL).to_comp.to₂
    (fun _ _ => Nat.two_pow_pos _) hmono fun b => ?_
  let P : Set (List Bool) := {p | ∃ y, (ofCode c).Produces p y ∧ flt b y = true}
  have hs : Summable fun p : P => (2 : ℝ)⁻¹ ^ p.val.length :=
    hpf.summable_two_inv_pow_length.comp_injective
      (i := fun p : P =>
        (⟨p.val, p.property.choose, p.property.choose_spec.1⟩ : (ofCode c).haltingSet))
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hsub (n : ℕ) : ∀ w ∈ (L b n).toFinset, w ∈ P := fun _ hw => by
    obtain ⟨⟨_, y⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact ⟨y, mem_prefixCand_table_produces (List.mem_filter.mp hmem).1,
      of_decide_eq_true (List.mem_filter.mp hmem).2⟩
  refine tendsto_atTop_isLUB (hmono b) ⟨?_, fun M hM => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ((hsum_eq b n).trans
      (Finset.sum_subtype_of_mem
        (fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length) (hsub n)).symm).trans_le
      (hs.sum_le_tsum _ fun _ _ => by positivity)
  · have hex_n (p : P) : ∃ n, p.val ∈ L b n :=
      let ⟨y, hp, hy⟩ := p.property
      let ⟨n, hn⟩ := produces_iff_exists_mem_prefixCand_table.mp hp
      ⟨n, List.mem_map.mpr ⟨(p.val, y), List.mem_filter.mpr ⟨hn, decide_eq_true hy⟩, rfl⟩⟩
    refine hs.tsum_le_of_sum_le fun F => ?_
    let n := F.sup fun p => Nat.find (hex_n p)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (t := (L b n).toFinset.subtype (· ∈ P))
      (fun p hp => Finset.mem_subtype.mpr <|
        hL_mono (Finset.le_sup (f := fun p => Nat.find (hex_n p)) hp)
          (List.mem_toFinset.mpr (Nat.find_spec (hex_n p))))
      fun _ _ _ => by positivity).trans_eq
      (Finset.sum_subtype_of_mem (fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length) (hsub n))).trans
      (hsum_eq b n ▸ hM ⟨n, rfl⟩)

/-- Algorithmic probability `M.universalProb` is lower semicomputable for every prefix-free
description method with a partial recursive evaluator. -/
theorem isLowerSemicomputable_universalProb_of_partrec_eval {α : Type*} [Primcodable α]
    {M : DescriptionMethod α} (hM : M.IsPrefixFree) {eval : List Bool →. α}
    (heval : Partrec eval) (hprod : ∀ p x, M.Produces p x ↔ x ∈ eval p) :
    IsLowerSemicomputable M.universalProb := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp heval
  have hcode_eq (p : List Bool) (y : ℕ) :
      (ofCode c).Produces p y ↔ ∃ x, M.Produces p x ∧ encode x = y := by
    simp only [ofCode_produces_iff, hc, Part.coe_some, Part.bind_some, Part.mem_map_iff, encodek,
      hprod]
  refine (isLowerSemicomputable_code_filtered (flt := fun (x : α) (y : ℕ) => decide (y = encode x))
    (hM.anti fun p ⟨y, hy⟩ =>
      let ⟨x, hx, _⟩ := (hcode_eq p y).mp hy
      ⟨x, hx⟩)
    (Primrec₂.mk (Primrec.eq.comp .snd (Primrec.encode.comp .fst)).decide)).of_eq
    fun ⟨x, a, b, d⟩ => by
      refine (congrArg (fun r => ((a : ℝ) - (b : ℝ)) / ((d + 1 : ℕ) : ℝ) < r) ?_).to_iff
      exact ((Equiv.subtypeEquivRight (p := fun p => M.Produces p x) fun p => by
        simp only [decide_eq_true_eq, hcode_eq, exists_eq_right, encode_injective.eq_iff]).tsum_eq
          fun p => (2 : ℝ)⁻¹ ^ p.val.length).symm

/-- `universalPrefix.universalProb` is lower semicomputable. -/
theorem isLowerSemicomputable_universalProb_universalPrefix :
    IsLowerSemicomputable universalPrefix.universalProb :=
  let ⟨_, heval, hprod⟩ := isPartrec_universalPrefix
  isLowerSemicomputable_universalProb_of_partrec_eval isPrefixFree_universalPrefix heval hprod

/-- `universalPrefixBits.universalProb` is lower semicomputable. -/
theorem isLowerSemicomputable_universalProb_universalPrefixBits :
    IsLowerSemicomputable universalPrefixBits.universalProb := by
  obtain ⟨eval, heval, hprod⟩ := isPartrec_universalPrefix
  refine isLowerSemicomputable_universalProb_of_partrec_eval isPrefixFree_universalPrefixBits
    (heval.map ((Computable.option_getD .decode (.const [])).comp .snd).to₂) fun p x => ?_
  simp only [universalPrefixBits, map_produces_iff, Part.mem_map_iff, hprod]

private noncomputable def marginalSigmaEquiv (x : ℕ) :
    (y : ℕ) × {p : List Bool // universalPrefix.Produces p (Nat.pair x y)} ≃
      {p : List Bool // ∃ z, universalPrefix.Produces p z ∧ z.unpair.1 = x} :=
  Equiv.ofBijective (fun yp => ⟨yp.2.val, Nat.pair x yp.1, yp.2.property, by simp⟩)
    ⟨fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ heq => by
      cases Subtype.mk.inj heq
      cases (Prod.mk.inj (Nat.pairEquiv.injective (h₁.unique h₂))).2
      rfl,
    fun ⟨p, z, hz, hzx⟩ => ⟨⟨z.unpair.2, p, by rwa [← hzx, Nat.pair_unpair]⟩, rfl⟩⟩

/-- Joint summability of `2⁻¹ ^ |p|` over pairs `(y, p)` where `universalPrefix` produces
`Nat.pair x y`. -/
theorem summable_universalPrefix_produces_pair (x : ℕ) :
    Summable (fun ⟨_, p, _⟩ => (2 : ℝ)⁻¹ ^ p.length :
      (y : ℕ) × {p : List Bool // universalPrefix.Produces p (Nat.pair x y)} → ℝ) :=
  (Equiv.summable_iff (marginalSigmaEquiv x)).mpr <|
    isPrefixFree_universalPrefix.summable_two_inv_pow_length.comp_injective
      (i := fun p : {p : List Bool // ∃ z, universalPrefix.Produces p z ∧ z.unpair.1 = x} =>
        (⟨p.val, p.property.choose, p.property.choose_spec.1⟩ : universalPrefix.haltingSet))
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- The marginal semimeasure `x ↦ ∑' y, universalPrefix.universalProb (Nat.pair x y)` is lower
semicomputable. -/
theorem isLowerSemicomputable_universalProb_marginal :
    IsLowerSemicomputable fun x : ℕ =>
      ∑' y : ℕ, universalPrefix.universalProb (Nat.pair x y) := by
  obtain ⟨c, hc⟩ := isPartrec_universalPrefix.exists_produces_iff
  refine (isLowerSemicomputable_code_filtered (flt := fun (x z : ℕ) => decide (z.unpair.1 = x))
    (isPrefixFree_universalPrefix.anti fun p ⟨y, hy⟩ => ⟨y, (hc p y).mpr hy⟩)
    (Primrec₂.mk (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)) .fst).decide)).of_eq
    fun ⟨x, a, b, d⟩ => by
      refine (congrArg (fun r => ((a : ℝ) - (b : ℝ)) / ((d + 1 : ℕ) : ℝ) < r) ?_).to_iff
      exact (((summable_universalPrefix_produces_pair x).tsum_sigma'
        fun _ => isPrefixFree_universalPrefix.summable_universalProb_program _).symm.trans <|
        ((marginalSigmaEquiv x).trans (Equiv.subtypeEquivRight fun p => by
          simp only [decide_eq_true_eq, hc])).tsum_eq fun p => (2 : ℝ)⁻¹ ^ p.val.length).symm

/-! ### Levin's coding theorem -/

private theorem two_inv_pow_rePred {α : Type*} [Primcodable α] {μ : α → ℝ}
    (hμ : IsLowerSemicomputable μ) : REPred fun p : α × ℕ => (2 : ℝ)⁻¹ ^ (p.2 + 1) < μ p.1 :=
  (hμ.comp (.pair .fst (.pair (.const 1) (.pair (.const 0)
    ((Primrec.pred.comp (primrec_two_pow.comp .succ)).to_comp.comp .snd))))).of_eq fun ⟨_, k⟩ => by
    simp [Nat.sub_add_cancel (Nat.one_le_two_pow (n := k + 1)), one_div, inv_pow]

/-- Core **Levin coding lemma**: any lower-semicomputable discrete semimeasure `μ` on `α` gives
`K_U(x) ≤ k + c` whenever `2⁻¹ ^ (k + 1) < μ x`. -/
theorem exists_le_complexity_of_isLowerSemicomputable {α : Type*} [Primcodable α]
    {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) {U : DescriptionMethod α}
    (hU : U.MinorizesPrefixPartrec) :
    ∃ c : ℕ, ∀ x : α, ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < μ x → U.ecomplexity x ≤ k + c := by
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp (two_inv_pow_rePred hμ)
  let acc (z t : ℕ) : Bool := (Code.evaln t e z).isSome
  let firstAccept (s : ℕ) : Bool := acc s.unpair.1 (s.unpair.2 + 1) && !acc s.unpair.1 s.unpair.2
  let req (s : ℕ) : Option (ℕ × α) :=
    if firstAccept s then (decode₂ (α × ℕ) s.unpair.1).map fun xk => (xk.2 + 2, xk.1) else none
  have hacc : Primrec₂ acc := Primrec₂.mk <| Primrec.option_isSome.comp <|
    Code.primrec_evaln.comp ((Primrec.snd.pair (.const e)).pair .fst)
  have hfirst : Primrec firstAccept :=
    Primrec.and.comp
      (hacc.comp (Primrec.fst.comp .unpair) (Primrec.succ.comp (Primrec.snd.comp .unpair)))
      (Primrec.not.comp (hacc.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)))
  have hreq_comp : Computable req := (Primrec.ite (Primrec.eq.comp hfirst (.const true))
    ((Primrec.option_map₁ (Primrec.pair (Primrec.nat_add.comp .snd (.const 2)) .fst)).comp
      (Primrec.decode₂.comp (Primrec.fst.comp .unpair)))
    (.const none)).to_comp
  have hreq_eq {s ℓ : ℕ} {x : α} : req s = some (ℓ, x) ↔
      ∃ k, ℓ = k + 2 ∧ firstAccept s = true ∧ s.unpair.1 = encode (x, k) := by
    dsimp only [req]
    split_ifs with hfa
    · simp only [Option.map_eq_some_iff, decode₂_eq_some, Prod.exists, Prod.mk.injEq, hfa, true_and]
      grind
    · simp [hfa]
  have hreq_inj {s₁ s₂ : ℕ} {p : ℕ × α}
      (h₁ : req s₁ = some p) (h₂ : req s₂ = some p) : s₁ = s₂ := by
    obtain ⟨k₁, hk₁, ha₁, hz₁⟩ := hreq_eq.mp h₁
    obtain ⟨k₂, hk₂, ha₂, hz₂⟩ := hreq_eq.mp h₂
    have hz : s₁.unpair.1 = s₂.unpair.1 := by grind
    have hlt {a b : ℕ} (hab : a.unpair.2 < b.unpair.2) (heq : a.unpair.1 = b.unpair.1)
        (ha : firstAccept a = true) (hb : firstAccept b = true) : False := by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp ha).1
      have hm := Code.evaln_mono (show a.unpair.2 + 1 ≤ b.unpair.2 by omega) (heq ▸ hy)
      simp [firstAccept, acc, Option.mem_def.mp hm] at hb
    exact Nat.pairEquiv.symm.injective (Prod.ext hz (le_antisymm
      (le_of_not_gt fun h => hlt h hz.symm ha₂ ha₁) (le_of_not_gt fun h => hlt h hz ha₁ ha₂)))
  have hbound (n : ℕ) : ∑ i ∈ Finset.range n,
      (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1 := by
    classical
    let S : Finset (ℕ × α) := (Finset.range n).biUnion fun i => (req i).toFinset
    have hS : ∑ i ∈ Finset.range n,
        (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) =
        ∑ p ∈ S, (2 : ℝ)⁻¹ ^ p.1 := by
      rw [Finset.sum_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr fun p hi hj =>
        hij (hreq_inj (Option.mem_toFinset.mp hi) (Option.mem_toFinset.mp hj))]
      exact Finset.sum_congr rfl fun i _ => by cases req i <;> simp
    rw [hS, ← Finset.sum_fiberwise_of_maps_to (t := S.image Prod.snd)
      (fun _ => Finset.mem_image_of_mem Prod.snd) fun p => (2 : ℝ)⁻¹ ^ p.1]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      ((hsummable.sum_le_tsum _ fun _ _ => hnonneg _).trans hle)
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hx
    set F := S.filter fun p => p.2 = p₀.2
    obtain ⟨pmin, hpmin, hmin⟩ := Finset.exists_min_image F Prod.fst
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hpmin).1
    obtain ⟨k, hk, hfa, hz⟩ := hreq_eq.mp (Option.mem_toFinset.mp hi)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp hfa).1
    have hlt : (2 : ℝ)⁻¹ ^ (k + 1) < μ pmin.2 :=
      (he (pmin.2, k)).mpr (Part.dom_iff_mem.mpr ⟨y, Code.evaln_complete.mpr ⟨_, hz ▸ hy⟩⟩)
    calc ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1
        = (2 : ℝ)⁻¹ ^ pmin.1 * ∑ m ∈ F.image (fun p => p.1 - pmin.1), (2 : ℝ)⁻¹ ^ m := by
          rw [Finset.mul_sum, Finset.sum_image fun a ha b hb h => Prod.ext
            (Nat.sub_add_cancel (hmin a ha) ▸ Nat.sub_add_cancel (hmin b hb) ▸
              congrArg (· + pmin.1) h)
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)]
          exact Finset.sum_congr rfl fun p hp => by rw [← pow_add, Nat.add_sub_of_le (hmin p hp)]
      _ ≤ (2 : ℝ)⁻¹ ^ pmin.1 * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m :=
          mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              fun _ _ => by positivity) (by positivity)
      _ ≤ μ p₀.2 := by
          rw [hk, pow_succ, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          linarith [(Finset.mem_filter.mp hpmin).2 ▸ hlt]
  obtain ⟨c, hc⟩ := hU.kraftChaitin_of_sum_le_one hreq_comp hbound
  refine ⟨c + 2, fun x k hk => ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((he (x, k)).mp hk)
  obtain ⟨t₁, ht₁⟩ := Code.evaln_complete.mp hy
  classical
  have hex_t : ∃ m, acc (encode (x, k)) m = true := ⟨t₁, Option.isSome_iff_exists.mpr ⟨y, ht₁⟩⟩
  cases ht : Nat.find hex_t with
  | zero => exact absurd (ht ▸ Nat.find_spec hex_t) (by simp [acc, Code.evaln])
  | succ t₀ =>
    have hsp : acc (encode (x, k)) (t₀ + 1) = true := ht ▸ Nat.find_spec hex_t
    have hfa : firstAccept (Nat.pair (encode (x, k)) t₀) = true := by
      dsimp only [firstAccept]
      rw [Nat.unpair_pair, hsp,
        Bool.eq_false_iff.mpr (Nat.find_min hex_t (by omega : t₀ < _))]
      rfl
    exact (hc _ (k + 2) x (hreq_eq.mpr ⟨k, rfl, hfa, by simp⟩)).trans_eq
      (by rw [← Nat.cast_add, ← Nat.cast_add, add_assoc, add_comm 2 c])

namespace DescriptionMethod

/-- General coding bound for any prefix-free minorizing description method `U`: `μ x ≤ 2 ^ c *
2⁻¹ ^ K_U(x)` whenever `0 < μ x`. -/
theorem MinorizesPrefixPartrec.exists_le_two_pow_mul_complexity_of_isLowerSemicomputable
    {α : Type*} [Primcodable α] {U : DescriptionMethod α} (hU : U.MinorizesPrefixPartrec)
    {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : α, 0 < μ x →
      U.ecomplexity x ≠ ⊤ ∧ μ x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ U.complexity x := by
  obtain ⟨c, hc⟩ := exists_le_complexity_of_isLowerSemicomputable hnonneg hsummable hle hμ hU
  refine ⟨c, fun x hx => ?_⟩
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < μ x :=
    let ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (2 : ℝ)⁻¹ < 1)
    ⟨k, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)).trans_lt hk⟩
  classical
  have h1 := hc x (Nat.find hex) (Nat.find_spec hex)
  refine ⟨ne_top_of_le_ne_top (by simp) h1, ?_⟩
  have hμ_le : μ x ≤ (2 : ℝ)⁻¹ ^ Nat.find hex := by
    cases hk₀ : Nat.find hex with
    | zero => exact (hsummable.le_tsum x fun _ _ => hnonneg _).trans hle
    | succ m => exact le_of_not_gt (Nat.find_min hex (by omega : m < _))
  refine hμ_le.trans <|
    (show (2 : ℝ)⁻¹ ^ Nat.find hex = (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (Nat.find hex + c)
    by rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]) ▸
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (complexity_le_of_ecomplexity_le (mod_cast h1))) (by positivity)

end DescriptionMethod

private theorem le_two_pow_mul_of_minorizes {α : Type*} [Primcodable α]
    {U : DescriptionMethod α} (hU : U.MinorizesPrefixPartrec)
    {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : α, μ x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ U.complexity x :=
  let ⟨c, hc⟩ :=
    hU.exists_le_two_pow_mul_complexity_of_isLowerSemicomputable hnonneg hsummable hle hμ
  ⟨c, fun x => (lt_or_eq_of_le (hnonneg x)).elim (fun hx => (hc x hx).2) fun h0 =>
    h0 ▸ by positivity⟩

private theorem logb_two_pow_mul_two_inv_pow (c k : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ k) = (c : ℝ) - (k : ℝ) := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]
  ring

private theorem complexity_le_neg_logb_of_minorizes {α : Type*} [Primcodable α]
    {U : DescriptionMethod α} (hU : U.MinorizesPrefixPartrec)
    {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : α, 0 < μ x → (U.complexity x : ℝ) ≤ -Real.logb 2 (μ x) + c := by
  obtain ⟨c, hc⟩ :=
    hU.exists_le_two_pow_mul_complexity_of_isLowerSemicomputable hnonneg hsummable hle hμ
  refine ⟨c, fun x hx => ?_⟩
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hx (hc x hx).2
  rw [logb_two_pow_mul_two_inv_pow] at hlog
  linarith

private theorem levin_coding_of_minorizes {α : Type*} [Primcodable α]
    {U : DescriptionMethod α} (hpf : U.IsPrefixFree) (hU : U.MinorizesPrefixPartrec)
    (hfin : ∀ x, U.ecomplexity x ≠ ⊤) (hsem : IsLowerSemicomputable U.universalProb) :
    ∃ c : ℕ, ∀ x : α,
      (2 : ℝ)⁻¹ ^ U.complexity x ≤ U.universalProb x ∧
      U.universalProb x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ U.complexity x :=
  let ⟨c, hc⟩ := le_two_pow_mul_of_minorizes hU (universalProb_nonneg _)
    hpf.summable_universalProb
    (hpf.tsum_universalProb_eq_chaitinOmega.symm ▸ hpf.chaitinOmega_le_one) hsem
  ⟨c, fun x => ⟨two_inv_pow_complexity_le_universalProb hpf (hfin x), hc x⟩⟩

private theorem abs_complexity_add_logb_of_bounds {α : Type*} {U : DescriptionMethod α}
    {c : ℕ} (hc : ∀ x : α,
      (2 : ℝ)⁻¹ ^ U.complexity x ≤ U.universalProb x ∧
      U.universalProb x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ U.complexity x) (x : α) :
    |(U.complexity x : ℝ) + Real.logb 2 (U.universalProb x)| ≤ c := by
  obtain ⟨hlo, hhi⟩ := hc x
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (lt_of_lt_of_le (by positivity) hlo) hhi
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at h1
  rw [logb_two_pow_mul_two_inv_pow] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For every lower-semicomputable discrete semimeasure `μ : ℕ → ℝ`, `μ x ≤ 2 ^ c * 2⁻¹ ^ K(x)`.
-/
theorem exists_le_two_pow_mul_universalPrefix_of_isLowerSemicomputable {μ : ℕ → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : ℕ, μ x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ universalPrefix.complexity x :=
  le_two_pow_mul_of_minorizes minorizesPrefixPartrec_universalPrefix hnonneg hsummable hle hμ

/-- For every lower-semicomputable discrete semimeasure `μ : List Bool → ℝ`,
`μ x ≤ 2 ^ c * 2⁻¹ ^ K(x)`. -/
theorem exists_le_two_pow_mul_universalPrefixBits_of_isLowerSemicomputable {μ : List Bool → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : List Bool,
      μ x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ universalPrefixBits.complexity x :=
  le_two_pow_mul_of_minorizes minorizesPrefixPartrec_universalPrefixBits hnonneg hsummable hle hμ

/-- Logarithmic coding bound: `K(x) ≤ -log₂ μ(x) + c` whenever `0 < μ x`. -/
theorem exists_complexity_universalPrefix_le_neg_logb_of_isLowerSemicomputable {μ : ℕ → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : ℕ, 0 < μ x →
      (universalPrefix.complexity x : ℝ) ≤ -Real.logb 2 (μ x) + c :=
  complexity_le_neg_logb_of_minorizes minorizesPrefixPartrec_universalPrefix
    hnonneg hsummable hle hμ

/-- Binary-string logarithmic coding bound: `K(x) ≤ -log₂ μ(x) + c` whenever `0 < μ x`. -/
theorem exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    {μ : List Bool → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ)
    (hle : ∑' x, μ x ≤ 1) (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : List Bool, 0 < μ x →
      (universalPrefixBits.complexity x : ℝ) ≤ -Real.logb 2 (μ x) + c :=
  complexity_le_neg_logb_of_minorizes minorizesPrefixPartrec_universalPrefixBits
    hnonneg hsummable hle hμ

/-- **Levin's coding theorem** for `universalPrefix` [LiVitanyi2019, ShenUspenskyVereshchagin2017]:
algorithmic probability `m(x)` equals `2⁻¹ ^ K(x)` up to a multiplicative constant. -/
theorem levin_coding_universalPrefix :
    ∃ c : ℕ, ∀ x : ℕ,
      (2 : ℝ)⁻¹ ^ universalPrefix.complexity x ≤ universalPrefix.universalProb x ∧
      universalPrefix.universalProb x ≤
        (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ universalPrefix.complexity x :=
  levin_coding_of_minorizes isPrefixFree_universalPrefix minorizesPrefixPartrec_universalPrefix
    ecomplexity_universalPrefix_ne_top isLowerSemicomputable_universalProb_universalPrefix

/-- **Levin's coding theorem** for binary strings (`universalPrefixBits`). -/
theorem levin_coding_universalPrefixBits :
    ∃ c : ℕ, ∀ x : List Bool,
      (2 : ℝ)⁻¹ ^ universalPrefixBits.complexity x ≤ universalPrefixBits.universalProb x ∧
      universalPrefixBits.universalProb x ≤
        (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ universalPrefixBits.complexity x :=
  levin_coding_of_minorizes isPrefixFree_universalPrefixBits
    minorizesPrefixPartrec_universalPrefixBits ecomplexity_universalPrefixBits_ne_top
    isLowerSemicomputable_universalProb_universalPrefixBits

/-- **Levin's coding theorem** (logarithmic form): `|K(x) + log₂ m(x)| ≤ c`. -/
theorem exists_abs_complexity_add_logb_universalProb_universalPrefix_le :
    ∃ c : ℕ, ∀ x : ℕ,
      |(universalPrefix.complexity x : ℝ) + Real.logb 2 (universalPrefix.universalProb x)| ≤ c :=
  let ⟨c, hc⟩ := levin_coding_universalPrefix
  ⟨c, fun x => abs_complexity_add_logb_of_bounds hc x⟩

/-- **Levin's coding theorem** for binary strings (logarithmic form): `|K(x) + log₂ m(x)| ≤ c`. -/
theorem exists_abs_complexity_add_logb_universalProb_universalPrefixBits_le :
    ∃ c : ℕ, ∀ x : List Bool,
      |(universalPrefixBits.complexity x : ℝ) +
        Real.logb 2 (universalPrefixBits.universalProb x)| ≤ c :=
  let ⟨c, hc⟩ := levin_coding_universalPrefixBits
  ⟨c, fun x => abs_complexity_add_logb_of_bounds hc x⟩

/-- **Universality of the Solomonoff–Levin prior** on `ℕ`: `universalPrefix.universalProb`
multiplicatively dominates every lower-semicomputable discrete semimeasure. -/
theorem exists_mul_universalProb_universalPrefix_ge {μ : ℕ → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : ℕ, μ x ≤ (2 : ℝ) ^ c * universalPrefix.universalProb x :=
  let ⟨c, hc⟩ := exists_le_two_pow_mul_universalPrefix_of_isLowerSemicomputable
    hnonneg hsummable hle hμ
  ⟨c, fun x => (hc x).trans
    (mul_le_mul_of_nonneg_left (two_inv_pow_complexity_universalPrefix_le x) (by positivity))⟩

/-- **Universality of the Solomonoff–Levin prior** on binary strings `List Bool`. -/
theorem exists_mul_universalProb_universalPrefixBits_ge {μ : List Bool → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsummable : Summable μ) (hle : ∑' x, μ x ≤ 1)
    (hμ : IsLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ x : List Bool, μ x ≤ (2 : ℝ) ^ c * universalPrefixBits.universalProb x :=
  let ⟨c, hc⟩ := exists_le_two_pow_mul_universalPrefixBits_of_isLowerSemicomputable
    hnonneg hsummable hle hμ
  ⟨c, fun x => (hc x).trans
    (mul_le_mul_of_nonneg_left (two_inv_pow_complexity_universalPrefixBits_le x) (by positivity))⟩

end Cslib.Kolmogorov
