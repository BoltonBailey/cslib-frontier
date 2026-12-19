/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.KraftChaitin
public import CslibFrontier.Foundations.Computability.DistinctValues
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.NumberTheory.Real.Irrational
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Computability.Halting

/-!
# Chaitin's halting probability `Ω`: approximation, uncomputability, and incompressibility

For any prefix-free description method `M : DescriptionMethod α`, **Chaitin's halting
probability** is `chaitinOmega M = ∑' p : M.haltingSet, (2 : ℝ)⁻¹ ^ p.length` (`chaitinOmega`).
By Kraft's inequality it lies in `[0, 1]` (`IsPrefixFree.chaitinOmega_le_one`), and for
`universalPrefix` it lies strictly in `(0, 1)`.

Formalizing the computable monotone enumeration `universalPrefixTable` of accepted pairs of
`universalPrefix` yields:

* **Binary expansion**: `realBit` and `realPrefix`, with dyadic interval bounds
  (`binaryValue_realPrefix_eq_floor`, `realPrefix_bounds`).
* **Left-c.e. approximation**: `universalPrefixApprox : ℕ → ℚ` is monotone, bounded above by `Ω`,
  and converges to `Ω` (`tendsto_universalPrefixApprox`).
* **Undecidability, irrationality, and uncomputability**: deciding `universalPrefix.haltingSet`
  solves the halting problem (`not_computablePred_haltingSet_universalPrefix`), so no computable
  rational sequence approximates `Ω` at rate `2⁻¹ ^ m`
  (`not_exists_computable_approx_chaitinOmega`), `Ω` is irrational
  (`irrational_chaitinOmega_universalPrefix`), and `realBit Ω` is uncomputable
  (`not_computable_realBit_chaitinOmega_universalPrefix`).
* **Halting connection and incompressibility**: overtaking `0.(Ω ↾ n)` captures all halting
  programs of length at most `n` (`universalPrefixTable_captures_length_le`), giving Chaitin's
  incompressibility theorem `n ≤ K(Ω ↾ n) + O(1)`
  (`exists_le_complexity_realPrefix_chaitinOmega`).

## Main definitions

* `Cslib.Kolmogorov.realBit`, `Cslib.Kolmogorov.realPrefix`: binary expansion of a real number.
* `Cslib.Kolmogorov.DescriptionMethod.chaitinOmega`: halting probability of a description method.
* `Cslib.Kolmogorov.DescriptionMethod.universalPrefixCand`,
  `Cslib.Kolmogorov.DescriptionMethod.universalPrefixTable`,
  `Cslib.Kolmogorov.DescriptionMethod.universalPrefixApprox`: left-c.e. enumeration and dyadic
  rational approximation to `chaitinOmega universalPrefix`.

## Main results

* `Cslib.Kolmogorov.realPrefix_bounds`: dyadic interval containment for `realPrefix`.
* `Cslib.Kolmogorov.DescriptionMethod.tendsto_universalPrefixApprox`: left-c.e. convergence to `Ω`.
* `Cslib.Kolmogorov.DescriptionMethod.not_computablePred_haltingSet_universalPrefix`,
  `Cslib.Kolmogorov.DescriptionMethod.not_exists_computable_approx_chaitinOmega`,
  `Cslib.Kolmogorov.DescriptionMethod.irrational_chaitinOmega_universalPrefix`,
  `Cslib.Kolmogorov.DescriptionMethod.not_computable_realBit_chaitinOmega_universalPrefix`:
  undecidability, irrationality, and uncomputability of `Ω`.
* `Cslib.Kolmogorov.DescriptionMethod.universalPrefixTable_captures_length_le`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_le_complexity_realPrefix_chaitinOmega`: halting
  connection and prefix-free incompressibility of initial segments of `Ω`.

## References

* [G. J. Chaitin, *Information-Theoretic Limitations of Formal Systems*][Chaitin1974]
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators Filter Topology

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec Filter

private theorem primrec_binaryValue : Primrec Cslib.BitString.binaryValue := by
  have hbool : Primrec fun b : Bool => b.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by
      cases b <;> rfl
  have hh : Primrec₂ fun (_ : List Bool) (accb : ℕ × Bool) => 2 * accb.1 + accb.2.toNat :=
    Primrec₂.mk <| Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
      (hbool.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl Primrec.id (Primrec.const 0) hh).of_eq fun _ => rfl

/-! ### Binary expansion of real numbers in `[0, 1)` -/

/-- The `i`-th binary digit of a real number `x`, indexed from `0` after the binary point. -/
noncomputable def realBit (x : ℝ) (i : ℕ) : Bool :=
  decide (⌊x * (2 : ℝ) ^ (i + 1)⌋ % 2 = 1)

/-- The `n`-bit binary prefix of `x` after the binary point. -/
noncomputable def realPrefix (x : ℝ) (n : ℕ) : List Bool :=
  (List.range n).map (realBit x)

@[simp]
theorem length_realPrefix (x : ℝ) (n : ℕ) : (realPrefix x n).length = n := by
  simp [realPrefix]

theorem realPrefix_succ (x : ℝ) (n : ℕ) :
    realPrefix x (n + 1) = realPrefix x n ++ [realBit x n] := by
  simp [realPrefix, List.range_succ]

theorem getElem_realPrefix {x : ℝ} {n i : ℕ} (hi : i < (realPrefix x n).length) :
    (realPrefix x n)[i] = realBit x i := by
  simp [realPrefix]

private theorem floor_two_mul_eq (r : ℝ) :
    ⌊2 * r⌋ = 2 * ⌊r⌋ + (if ⌊2 * r⌋ % 2 = 1 then 1 else 0) := by
  have h1 : 2 * ⌊r⌋ ≤ ⌊2 * r⌋ := Int.le_floor.mpr (by cast_linarith [Int.floor_le r])
  have h2 : ⌊2 * r⌋ < 2 * ⌊r⌋ + 2 := Int.floor_lt.mpr (by cast_linarith [Int.lt_floor_add_one r])
  omega

theorem binaryValue_realPrefix_eq_floor {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (Cslib.BitString.binaryValue (realPrefix x n) : ℤ) = ⌊x * (2 : ℝ) ^ n⌋ := by
  induction n with
  | zero =>
    simp only [realPrefix, List.range_zero, List.map_nil, Cslib.BitString.binaryValue,
      List.foldl_nil, Nat.cast_zero, pow_zero, mul_one]
    exact (Int.floor_eq_zero_iff.mpr ⟨hx0, hx1⟩).symm
  | succ n ih =>
    rw [realPrefix_succ, Cslib.BitString.binaryValue_snoc]
    have hrw : x * (2 : ℝ) ^ (n + 1) = 2 * (x * (2 : ℝ) ^ n) := by ring
    have hm := floor_two_mul_eq (x * (2 : ℝ) ^ n)
    rw [← hrw] at hm
    push_cast
    rw [ih, realBit]
    by_cases hmod : ⌊x * (2 : ℝ) ^ (n + 1)⌋ % 2 = 1 <;> simp [hmod] at hm ⊢ <;> omega

/-- For `x ∈ [0, 1)`, the dyadic interval of `realPrefix x n` contains `x`. -/
theorem realPrefix_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (Cslib.BitString.binaryValue (realPrefix x n) : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ x ∧
      x < ((Cslib.BitString.binaryValue (realPrefix x n) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by
  have hfloor : (Cslib.BitString.binaryValue (realPrefix x n) : ℝ) =
      ((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) := by
    exact_mod_cast binaryValue_realPrefix_eq_floor hx0 hx1 n
  rw [hfloor, inv_pow, mul_inv_le_iff₀ (by positivity), lt_mul_inv_iff₀ (by positivity)]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

namespace DescriptionMethod

/-! ### Chaitin's halting probability `Ω` -/

/-- **Chaitin's halting probability `Ω`** of a description method `M`: the dyadic measure
`∑' p ∈ M.haltingSet, 2⁻¹ ^ |p|`. -/
@[expose] noncomputable def chaitinOmega {α : Type*} (M : DescriptionMethod α) : ℝ :=
  ∑' p : M.haltingSet, (2 : ℝ)⁻¹ ^ (p : List Bool).length

theorem chaitinOmega_nonneg {α : Type*} (M : DescriptionMethod α) : 0 ≤ chaitinOmega M :=
  tsum_nonneg fun _ => by positivity

/-- For every prefix-free description method, `chaitinOmega M ≤ 1` by Kraft's inequality. -/
theorem IsPrefixFree.chaitinOmega_le_one {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) : chaitinOmega M ≤ 1 :=
  hM.tsum_two_inv_pow_length_le_one

@[simp]
theorem chaitinOmega_universalPrefixBits :
    chaitinOmega universalPrefixBits = chaitinOmega universalPrefix := by
  rw [chaitinOmega, chaitinOmega, haltingSet_universalPrefixBits]

theorem chaitinOmega_universalPrefix_pos : 0 < chaitinOmega universalPrefix := by
  obtain ⟨p, hp⟩ := ecomplexity_ne_top_iff.mp (ecomplexity_universalPrefix_ne_top 0)
  have hle : (2 : ℝ)⁻¹ ^ p.length ≤ chaitinOmega universalPrefix := by
    simpa [chaitinOmega] using
      isPrefixFree_universalPrefix.summable_two_inv_pow_length.le_tsum ⟨p, 0, hp⟩
        fun _ _ => by positivity
  exact lt_of_lt_of_le (by positivity) hle

theorem chaitinOmega_universalPrefix_lt_one : chaitinOmega universalPrefix < 1 := by
  obtain ⟨q, hq⟩ := universalPrefix_exists_incomparable_prefix
  have hle := tsum_two_inv_pow_length_add_le_one_of_incomparable isPrefixFree_universalPrefix hq
  have hq_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ q.length := by positivity
  change chaitinOmega universalPrefix + (2 : ℝ)⁻¹ ^ q.length ≤ 1 at hle
  linarith

/-! ### Left-c.e. dyadic approximation to `Ω` -/

/-- Candidate `(program, output)` pair enumerated at dovetailing index `k` for `universalPrefix`. -/
@[expose] def universalPrefixCand (k : ℕ) : Option (List Bool × ℕ) :=
  (decode (α := List Bool × ℕ) k).bind fun qt =>
    ((parseCodeHeader qt.1).bind fun cp =>
      (prefixAccepted cp.1 qt.2).lookup cp.2).map fun x => (qt.1, x)

theorem primrec_universalPrefixCand : Primrec universalPrefixCand := by
  have hinner : Primrec₂ fun (qt : List Bool × ℕ) (x : ℕ) => (qt.1, x) :=
    Primrec₂.mk <| Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hlook : Primrec fun qt : List Bool × ℕ =>
      (parseCodeHeader qt.1).bind fun cp => (prefixAccepted cp.1 qt.2).lookup cp.2 :=
    Primrec.option_bind (primrec_parseCodeHeader.comp Primrec.fst)
      (primrec₂_prefixAccepted_lookup.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact (Primrec.option_bind Primrec.decode
    ((Primrec.option_map hlook hinner).comp Primrec.snd).to₂).of_eq fun _ => rfl

/-- Stage-`n` prefix-free table of distinct `(program, output)` pairs accepted by
`universalPrefix`. -/
@[expose] def universalPrefixTable (n : ℕ) : List (List Bool × ℕ) :=
  Nat.distinctValues universalPrefixCand n

theorem primrec_universalPrefixTable : Primrec universalPrefixTable := by
  have h : Primrec₂ fun (_ : Unit) (k : ℕ) => universalPrefixCand k :=
    Primrec₂.mk <| primrec_universalPrefixCand.comp Primrec.snd
  exact ((Primrec.distinctValues h).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

theorem mem_universalPrefixTable_produces {n : ℕ} {q : List Bool} {x : ℕ}
    (h : (q, x) ∈ universalPrefixTable n) : universalPrefix.Produces q x := by
  obtain ⟨k, -, hk⟩ := Nat.mem_distinctValues.mp h
  simp only [universalPrefixCand, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨q', t⟩, _, x', ⟨⟨c, p⟩, hcp, hlook⟩, hpair⟩ := hk
  cases hpair
  exact universalPrefix_produces_iff.mpr
    ⟨c, p, hcp, ofPrefixCode_produces_iff.mpr ⟨t, mem_prefixAccepted_iff_lookup.mpr hlook⟩⟩

theorem produces_iff_exists_mem_universalPrefixTable {q : List Bool} {x : ℕ} :
    universalPrefix.Produces q x ↔ ∃ n, (q, x) ∈ universalPrefixTable n := by
  refine ⟨fun hprod => ?_, fun ⟨_, hn⟩ => mem_universalPrefixTable_produces hn⟩
  obtain ⟨c, p, hcp, hp⟩ := universalPrefix_produces_iff.mp hprod
  obtain ⟨t, ht⟩ := ofPrefixCode_produces_iff.mp hp
  refine ⟨encode (q, t) + 1, Nat.mem_distinctValues.mpr ⟨encode (q, t), Nat.lt_succ_self _, ?_⟩⟩
  simp [universalPrefixCand, hcp, Option.mem_def.mp (mem_prefixAccepted_iff_lookup.mp ht)]

theorem haltingSet_iff_exists_mem_universalPrefixTable {q : List Bool} :
    q ∈ universalPrefix.haltingSet ↔ ∃ n, q ∈ (universalPrefixTable n).map Prod.fst := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := produces_iff_exists_mem_universalPrefixTable.mp hx
    exact ⟨n, List.mem_map.mpr ⟨(q, x), hn, rfl⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨⟨_, x⟩, hmem, rfl⟩ := List.mem_map.mp hn
    exact ⟨x, mem_universalPrefixTable_produces hmem⟩

theorem nodup_map_fst_universalPrefixTable (n : ℕ) :
    ((universalPrefixTable n).map Prod.fst).Nodup := by
  refine (Nat.nodup_distinctValues universalPrefixCand n).map_on fun a ha b hb heq => ?_
  have ha' := mem_universalPrefixTable_produces ha
  have hb' := mem_universalPrefixTable_produces hb
  rw [heq] at ha'
  have hdet := Part.mem_unique
    ((isPartrec_universalPrefix.choose_spec.2 _ _).mp ha')
    ((isPartrec_universalPrefix.choose_spec.2 _ _).mp hb')
  exact Prod.ext heq hdet

theorem universalPrefixTable_prefix {m n : ℕ} (hmn : m ≤ n) :
    universalPrefixTable m <+: universalPrefixTable n :=
  Nat.distinctValues_prefix universalPrefixCand hmn

theorem mem_map_fst_universalPrefixTable_mono {m n : ℕ} (hmn : m ≤ n) {q : List Bool}
    (hq : q ∈ (universalPrefixTable m).map Prod.fst) :
    q ∈ (universalPrefixTable n).map Prod.fst :=
  ((universalPrefixTable_prefix hmn).map Prod.fst).subset hq

/-- Monotone dyadic rational approximation `Ω_n` to `chaitinOmega universalPrefix` at stage `n`. -/
@[expose] def universalPrefixApprox (n : ℕ) : ℚ :=
  listWeight ((universalPrefixTable n).map Prod.fst)

theorem monotone_universalPrefixApprox : Monotone universalPrefixApprox := by
  intro m n hmn
  obtain ⟨t, ht⟩ := universalPrefixTable_prefix hmn
  rw [universalPrefixApprox, universalPrefixApprox, ← ht, List.map_append, listWeight_append]
  have hnonneg : 0 ≤ listWeight (t.map Prod.fst) := List.sum_nonneg fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    simp only [wordWeight]
    positivity
  linarith

private theorem universalPrefixApprox_eq_finsetSum (n : ℕ) :
    (universalPrefixApprox n : ℝ) =
      ∑ w ∈ ((universalPrefixTable n).map Prod.fst).toFinset, (2 : ℝ)⁻¹ ^ w.length := by
  rw [List.sum_toFinset (fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length)
    (nodup_map_fst_universalPrefixTable n)]
  simp [universalPrefixApprox, listWeight, wordWeight, Function.comp_def]

private theorem universalPrefixTable_toFinset_subset (t : ℕ) :
    (((universalPrefixTable t).map Prod.fst).toFinset : Set (List Bool)) ⊆
      universalPrefix.haltingSet := fun _ hw =>
  haltingSet_iff_exists_mem_universalPrefixTable.mpr ⟨t, List.mem_toFinset.mp hw⟩

theorem universalPrefixApprox_le_chaitinOmega (n : ℕ) :
    (universalPrefixApprox n : ℝ) ≤ chaitinOmega universalPrefix := by
  classical
  rw [universalPrefixApprox_eq_finsetSum]
  let T := ((universalPrefixTable n).map Prod.fst).toFinset
  let fEmbed : {w : List Bool // w ∈ T} ↪ universalPrefix.haltingSet :=
    ⟨fun x => ⟨x.val, universalPrefixTable_toFinset_subset n x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : universalPrefix.haltingSet => z.val) h)⟩
  have hF : ∑ w ∈ T.attach.map fEmbed, (2 : ℝ)⁻¹ ^ (w : List Bool).length =
      ∑ w ∈ T, (2 : ℝ)⁻¹ ^ w.length := by
    rw [Finset.sum_map]
    exact Finset.sum_attach T fun w => (2 : ℝ)⁻¹ ^ w.length
  rw [← hF]
  exact isPrefixFree_universalPrefix.summable_two_inv_pow_length.sum_le_tsum _
    fun _ _ => by positivity

private theorem universalPrefixApprox_add_le_chaitinOmega {t : ℕ} {q : List Bool}
    (hq : q ∈ universalPrefix.haltingSet)
    (hnot : q ∉ (universalPrefixTable t).map Prod.fst) :
    (universalPrefixApprox t : ℝ) + (2 : ℝ)⁻¹ ^ q.length ≤ chaitinOmega universalPrefix := by
  have hnotin : q ∉ ((universalPrefixTable t).map Prod.fst).toFinset := by simpa using hnot
  have htail := finsetSum_add_two_inv_pow_le_tsum_of_notMem isPrefixFree_universalPrefix
    (universalPrefixTable_toFinset_subset t) hq hnotin
  rwa [← universalPrefixApprox_eq_finsetSum] at htail

/-- `universalPrefixApprox` converges from below to `chaitinOmega universalPrefix`. -/
theorem tendsto_universalPrefixApprox :
    Tendsto (fun n => (universalPrefixApprox n : ℝ)) atTop (𝓝 (chaitinOmega universalPrefix)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs := isPrefixFree_universalPrefix.summable_two_inv_pow_length
  have htend : ∃ F₀ : Finset universalPrefix.haltingSet,
      chaitinOmega universalPrefix - ε < ∑ w ∈ F₀, (2 : ℝ)⁻¹ ^ (w : List Bool).length := by
    by_contra! hall
    have hle : chaitinOmega universalPrefix ≤ chaitinOmega universalPrefix - ε :=
      hs.tsum_le_of_sum_le hall
    linarith
  obtain ⟨F₀, hF₀⟩ := htend
  have hex_n : ∀ q : universalPrefix.haltingSet,
      ∃ n, q.val ∈ (universalPrefixTable n).map Prod.fst := fun q =>
    haltingSet_iff_exists_mem_universalPrefixTable.mp q.property
  refine ⟨F₀.sup fun q => Nat.find (hex_n q), fun n hn => ?_⟩
  have hsub : F₀.image Subtype.val ⊆ ((universalPrefixTable n).map Prod.fst).toFinset := by
    intro w hw
    obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_toFinset.mpr (mem_map_fst_universalPrefixTable_mono
      ((Finset.le_sup hqF).trans hn) (Nat.find_spec (hex_n q)))
  have hsum_F₀ : ∑ w ∈ F₀, (2 : ℝ)⁻¹ ^ (w : List Bool).length =
      ∑ w ∈ F₀.image Subtype.val, (2 : ℝ)⁻¹ ^ w.length :=
    (Finset.sum_image (f := fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length)
      fun _ _ _ _ h => Subtype.ext h).symm
  have hle_approx : ∑ w ∈ F₀, (2 : ℝ)⁻¹ ^ (w : List Bool).length ≤
      (universalPrefixApprox n : ℝ) := by
    rw [hsum_F₀, universalPrefixApprox_eq_finsetSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle_omega := universalPrefixApprox_le_chaitinOmega n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- Maximum program length occurring in `universalPrefixTable n`.
private def universalPrefixMaxLen (n : ℕ) : ℕ :=
  (((universalPrefixTable n).map Prod.fst).map List.length).foldr max 0

-- Scaled integer numerator `universalPrefixApprox n * 2 ^ universalPrefixMaxLen n`.
private def universalPrefixScaled (n : ℕ) : ℕ :=
  (((universalPrefixTable n).map Prod.fst).map
    fun w => 2 ^ (universalPrefixMaxLen n - w.length)).sum

private theorem primrec_universalPrefixMaxLen : Primrec universalPrefixMaxLen := by
  have hlens : Primrec fun n => ((universalPrefixTable n).map Prod.fst).map List.length :=
    Primrec.list_map
      (Primrec.list_map primrec_universalPrefixTable (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.list_length.comp Primrec.snd).to₂
  exact (Primrec.list_foldr hlens (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private theorem primrec_universalPrefixScaled : Primrec universalPrefixScaled := by
  have hprog : Primrec fun n => (universalPrefixTable n).map Prod.fst :=
    Primrec.list_map primrec_universalPrefixTable (Primrec.fst.comp Primrec.snd).to₂
  have hel : Primrec₂ fun (n : ℕ) (w : List Bool) => 2 ^ (universalPrefixMaxLen n - w.length) :=
    Primrec₂.mk <| primrec_two_pow.comp
      (Primrec.nat_sub.comp (primrec_universalPrefixMaxLen.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
  exact (Primrec.list_sum (Primrec.list_map hprog hel)).of_eq fun _ => rfl

private theorem universalPrefixScaled_cast (n : ℕ) :
    (universalPrefixApprox n : ℝ) * (2 : ℝ) ^ universalPrefixMaxLen n =
      (universalPrefixScaled n : ℝ) := by
  have hle : ∀ w ∈ (universalPrefixTable n).map Prod.fst, w.length ≤ universalPrefixMaxLen n :=
    (List.foldr_map_max_le_iff List.length).mp le_rfl
  simp only [universalPrefixApprox, listWeight, universalPrefixScaled]
  set L := (universalPrefixTable n).map Prod.fst
  set M := universalPrefixMaxLen n
  clear_value L M
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, Nat.cast_add]
    have ha : a.length ≤ M := hle a List.mem_cons_self
    have hpow_eq : (wordWeight a : ℝ) * (2 : ℝ) ^ M = ((2 ^ (M - a.length) : ℕ) : ℝ) := by
      simp only [wordWeight, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      conv_lhs =>
        rw [← Nat.add_sub_of_le ha, pow_add, ← mul_assoc, inv_pow,
          inv_mul_cancel₀ (by positivity), one_mul]
      push_cast
      rfl
    rw [hpow_eq, ih fun w hw => hle w (List.mem_cons_of_mem a hw)]

/-! ### Undecidability of `universalPrefix.haltingSet`, irrationality, and uncomputability -/

private def universalPrefixHdrTest (cq : Code × List Bool) : Bool :=
  decide (encode (parseCodeHeader cq.2) = encode (some (cq.1, ([] : List Bool))))

private theorem computable_universalPrefixHdrTest : Computable universalPrefixHdrTest :=
  Primrec.eq.decide.to_comp.comp
    (Primrec.encode.to_comp.comp (primrec_parseCodeHeader.to_comp.comp Computable.snd))
    (Primrec.encode.to_comp.comp
      (Computable.option_some.comp (Computable.fst.pair (Computable.const ([] : List Bool)))))

private theorem computable_codeHeader : Computable codeHeader := by
  have hstep : Computable₂ fun (c : Code) (n : ℕ) =>
      (decode (α := List Bool) n).bind fun q =>
        bif universalPrefixHdrTest (c, q) then some q else Option.none :=
    Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond
        (computable_universalPrefixHdrTest.comp
          (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.option_some.comp Computable.snd)
        (Computable.const Option.none)).to₂
  let findHdr : Code →. List Bool := fun c => Nat.rfindOpt fun n =>
    (decode (α := List Bool) n).bind fun q =>
      bif universalPrefixHdrTest (c, q) then some q else Option.none
  have hdom : ∀ c : Code, (findHdr c).Dom := fun c => by
    refine Nat.rfindOpt_dom.mpr ⟨encode (codeHeader c), codeHeader c, ?_⟩
    rw [Option.mem_def, encodek]
    simp [universalPrefixHdrTest, parseCodeHeader_eq_some_iff.mpr (List.append_nil _)]
  refine (Partrec.rfindOpt hstep).of_eq fun c => ?_
  obtain ⟨_, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom c))
  simp only [Option.mem_def, Option.bind_eq_some_iff] at hn
  obtain ⟨q, -, hq⟩ := hn
  cases ht : universalPrefixHdrTest (c, q)
  · simp [ht] at hq
  · simp only [ht, Bool.cond_true, Option.some.injEq] at hq
    have hpc : parseCodeHeader q = some (c, []) :=
      encode_injective (of_decide_eq_true ht)
    have hqc : codeHeader c = q := by simpa using parseCodeHeader_eq_some_iff.mp hpc
    exact (Part.some_get (hdom c)).symm.trans (congrArg Part.some (hq.symm.trans hqc.symm))

private def haltingReduceStep (ab : ℕ × ℕ) (k : ℕ) : Option ℕ :=
  if ab.2 = encode ([] : List Bool) then Code.evaln k (ofNat Code ab.1) 0 else Option.none

private theorem primrec₂_haltingReduceStep : Primrec₂ haltingReduceStep :=
  Primrec₂.mk <| (Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (encode ([] : List Bool))))
    (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 0)))
    (Primrec.const Option.none)).of_eq fun _ => rfl

/-- Deciding the halting domain of `universalPrefix` solves the halting problem. -/
theorem not_computablePred_haltingSet_universalPrefix :
    ¬ ComputablePred fun q : List Bool => q ∈ universalPrefix.haltingSet := by
  intro hhalt
  have hF : Nat.Partrec fun n : ℕ => Nat.rfindOpt (haltingReduceStep n.unpair) :=
    Partrec.nat_iff.mp <| Partrec.rfindOpt
      (Primrec₂.comp primrec₂_haltingReduceStep
        (Primrec.unpair.comp Primrec.fst) Primrec.snd).to_comp
  obtain ⟨d, hd⟩ := Code.exists_code.mp hF
  let D : Code → Code := fun c => d.curry (encode c)
  have hD_eval : ∀ c b, (D c).eval b =
      if b = encode ([] : List Bool) then c.eval 0 else Part.none := by
    intro c b
    simp only [D, Code.eval_curry]
    rw [hd]
    dsimp only
    rw [Nat.unpair_pair]
    by_cases hb : b = encode ([] : List Bool)
    · ext y
      rw [Nat.rfindOpt_mono fun {a m n} hmn ha => by
        simp only [haltingReduceStep, hb, ↓reduceIte] at ha ⊢
        exact Code.evaln_mono hmn ha]
      simp [haltingReduceStep, hb, Code.evaln_complete]
    · simp only [hb, ↓reduceIte]
      rw [Part.eq_none_iff']
      intro hdom
      obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨_, hk⟩ := Nat.rfindOpt_spec hy
      simp only [haltingReduceStep, hb, ↓reduceIte, Option.mem_def] at hk
      cases hk
  have hD_eq_nil : ∀ {c : Code} {p : List Bool}, p ∈ (ofCode (D c)).haltingSet → p = [] := by
    rintro c p ⟨_, hp⟩
    rw [ofCode_produces_iff, hD_eval] at hp
    by_contra hne
    have hne' : encode p ≠ encode ([] : List Bool) := encode_injective.ne hne
    simp only [hne', ↓reduceIte, Part.notMem_none] at hp
  have hD_pf : ∀ c : Code, (ofCode (D c)).IsPrefixFree := fun _ _ hp₁ _ hp₂ _ =>
    (hD_eq_nil hp₁).trans (hD_eq_nil hp₂).symm
  have hiff : ∀ c : Code,
      (codeHeader (D c) ++ [] ∈ universalPrefix.haltingSet) ↔ (c.eval 0).Dom := by
    intro c
    constructor
    · rintro ⟨x, hx⟩
      have hx' := ofCode_produces_iff.mp <|
        ofCode_produces_of_ofPrefixCode_produces
          (universalPrefix_produces_codeHeader_append.mp hx)
      rw [hD_eval] at hx'
      exact Part.dom_iff_mem.mpr ⟨x, by simpa using hx'⟩
    · intro hdom
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
      have hprod : (ofCode (D c)).Produces [] x := by
        rw [ofCode_produces_iff, hD_eval]
        simpa using hx
      exact ⟨x, universalPrefix_produces_codeHeader_append.mpr
        ((ofPrefixCode_produces_iff_of_isPrefixFree (hD_pf c)).mpr hprod)⟩
  have hD_comp : Computable D :=
    (Code.primrec₂_curry.comp (Primrec.const d) Primrec.encode).to_comp
  have hhalt' : ComputablePred fun c : Code => (c.eval 0).Dom :=
    (hhalt.comp (Primrec.list_append.to_comp.comp (computable_codeHeader.comp hD_comp)
      (Computable.const ([] : List Bool)))).of_eq hiff
  exact ComputablePred.halting_problem 0 hhalt'

private def universalPrefixCondHalted (p : List Bool) (t : ℕ) : Bool :=
  ((universalPrefixTable t).map Prod.fst).any fun q => decide (q = p)

private theorem primrec₂_universalPrefixCondHalted : Primrec₂ universalPrefixCondHalted := by
  have hrel : PrimrecRel (fun (L : List (List Bool)) (p : List Bool) => ∃ q ∈ L, q = p) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hpred := hrel.comp
    (Primrec.list_map (primrec_universalPrefixTable.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂) Primrec.fst
  refine Primrec₂.mk <| hpred.decide.of_eq fun ⟨p, t⟩ => ?_
  have hiff : (∃ q ∈ (universalPrefixTable t).map Prod.fst, q = p) ↔
      universalPrefixCondHalted p t = true := by
    simp [universalPrefixCondHalted, List.any_eq_true]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans hiff)

private def approxCondClose (num den : ℕ → ℕ) (p : List Bool) (t : ℕ) : Bool :=
  let m := p.length + 2
  decide ((num m * 2 ^ m + den m) * 2 ^ (universalPrefixMaxLen t + p.length) <
    (universalPrefixScaled t * 2 ^ p.length + 2 ^ universalPrefixMaxLen t) *
      2 ^ m * den m)

private theorem computable₂_approxCondClose {num den : ℕ → ℕ}
    (hnum : Computable num) (hden : Computable den) :
    Computable₂ (approxCondClose num den) := by
  have hm : Computable fun pt : List Bool × ℕ => pt.1.length + 2 :=
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 2)).to_comp.comp Computable.fst
  have hpow2 : Computable fun n : ℕ => 2 ^ n := primrec_two_pow.to_comp
  have hmax_len : Computable fun pt : List Bool × ℕ => universalPrefixMaxLen pt.2 :=
    primrec_universalPrefixMaxLen.to_comp.comp Computable.snd
  have hlen_p : Computable fun pt : List Bool × ℕ => pt.1.length :=
    Computable.list_length.comp Computable.fst
  have hlhs := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (hnum.comp hm) (hpow2.comp hm)) (hden.comp hm))
    (hpow2.comp (Primrec.nat_add.to_comp.comp hmax_len hlen_p))
  have hrhs := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (primrec_universalPrefixScaled.to_comp.comp Computable.snd) (hpow2.comp hlen_p))
        (hpow2.comp hmax_len))
      (hpow2.comp hm))
    (hden.comp hm)
  exact (Primrec.nat_lt.decide.to_comp.comp hlhs hrhs).of_eq fun _ => rfl

private theorem approxCondClose_iff {num den : ℕ → ℕ} (hden_pos : ∀ m, 0 < den m)
    (p : List Bool) (t : ℕ) :
    approxCondClose num den p t = true ↔
      (num (p.length + 2) : ℝ) / (den (p.length + 2) : ℝ) + (2 : ℝ)⁻¹ ^ (p.length + 2) <
        (universalPrefixApprox t : ℝ) + (2 : ℝ)⁻¹ ^ p.length := by
  set m := p.length + 2
  set M := universalPrefixMaxLen t
  have hdpos : (0 : ℝ) < (den m : ℝ) := by exact_mod_cast hden_pos m
  have hdenom : (0 : ℝ) < (den m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (M + p.length) := by positivity
  simp only [approxCondClose, m, decide_eq_true_eq]
  have hcast_lhs :
      (((num m * 2 ^ m + den m) * 2 ^ (M + p.length) : ℕ) : ℝ) =
        ((num m : ℝ) / (den m : ℝ) + (2 : ℝ)⁻¹ ^ m) *
          ((den m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (M + p.length)) := by
    rw [inv_pow]
    field_simp
    push_cast
    ring
  have hcast_rhs :
      (((universalPrefixScaled t * 2 ^ p.length + 2 ^ M) * 2 ^ m * den m : ℕ) : ℝ) =
        ((universalPrefixApprox t : ℝ) + (2 : ℝ)⁻¹ ^ p.length) *
          ((den m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (M + p.length)) := by
    have hpow_p : (2 : ℝ) ^ p.length ≠ 0 := by positivity
    rw [inv_pow, pow_add]
    field_simp
    push_cast
    rw [← universalPrefixScaled_cast t]
    ring
  rw [← @Nat.cast_lt ℝ, hcast_lhs, hcast_rhs, mul_lt_mul_iff_left₀ hdenom]

/-- **Uncomputability of Chaitin's `Ω`**: no pair of computable sequences `(num, den)` with
`den m > 0` approximates `chaitinOmega universalPrefix` within `(2 : ℝ)⁻¹ ^ m` at every `m`. -/
theorem not_exists_computable_approx_chaitinOmega :
    ¬ ∃ (num den : ℕ → ℕ), Computable num ∧ Computable den ∧ (∀ m, 0 < den m) ∧
      ∀ m : ℕ, |chaitinOmega universalPrefix - (num m : ℝ) / (den m : ℝ)| ≤ (2 : ℝ)⁻¹ ^ m := by
  rintro ⟨num, den, hnum, hden, hden_pos, happrox⟩
  let haltTest (p : List Bool) (t : ℕ) : Bool :=
    universalPrefixCondHalted p t || approxCondClose num den p t
  have hhaltTest : Computable₂ haltTest := by
    change Computable fun pt : List Bool × ℕ =>
      universalPrefixCondHalted pt.1 pt.2 || approxCondClose num den pt.1 pt.2
    exact (Computable.cond primrec₂_universalPrefixCondHalted.to_comp (Computable.const true)
      (computable₂_approxCondClose hnum hden)).of_eq
      fun ⟨p, t⟩ => by cases universalPrefixCondHalted p t <;> rfl
  have hex_haltTest : ∀ p : List Bool, ∃ t : ℕ, haltTest p t = true := by
    intro p
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_universalPrefixApprox _
      (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (p.length + 1) by positivity)
    refine ⟨N, ?_⟩
    have hdist := abs_sub_lt_iff.mp ((Real.dist_eq _ _).symm ▸ hN N le_rfl)
    have happ := abs_sub_le_iff.mp (happrox (p.length + 2))
    have hpow_eq : 2 * (2 : ℝ)⁻¹ ^ (p.length + 2) + (2 : ℝ)⁻¹ ^ (p.length + 1) =
        (2 : ℝ)⁻¹ ^ p.length := by
      rw [pow_succ, pow_succ]
      ring
    have hclose : approxCondClose num den p N = true :=
      (approxCondClose_iff hden_pos p N).mpr (by linarith [happ.2, hdist.2, hpow_eq])
    simp [haltTest, hclose]
  have hdom_stage :
      ∀ p : List Bool, (Nat.rfind fun t => Part.some (haltTest p t)).Dom := fun p => by
    obtain ⟨t, ht⟩ := hex_haltTest p
    obtain ⟨t', ht', _⟩ := Nat.rfind_min' (p := fun t => haltTest p t) ht
    exact Part.dom_iff_mem.mpr ⟨t', ht'⟩
  let stage : List Bool → ℕ := fun p =>
    (Nat.rfind fun t => Part.some (haltTest p t)).get (hdom_stage p)
  have hstage : Computable stage :=
    (Partrec.rfind hhaltTest.partrec₂).of_eq fun p => (Part.some_get (hdom_stage p)).symm
  have hiff : ∀ p : List Bool,
      universalPrefixCondHalted p (stage p) = true ↔ p ∈ universalPrefix.haltingSet := by
    intro p
    constructor
    · intro hp
      simp only [universalPrefixCondHalted, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      rw [← hqp]
      exact haltingSet_iff_exists_mem_universalPrefixTable.mpr ⟨stage p, hq⟩
    · intro hp
      by_contra hnot
      have hspec : haltTest p (stage p) = true := by
        simpa [stage] using Nat.rfind_spec (Part.get_mem (hdom_stage p))
      simp only [haltTest, Bool.eq_false_iff.mpr hnot, Bool.false_or] at hspec
      rw [approxCondClose_iff hden_pos] at hspec
      have hnot_mem : p ∉ (universalPrefixTable (stage p)).map Prod.fst := by
        intro hmem
        apply hnot
        simp only [universalPrefixCondHalted, List.any_eq_true, decide_eq_true_eq]
        exact ⟨p, hmem, rfl⟩
      have htail := universalPrefixApprox_add_le_chaitinOmega hp hnot_mem
      have happ := (abs_sub_le_iff.mp (happrox (p.length + 2))).1
      linarith
  exact not_computablePred_haltingSet_universalPrefix <|
    ComputablePred.computable_iff.mpr
      ⟨fun p => universalPrefixCondHalted p (stage p),
        primrec₂_universalPrefixCondHalted.to_comp.comp Computable.id hstage,
        funext fun p => propext (hiff p).symm⟩

/-- **Chaitin's `Ω` is irrational** [Chaitin1974], [LiVitanyi2019]. -/
theorem irrational_chaitinOmega_universalPrefix :
    Irrational (chaitinOmega universalPrefix) := by
  intro ⟨q, hq⟩
  have hq0 : 0 ≤ q := by exact_mod_cast hq.symm ▸ chaitinOmega_nonneg universalPrefix
  have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  apply not_exists_computable_approx_chaitinOmega
  refine ⟨fun _ => q.num.toNat, fun _ => q.den, Computable.const _, Computable.const _,
    fun _ => q.pos, fun m => ?_⟩
  have hq_real : (chaitinOmega universalPrefix : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
    rw [← hq, Rat.cast_def]
    congr 1
    exact_mod_cast hnum.symm
  rw [hq_real, sub_self, abs_zero]
  positivity

-- No computable dyadic integer numerator approximates `chaitinOmega universalPrefix` within
-- `2⁻¹ ^ m`.
private theorem not_exists_computable_dyadic_approx_chaitinOmega :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧
      ∀ m : ℕ, |chaitinOmega universalPrefix - (f m : ℝ) * (2 : ℝ)⁻¹ ^ m| ≤ (2 : ℝ)⁻¹ ^ m := by
  rintro ⟨f, hf, happrox⟩
  apply not_exists_computable_approx_chaitinOmega
  refine ⟨f, fun m => 2 ^ m, hf, primrec_two_pow.to_comp, fun _ => by positivity, fun m => ?_⟩
  simpa [div_eq_mul_inv, inv_pow] using happrox m

/-- **The binary expansion of Chaitin's `Ω` is uncomputable.** -/
theorem not_computable_realBit_chaitinOmega_universalPrefix :
    ¬ Computable (realBit (chaitinOmega universalPrefix)) := by
  intro hbits
  let f : ℕ → ℕ := fun m =>
    Cslib.BitString.binaryValue (realPrefix (chaitinOmega universalPrefix) m)
  have hf : Computable f := by
    have hbit : Computable fun arg : ℕ × (ℕ × ℕ) =>
        (realBit (chaitinOmega universalPrefix) arg.2.1).toNat :=
      ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.comp
        (hbits.comp (Computable.fst.comp Computable.snd))).of_eq fun _ => by
          cases realBit _ _ <;> rfl
    have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) =>
        2 * p.2 + (realBit (chaitinOmega universalPrefix) p.1).toNat :=
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_double.to_comp.comp (Computable.snd.comp Computable.snd)) hbit).to₂
    refine (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq fun m => ?_
    dsimp only [id_eq]
    induction m with
    | zero => simp [f, realPrefix, Cslib.BitString.binaryValue]
    | succ n ih =>
      change 2 * Nat.rec 0 _ n + _ = _
      rw [ih]
      simp only [f, realPrefix_succ, Cslib.BitString.binaryValue_snoc]
  apply not_exists_computable_dyadic_approx_chaitinOmega
  refine ⟨f, hf, fun m => ?_⟩
  have hb := realPrefix_bounds chaitinOmega_universalPrefix_pos.le
    chaitinOmega_universalPrefix_lt_one m
  rw [abs_le]
  constructor <;> linarith

/-! ### Halting connection and incompressibility of initial segments of `Ω` -/

theorem binaryValue_realPrefix_chaitinOmega_mul_lt (n : ℕ) :
    (Cslib.BitString.binaryValue (realPrefix (chaitinOmega universalPrefix) n) : ℝ) *
      (2 : ℝ)⁻¹ ^ n < chaitinOmega universalPrefix := by
  have hb := (realPrefix_bounds chaitinOmega_universalPrefix_pos.le
    chaitinOmega_universalPrefix_lt_one n).1
  refine lt_of_le_of_ne hb fun heq => irrational_chaitinOmega_universalPrefix ?_
  refine ⟨(Cslib.BitString.binaryValue (realPrefix (chaitinOmega universalPrefix) n) : ℚ) *
    (2 : ℚ)⁻¹ ^ n, ?_⟩
  push_cast
  exact heq

/-- **Halting connection**: once `universalPrefixApprox t` overtakes the lower dyadic endpoint
of `Ω ↾ n`, `universalPrefixTable t` already contains every halting program of length at most
`n`. -/
theorem universalPrefixTable_captures_length_le {n t : ℕ}
    (ht : (Cslib.BitString.binaryValue (realPrefix (chaitinOmega universalPrefix) n) : ℝ) *
      (2 : ℝ)⁻¹ ^ n < (universalPrefixApprox t : ℝ))
    {q : List Bool} (hq : q ∈ universalPrefix.haltingSet) (hlen : q.length ≤ n) :
    q ∈ (universalPrefixTable t).map Prod.fst := by
  by_contra hnot
  have htail := universalPrefixApprox_add_le_chaitinOmega hq hnot
  have hupper := (realPrefix_bounds chaitinOmega_universalPrefix_pos.le
    chaitinOmega_universalPrefix_lt_one n).2
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ q.length :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlen
  linarith

-- Returns a binary word absent from `L` (always succeeding because `2 ^ |L| > |L|`).
private def firstFresh (L : List (List Bool)) : List Bool :=
  (Cslib.BitString.enumList L.length).foldr (fun s acc => if s ∈ L then acc else s) []

private theorem firstFresh_notMem (L : List (List Bool)) : firstFresh L ∉ L := by
  have hex : ∃ s ∈ Cslib.BitString.enumList L.length, s ∉ L := by
    by_contra! hall
    have hsub : (Cslib.BitString.enumList L.length).toFinset ⊆ L.toFinset := fun s hs =>
      List.mem_toFinset.mpr (hall s (List.mem_toFinset.mp hs))
    have hcard : 2 ^ L.length ≤ L.length := by
      calc 2 ^ L.length
        _ = (Cslib.BitString.enumList L.length).toFinset.card := by
            rw [List.toFinset_card_of_nodup (Cslib.BitString.nodup_enumList L.length),
              Cslib.BitString.length_enumList]
        _ ≤ L.toFinset.card := Finset.card_le_card hsub
        _ ≤ L.length := List.toFinset_card_le L
    exact (Nat.lt_two_pow_self (n := L.length)).not_ge hcard
  have hfold : ∀ E : List (List Bool), (∃ s ∈ E, s ∉ L) →
      E.foldr (fun s acc => if s ∈ L then acc else s) [] ∉ L := by
    intro E hE
    induction E with
    | nil => simp at hE
    | cons a rest ih =>
      simp only [List.foldr_cons]
      by_cases ha : a ∈ L
      · simp only [ha, ↓reduceIte]
        obtain ⟨s, hs, hsnot⟩ := hE
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd ha hsnot
        · exact ih ⟨s, hs', hsnot⟩
      · simp [ha]
  exact hfold _ hex

private theorem primrec_firstFresh : Primrec firstFresh := by
  have hmem : PrimrecRel fun (L : List (List Bool)) (s : List Bool) => s ∈ L :=
    (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ => by simp
  have hh : Primrec₂ fun (L : List (List Bool)) (sa : List Bool × List Bool) =>
      if sa.1 ∈ L then sa.2 else sa.1 :=
    Primrec₂.mk <| Primrec.ite
      (hmem.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldr (Cslib.BitString.primrec_enumList.comp Primrec.list_length)
    (Primrec.const []) hh).of_eq fun _ => rfl

-- Searches for a stage `t` where `universalPrefixApprox t` overtakes `0.w`.
private def omegaWaitStage (w : List Bool) (t : ℕ) : Option ℕ :=
  let M := max w.length (universalPrefixMaxLen t)
  if Cslib.BitString.binaryValue w * 2 ^ (M - w.length) <
      universalPrefixScaled t * 2 ^ (M - universalPrefixMaxLen t) then
    some t
  else Option.none

private theorem primrec₂_omegaWaitStage : Primrec₂ omegaWaitStage := by
  have hM : Primrec₂ fun (w : List Bool) (t : ℕ) => max w.length (universalPrefixMaxLen t) :=
    Primrec₂.mk <| Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (primrec_universalPrefixMaxLen.comp Primrec.snd)
  have hlhs : Primrec₂ fun (w : List Bool) (t : ℕ) =>
      Cslib.BitString.binaryValue w *
        2 ^ (max w.length (universalPrefixMaxLen t) - w.length) :=
    Primrec₂.mk <| Primrec.nat_mul.comp (primrec_binaryValue.comp Primrec.fst)
      (primrec_two_pow.comp (Primrec.nat_sub.comp (hM.comp Primrec.fst Primrec.snd)
        (Primrec.list_length.comp Primrec.fst)))
  have hrhs : Primrec₂ fun (w : List Bool) (t : ℕ) =>
      universalPrefixScaled t *
        2 ^ (max w.length (universalPrefixMaxLen t) - universalPrefixMaxLen t) :=
    Primrec₂.mk <| Primrec.nat_mul.comp (primrec_universalPrefixScaled.comp Primrec.snd)
      (primrec_two_pow.comp (Primrec.nat_sub.comp (hM.comp Primrec.fst Primrec.snd)
        (primrec_universalPrefixMaxLen.comp Primrec.snd)))
  exact Primrec₂.mk <| (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hlhs hrhs)
    (Primrec.option_some.comp Primrec.snd) (Primrec.const Option.none)).of_eq fun _ => rfl

private theorem omegaWaitStage_eq_some_iff (w : List Bool) (t t' : ℕ) :
    omegaWaitStage w t = some t' ↔
      t' = t ∧ (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ w.length <
        (universalPrefixApprox t : ℝ) := by
  set M := max w.length (universalPrefixMaxLen t)
  have hM1 : w.length ≤ M := le_max_left _ _
  have hM2 : universalPrefixMaxLen t ≤ M := le_max_right _ _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h1 : (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ w.length * (2 : ℝ) ^ M =
      ((Cslib.BitString.binaryValue w * 2 ^ (M - w.length) : ℕ) : ℝ) := by
    conv_lhs =>
      rw [← Nat.add_sub_of_le hM1, pow_add, mul_assoc, ← mul_assoc ((2 : ℝ)⁻¹ ^ w.length),
        inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    push_cast
    rfl
  have h2 : (universalPrefixApprox t : ℝ) * (2 : ℝ) ^ M =
      ((universalPrefixScaled t * 2 ^ (M - universalPrefixMaxLen t) : ℕ) : ℝ) := by
    conv_lhs =>
      rw [← Nat.add_sub_of_le hM2, pow_add, ← mul_assoc, universalPrefixScaled_cast t]
    push_cast
    rfl
  have heq : (Cslib.BitString.binaryValue w * 2 ^ (M - w.length) <
      universalPrefixScaled t * 2 ^ (M - universalPrefixMaxLen t)) ↔
      (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ w.length <
        (universalPrefixApprox t : ℝ) := by
    rw [← @Nat.cast_lt ℝ, ← h1, ← h2, mul_lt_mul_iff_left₀ hpos]
  simp only [omegaWaitStage]
  split_ifs with hlt
  · exact ⟨fun h => ⟨(Option.some.inj h).symm, heq.mp hlt⟩, fun ⟨h, _⟩ => congrArg some h.symm⟩
  · exact ⟨by simp, fun ⟨_, h⟩ => absurd h (heq.not.mp hlt)⟩

-- Bitstrings produced by `universalPrefixBits` up to stage `t`.
private def universalPrefixProduced (t : ℕ) : List (List Bool) :=
  (universalPrefixTable t).map fun px => (decode (α := List Bool) px.2).getD []

private theorem primrec_universalPrefixProduced : Primrec universalPrefixProduced := by
  have hmap : Primrec₂ fun (_ : ℕ) (px : List Bool × ℕ) =>
      (decode (α := List Bool) px.2).getD [] :=
    Primrec₂.mk <|
      Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_map primrec_universalPrefixTable hmap).of_eq fun _ => rfl

/-- **Incompressibility of initial segments of Chaitin's `Ω`**: every `n`-bit prefix `Ω ↾ n` has
prefix-free Kolmogorov complexity at least `n - c`. -/
theorem exists_le_complexity_realPrefix_chaitinOmega :
    ∃ c : ℕ, ∀ n : ℕ,
      n ≤ universalPrefixBits.complexity (realPrefix (chaitinOmega universalPrefix) n) + c := by
  obtain ⟨fU, hfU, hfU_spec⟩ := isPartrec_universalPrefix
  let omegaDiag : List Bool →. List Bool := fun q =>
    (fU q).bind fun m =>
      (Nat.rfindOpt (omegaWaitStage ((decode (α := List Bool) m).getD []))).map fun t =>
        firstFresh (universalPrefixProduced t)
  have hdiag_part : Partrec omegaDiag := by
    have hw : Computable fun m : ℕ => (decode (α := List Bool) m).getD [] :=
      Primrec.option_getD_default.to_comp.comp Computable.decode
    have hrfind : Partrec fun m : ℕ =>
        Nat.rfindOpt (omegaWaitStage ((decode (α := List Bool) m).getD [])) :=
      (Partrec.rfindOpt primrec₂_omegaWaitStage.to_comp).comp hw
    have hmap : Partrec fun m : ℕ =>
        (Nat.rfindOpt (omegaWaitStage ((decode (α := List Bool) m).getD []))).map
          fun t => firstFresh (universalPrefixProduced t) :=
      hrfind.map ((primrec_firstFresh.comp primrec_universalPrefixProduced).to_comp.comp
        Computable.snd).to₂
    exact hfU.bind (hmap.comp Computable.snd)
  have hdiag_pf : InformationTheory.IsPrefixFree {q | (omegaDiag q).Dom} := by
    refine isPrefixFree_universalPrefix.anti fun q hq => ?_
    obtain ⟨_, hm⟩ := Part.dom_iff_mem.mp hq
    obtain ⟨m, hm', _⟩ := Part.mem_bind_iff.mp hm
    exact ⟨m, (hfU_spec q m).mpr hm'⟩
  obtain ⟨c, hc⟩ := minorizesPrefixPartrec_universalPrefixBits omegaDiag hdiag_part hdiag_pf
  refine ⟨c, fun n => ?_⟩
  let w := realPrefix (chaitinOmega universalPrefix) n
  obtain ⟨p, hp_prod, hp_len⟩ :=
    exists_length_eq_complexity (ecomplexity_universalPrefixBits_ne_top w)
  obtain ⟨m, hm_prod, hm_dec⟩ := map_produces_iff.mp hp_prod
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℕ, (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ n <
      (universalPrefixApprox t : ℝ) := by
    have hε : 0 < chaitinOmega universalPrefix -
        (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ n :=
      sub_pos.mpr (binaryValue_realPrefix_chaitinOmega_mul_lt n)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_universalPrefixApprox _ hε
    have hdist := abs_sub_lt_iff.mp ((Real.dist_eq _ _).symm ▸ hN N le_rfl)
    exact ⟨N, by linarith⟩
  have hwait0 : omegaWaitStage ((decode (α := List Bool) m).getD []) t₀ = some t₀ := by
    rw [hm_dec]
    exact (omegaWaitStage_eq_some_iff w t₀ t₀).mpr ⟨rfl, by simpa [w] using ht₀⟩
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨t₀, t₀, hwait0⟩)
  obtain ⟨t', ht'⟩ := Nat.rfindOpt_spec ht
  obtain ⟨rfl, hlt⟩ :=
    (omegaWaitStage_eq_some_iff ((decode (α := List Bool) m).getD []) t' t).mp ht'
  have ht_lt : (Cslib.BitString.binaryValue w : ℝ) * (2 : ℝ)⁻¹ ^ n <
      (universalPrefixApprox t : ℝ) := by
    simpa [hm_dec, w] using hlt
  let z : List Bool := firstFresh (universalPrefixProduced t)
  have hz_ub : universalPrefixBits.complexity z ≤ p.length + c :=
    complexity_le_of_ecomplexity_le (mod_cast hc p z
      (Part.mem_bind ((hfU_spec p m).mp hm_prod) (Part.mem_map _ ht)))
  have hz_lb : n + 1 ≤ universalPrefixBits.complexity z := by
    by_contra! hle_z
    obtain ⟨qz, hqz_prod, hqz_len⟩ :=
      exists_length_eq_complexity (ecomplexity_universalPrefixBits_ne_top z)
    obtain ⟨mz, hmz_prod, hmz_dec⟩ := map_produces_iff.mp hqz_prod
    have hqz_cap := universalPrefixTable_captures_length_le ht_lt ⟨mz, hmz_prod⟩ (by omega)
    obtain ⟨⟨q', y'⟩, hmem_table, hqeq⟩ := List.mem_map.mp hqz_cap
    dsimp only at hqeq
    subst hqeq
    have hsame : y' = mz := Part.mem_unique
      ((hfU_spec q' y').mp (mem_universalPrefixTable_produces hmem_table))
      ((hfU_spec q' mz).mp hmz_prod)
    subst hsame
    exact firstFresh_notMem (universalPrefixProduced t)
      (List.mem_map.mpr ⟨(q', y'), hmem_table, hmz_dec⟩)
  dsimp only [w] at hp_len
  omega

end DescriptionMethod

end Cslib.Kolmogorov
