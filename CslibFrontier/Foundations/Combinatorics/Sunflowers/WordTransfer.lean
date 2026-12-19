/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Nat.Factorial

/-!
# Rainbow coloring transfer from sunflower-free set families to words

This module formalizes the combinatorial reduction from uniform set families to fixed-length word
families used in the exponential sunflower theorem of [OpenAI, *An Exponential Bound for
Sunflowers*][OpenAI2026Sunflowers].

A tuple of symbols is *admissible* (`Admissible`) if its entries are either all equal or pairwise
distinct, and a tuple of words is *word-admissible* (`WordAdmissible`) if every coordinate is
admissible. A family of words is *`r`-word-free* (`WordFree`) if every admissible `r`-tuple from
the family is constant. A random `k`-coloring preserves at least a `k! / k^k ≥ 3⁻ᵏ` rainbow
fraction of any `k`-uniform set family (`exists_rainbow_subfamily`), encoding a sunflower-free
uniform set family into a `WordFree` word family of length `k` (`exists_word_family_of_rainbow`).
Consequently any uniform exponential upper bound `W.card ≤ D ^ k` on `WordFree` families
implies `Cslib.ContainsSunflower r F` for every `k`-uniform family with
`(3 * max 1 D) ^ k < F.card` (`containsSunflower_of_wordBound`).

This module also provides the binary-word pair-naming primitives (`BinaryWord`, `BinaryDirection`,
`pairName`, `binaryAlphabetEmbedding`) used by the recursive equality filter.

## Main definitions

* `Cslib.Combinatorics.Sunflowers.IsConstant`, `Admissible`, `WordAdmissible`, `WordFree`:
  sunflower-freeness for families of words.
* `Cslib.Combinatorics.Sunflowers.BinaryWord`, `BinaryDirection`, `pairName`:
  binary words, nonzero directions, and unordered pair names.
* `Cslib.Combinatorics.Sunflowers.binaryAlphabetEmbedding`: one-hot embedding of `Fin n` into
  `BinaryWord n`.

## Main results

* `Cslib.Combinatorics.Sunflowers.exists_rainbow_subfamily`: existence of a `k! / k^k`-dense
  rainbow subfamily of a `k`-uniform set family.
* `Cslib.Combinatorics.Sunflowers.exists_word_family_of_rainbow`: encoding a rainbow subfamily of a
  sunflower-free set family as a `WordFree` word family.
* `Cslib.Combinatorics.Sunflowers.containsSunflower_of_wordBound`: lifting an exponential word
  bound to `Cslib.ContainsSunflower` over any ground type.
* `Cslib.Combinatorics.Sunflowers.exists_natBase_of_logb_bound`: turning a linear `log₂` bound into
  a uniform natural exponential base.

## References

* [OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], source revision
  `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Combinatorics.Sunflower.{Basic,Binary,Alphabet,
  ColorCount,Rounding,Transfer}`)
-/

public section

namespace Cslib.Combinatorics.Sunflowers

open Finset

section WordFamilies

variable {ι I α β : Type*}

/-- Every entry of the tuple has the same value. This includes the empty tuple. -/
@[expose] def IsConstant (f : ι → β) : Prop :=
  ∀ i j, f i = f j

/-- One coordinate of a sunflower has either a common symbol or pairwise distinct symbols. -/
@[expose] def Admissible (f : ι → β) : Prop :=
  IsConstant f ∨ Function.Injective f

/-- Each coordinate of the tuple of words is admissible. -/
@[expose] def WordAdmissible (w : ι → I → β) : Prop :=
  ∀ c, Admissible (fun i => w i c)

/-- Every admissible ordered `r`-tuple of words in the family is constant. -/
@[expose] def WordFree (r : ℕ) (W : Finset (I → β)) : Prop :=
  ∀ w : Fin r → I → β, (∀ i, w i ∈ W) → WordAdmissible w → IsConstant w

/-- An admissible tuple of words that repeats a word at two distinct indices is constant. -/
theorem WordAdmissible.isConstant_of_repeat {w : ι → I → β} (h : WordAdmissible w)
    {i j : ι} (hne : i ≠ j) (hw : w i = w j) : IsConstant w := by
  intro a b
  funext c
  rcases h c with hc | hc
  · exact hc a b
  · exact (hne (hc (congrFun hw c))).elim

/-- A nonconstant admissible tuple of words is injective. -/
theorem WordAdmissible.injective_of_not_isConstant {w : ι → I → β}
    (h : WordAdmissible w) (hn : ¬ IsConstant w) : Function.Injective w := by
  intro i j heq
  by_contra hne
  exact hn (h.isConstant_of_repeat hne heq)

private theorem containsSunflower_of_indexed [DecidableEq α] {r : ℕ} {F : Finset (Finset α)}
    {w : Fin r → Finset α} (hmem : ∀ i, w i ∈ F) (hinj : Function.Injective w)
    {K : Finset α} (hsub : ∀ i, K ⊆ w i) (hcore : ∀ i j, i ≠ j → w i ∩ w j = K) :
    Cslib.ContainsSunflower r F := by
  let e : Fin r ↪ Finset α := ⟨w, hinj⟩
  refine ⟨Finset.univ.map e, ?_, by simp, K, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hA
    exact hmem i
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hA
    exact hsub i
  · intro A hA B hB hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hB
    exact hcore i j fun heq => hne (congrArg e heq)

private theorem zero_uniform_card_le_one {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card = 0) :
    F.card ≤ 1 :=
  Finset.card_le_one.mpr fun A hA B hB =>
    (Finset.card_eq_zero.mp (hF A hA)).trans (Finset.card_eq_zero.mp (hF B hB)).symm

end WordFamilies

section BinaryWords

/-- Length-`b` binary words over `ZMod 2`. -/
abbrev BinaryWord (b : ℕ) := Fin b → ZMod 2

/-- Nonzero binary directions of length `b`. -/
abbrev BinaryDirection (b : ℕ) := {p : BinaryWord b // p ≠ 0}

/-- The cardinality of `BinaryWord b` is `2 ^ b`. -/
theorem card_binaryWord (b : ℕ) :
    Fintype.card (BinaryWord b) = 2 ^ b := by
  simp [BinaryWord, ZMod.card]

/-- Every positive length admits a nonzero binary direction (the all-ones word). -/
instance {b : ℕ} : Nonempty (BinaryDirection (b + 1)) :=
  ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩⟩

private theorem has_pivot {b : ℕ} (p : BinaryDirection b) : ∃ i, p.val i = 1 := by
  by_contra! h
  exact p.property (funext fun i =>
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (h i))

private noncomputable def pivot {b : ℕ} (p : BinaryDirection b) : Fin b :=
  Classical.choose (has_pivot p)

private theorem pivot_bit {b : ℕ} (p : BinaryDirection b) :
    p.val (pivot p) = 1 :=
  Classical.choose_spec (has_pivot p)

/-- The `b`-bit name of the unordered pair `{x, x + p}` in direction `p`. -/
noncomputable def pairName {b : ℕ} (p : BinaryDirection (b + 1))
    (x : BinaryWord (b + 1)) : BinaryWord b :=
  fun i => x ((pivot p).succAbove i) + x (pivot p) * p.val ((pivot p).succAbove i)

/-- Two words share a pair name in direction `p` iff they are equal or differ by `p`. -/
theorem pairName_eq_iff {b : ℕ} (p : BinaryDirection (b + 1)) (x y : BinaryWord (b + 1)) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y := by
  constructor
  · intro he
    have hn (i) : x i + x (pivot p) * p.val i = y i + y (pivot p) * p.val i := by
      rcases (pivot p).eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [pivot_bit]
        exact (show ∀ a b : ZMod 2, a + a * 1 = b + b * 1 by decide) _ _
      · exact congrFun he j
    by_cases hs : x (pivot p) = y (pivot p)
    · exact Or.inl (funext fun i => add_right_cancel (hs ▸ hn i))
    · exact Or.inr (funext fun i =>
        (show ∀ a b c d e : ZMod 2, a ≠ b → c + a * e = d + b * e → e = c + d by decide)
          _ _ _ _ _ hs (hn i))
  · rintro (rfl | he)
    · rfl
    · have hp : 1 = x (pivot p) + y (pivot p) := (pivot_bit p).symm.trans (congrFun he _)
      funext i
      simp only [pairName, he, Pi.add_apply]
      exact (show ∀ a b c d : ZMod 2, 1 = a + b →
        c + a * (c + d) = d + b * (c + d) by decide) _ _ _ _ hp

/-- Adding a binary word to itself yields `0`. -/
@[simp, scoped grind =] theorem binaryWord_add_self {b : ℕ} (x : BinaryWord b) : x + x = 0 :=
  funext fun i => (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

/-- Adding the same binary word twice cancels it. -/
@[simp, scoped grind =] theorem binaryWord_add_cancel_right {b : ℕ} (x y : BinaryWord b) :
    x + y + y = x := by
  rw [add_assoc, binaryWord_add_self, add_zero]

/-- One-hot embedding of `Fin n` into `BinaryWord n`. -/
@[expose] def binaryAlphabetEmbedding (n : ℕ) : Fin n ↪ BinaryWord n where
  toFun x i := if x = i then 1 else 0
  inj' x y h := by
    by_contra hne
    exact hne (show y = x by simpa using congrFun h x).symm

end BinaryWords

section RainbowTransfer

private noncomputable def extendColor {α : Type*} {k : ℕ} (hk : 0 < k)
    (U : Finset α) (f : U → Fin k) (x : α) : Fin k :=
  open Classical in if h : x ∈ U then f ⟨x, h⟩ else ⟨0, hk⟩

private theorem card_good_colors {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (A U : Finset α) (hAU : A ⊆ U) (hA : A.card = k) :
    k.factorial * k ^ U.card ≤
      (univ.filter fun f : U → Fin k =>
        Function.Bijective fun x : A => extendColor hk U f x).card * k ^ k := by
  classical
  let Good := fun f : U → Fin k => Function.Bijective fun x : A => extendColor hk U f x
  let join : (A ≃ Fin k) × ((U \ A : Finset α) → Fin k) → (U → Fin k) :=
    fun p u => if h : u.val ∈ A then p.1 ⟨u, h⟩
      else p.2 ⟨u, mem_sdiff.mpr ⟨u.property, h⟩⟩
  have hjoin (p) : Good (join p) := by
    change Function.Bijective fun x : A => extendColor hk U (join p) x
    convert p.1.bijective using 1
    funext x
    simp [extendColor, join, x.property, hAU x.property]
  have hinj : Function.Injective join := by
    intro p q h
    apply Prod.ext
    · refine Equiv.ext fun x => ?_
      simpa [join, x.property] using congrFun h (⟨x, hAU x.property⟩ : U)
    · funext x
      obtain ⟨hxU, hxA⟩ := mem_sdiff.mp x.property
      simpa [join, hxA] using congrFun h (⟨x, hxU⟩ : U)
  have hcount := Fintype.card_le_of_injective
    (fun p => (⟨join p, hjoin p⟩ : {f // Good f})) (fun _ _ h => hinj (congrArg Subtype.val h))
  have e : A ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hA)
  rw [Fintype.card_prod, Fintype.card_equiv e, Fintype.card_fun] at hcount
  simp only [Fintype.card_coe, hA, Fintype.card_fin] at hcount
  rw [Fintype.card_of_subtype (univ.filter Good) (by simp)] at hcount
  have hsum : (U \ A).card + k = U.card := hA ▸ card_sdiff_add_card_eq_card hAU
  calc
    k.factorial * k ^ U.card = (k.factorial * k ^ (U \ A).card) * k ^ k := by
      rw [← hsum, pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- Some `k`-coloring retains at least a `k! / k ^ k` fraction of any finite `k`-uniform family
as rainbow sets. -/
theorem exists_rainbow_subfamily {α : Type*} {k : ℕ} (hk : 0 < k)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = k) :
    ∃ (c : α → Fin k) (G : Finset (Finset α)), G ⊆ F ∧
      (∀ A ∈ G, Function.Bijective fun x : A => c x) ∧
      F.card * k.factorial ≤ G.card * k ^ k := by
  classical
  let U : Finset α := F.biUnion id
  let Good := fun (c : U → Fin k) (A : Finset α) =>
    Function.Bijective fun x : A => extendColor hk U c x
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, -, hc⟩ := (univ : Finset (U → Fin k)).exists_max_image
    (fun c => (F.filter (Good c)).card) univ_nonempty
  refine ⟨extendColor hk U c, F.filter (Good c), filter_subset _ _,
    fun _ hA => (mem_filter.mp hA).2, ?_⟩
  have hcount (A) (hA : A ∈ F) := card_good_colors hk A U (subset_biUnion_of_mem id hA) (hF A hA)
  have hswap : ∑ A ∈ F, (univ.filter fun c => Good c A).card =
      ∑ f : U → Fin k, (F.filter (Good f)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have allColors : Fintype.card (U → Fin k) = k ^ U.card := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have htotal : F.card * (k.factorial * k ^ U.card) ≤
      (k ^ U.card * (F.filter (Good c)).card) * k ^ k := calc
    _ = ∑ _A ∈ F, k.factorial * k ^ U.card := by simp
    _ ≤ ∑ A ∈ F, (univ.filter fun c => Good c A).card * k ^ k := sum_le_sum hcount
    _ = (∑ f : U → Fin k, (F.filter (Good f)).card) * k ^ k := by rw [← sum_mul, hswap]
    _ ≤ (∑ _f : U → Fin k, (F.filter (Good c)).card) * k ^ k :=
      Nat.mul_le_mul_right _ (sum_le_sum hc)
    _ = _ := by simp [allColors]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k ^ U.card from Nat.pow_pos hk)
  simpa only [mul_left_comm, mul_assoc, mul_comm] using htotal

/-- A positive coefficient of `log₂ N` in a linear comparison bound yields a uniform
natural base. -/
theorem exists_natBase_of_logb_bound {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ k N : ℕ,
      (0 < N → ρ * Real.logb 2 N ≤ (k : ℝ) * c) → N ≤ D ^ k := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 : ℝ) ^ (c / ρ))
  have hpos : 0 < (D : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hD
  have hD' : 0 < D := by exact_mod_cast hpos
  refine ⟨D, hD', fun k N h => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have hlog : Real.logb 2 N ≤ (c / ρ) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    simpa only [mul_comm] using h hN
  have hcard := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hN)).mp hlog
  rw [Real.rpow_mul_natCast (by norm_num)] at hcard
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hD.le k
  exact_mod_cast hcard.trans hpow

private theorem rainbow_encoding {α : Type*} {k : ℕ}
    (G : Finset (Finset α)) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective fun x : A => c x) :
    ∃ (n : ℕ) (encode : G → Fin k → Fin n) (decode : Fin n → α),
      Function.Injective decode ∧
      ∀ (A : G) (x : α), x ∈ (A : Finset α) ↔ decode (encode A (c x)) = x := by
  classical
  let U := G.biUnion id
  let e (A : G) : (A : Finset α) ≃ Fin k := Equiv.ofBijective _ (hc A A.property)
  let point (A : G) (j : Fin k) : U :=
    ⟨(e A).symm j, Finset.mem_biUnion.mpr ⟨A, A.property, ((e A).symm j).property⟩⟩
  let encode (A : G) (j : Fin k) := U.equivFin (point A j)
  let decode (u : Fin U.card) : α := U.equivFin.symm u
  have hdecode (A : G) (j : Fin k) : decode (encode A j) = ((e A).symm j).val := by
    simp [decode, encode, point]
  refine ⟨U.card, encode, decode, Subtype.val_injective.comp U.equivFin.symm.injective, ?_⟩
  intro A x
  rw [hdecode]
  exact ⟨fun hx => by
      have he : (e A) ⟨x, hx⟩ = c x := rfl
      rw [← he, Equiv.symm_apply_apply],
    fun hx => hx ▸ ((e A).symm (c x)).property⟩

/-- A rainbow subfamily of a sunflower-free set family embeds as an equally large `WordFree`
family of words over a finite alphabet. -/
theorem exists_word_family_of_rainbow {α : Type*} [DecidableEq α] {k r : ℕ}
    {G F : Finset (Finset α)} (hGF : G ⊆ F) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective fun x : A => c x)
    (hfree : ¬ Cslib.ContainsSunflower r F) :
    ∃ (n : ℕ) (W : Finset (Fin k → Fin n)), W.card = G.card ∧ WordFree r W := by
  classical
  obtain ⟨n, encode, decode, hd, hmem⟩ := rainbow_encoding G c hc
  have hinj : Function.Injective encode := fun A B hab =>
    Subtype.ext (Finset.ext fun x => by rw [hmem, hmem, hab])
  refine ⟨n, Finset.univ.image encode, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
  intro w hw hadm
  by_contra hnc
  have hwi := hadm.injective_of_not_isConstant hnc
  have hlift (i : Fin r) : ∃ A : G, encode A = w i := by
    obtain ⟨A, -, ha⟩ := Finset.mem_image.mp (hw i)
    exact ⟨A, ha⟩
  choose A hA using hlift
  have hAinj : Function.Injective fun i => (A i : Finset α) := fun i j hij =>
    hwi (by rw [← hA i, ← hA j, Subtype.ext hij])
  have hAmem (i : Fin r) (x : α) :
      x ∈ (A i : Finset α) ↔ decode (w i (c x)) = x := by rw [← hA, hmem]
  let K := (G.biUnion id).filter fun x => ∀ i, x ∈ (A i : Finset α)
  apply hfree
  refine containsSunflower_of_indexed (K := K) (fun i => hGF (A i).property) hAinj
    (fun i x hx => (Finset.mem_filter.mp hx).2 i) fun i j hij => Finset.ext fun x => ?_
  constructor
  · intro hx
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A i, (A i).property, hi⟩, ?_⟩
    have heq : w i (c x) = w j (c x) :=
      hd (((hAmem i x).mp hi).trans ((hAmem j x).mp hj).symm)
    rcases hadm (c x) with hall | hdistinct
    · exact fun t => (hAmem t x).mpr ((congrArg decode (hall t i)).trans ((hAmem i x).mp hi))
    · exact (hij (hdistinct heq)).elim
  · intro hx
    have hAll := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨hAll i, hAll j⟩

universe u

/-- A uniform exponential bound for `WordFree` families lifts to `Cslib.ContainsSunflower` for
uniform set families on every ground type in universe `u`. -/
theorem containsSunflower_of_wordBound {r D : ℕ}
    (hWord : ∀ (k n : ℕ) (W : Finset (Fin k → Fin n)), WordFree r W → W.card ≤ D ^ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → Cslib.ContainsSunflower r F := by
  refine ⟨3 * max 1 D, by omega, fun k α _ F hF hlarge => ?_⟩
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero] at hlarge
    exact (hlarge.not_ge (zero_uniform_card_le_one hF)).elim
  obtain ⟨c, G, hGF, hc, hcount⟩ := exists_rainbow_subfamily (Nat.pos_of_ne_zero hk) F hF
  by_contra hfree
  obtain ⟨n, W, hcard, hW⟩ := exists_word_family_of_rainbow hGF c hc hfree
  have hG : G.card ≤ (max 1 D) ^ k :=
    hcard ▸ (hWord k n W hW).trans (Nat.pow_le_pow_left (le_max_right 1 D) _)
  apply hlarge.not_ge
  apply Nat.le_of_mul_le_mul_right (c := k.factorial) _ (Nat.factorial_pos _)
  calc
    F.card * k.factorial ≤ G.card * k ^ k := hcount
    _ ≤ (max 1 D) ^ k * (3 ^ k * k.factorial) :=
      Nat.mul_le_mul hG (Nat.pow_self_le_three_pow_mul_factorial k)
    _ = (3 * max 1 D) ^ k * k.factorial := by rw [mul_pow]; ac_rfl

end RainbowTransfer

end Cslib.Combinatorics.Sunflowers
