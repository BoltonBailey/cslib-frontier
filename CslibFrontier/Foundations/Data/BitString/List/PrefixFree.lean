/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Self-Delimiting Binary Codes and Prefix-Free Concatenation Combinators

This module provides deterministic concatenation combinators for `InformationTheory.IsPrefixFree`
together with two basic binary prefix-free codes in `Cslib.BitString`:

* `Cslib.BitString.finIdxBits`: fixed-width `⌈log₂ K⌉`-bit little-endian encoding of `Fin K`.
* `Cslib.BitString.eliasGamma` and `Cslib.BitString.decodeEliasGamma`: a little-endian-suffix
  variant of Peter Elias's 1975 gamma code [Elias1975] for positive integers `m ≥ 1`. It emits
  `⌊log₂ m⌋` leading `false` bits, a `true` delimiter bit, and the `⌊log₂ m⌋` low-order binary
  bits of `m` least-significant bit first (via `Cslib.BitString.lowBits`, whereas Elias [Elias1975]
  orders the suffix bits most-significant bit first, e.g., `eliasGamma 6 = [false, false, true,
  false, true]` vs. `00110`), preserving the exact codeword length `2 * ⌊log₂ m⌋ + 1`, unique
  decodability on `{m | 1 ≤ m}`, and prefix-freeness.

## Main definitions

* `Cslib.BitString.finIdxBits`: fixed-width `⌈log₂ K⌉`-bit binary encoding of `Fin K`.
* `Cslib.BitString.eliasGamma`, `Cslib.BitString.decodeEliasGamma`: little-endian-suffix variant of
  the Elias gamma code [Elias1975] of length `2 * ⌊log₂ m⌋ + 1` and its left inverse on `m ≥ 1`.
* `Cslib.BitString.encodeFintype`, `Cslib.BitString.encodeMemFinset`,
  `Cslib.BitString.encodeRestr`: canonical binary encodings for finite types, membership, and
  restricted maps.

## Main results

* `InformationTheory.IsPrefixFree.bind_append`,
  `Cslib.BitString.prefix_append_of_length_eq`,
  `Cslib.BitString.prefix_append_of_isPrefixFree`,
  `Cslib.BitString.isPrefixFree_biUnion_append`,
  `Cslib.BitString.isPrefixFree_image_append`,
  `Cslib.BitString.isPrefixFree_prod_append`,
  `Cslib.BitString.injOn_append`,
  `Cslib.BitString.injOn_prod_append`: sequential dependent concatenation of prefix-free codes
  remains prefix-free and uniquely decomposable; equal-length or prefix-free heads preserve prefix
  relations on tails.
* `Cslib.BitString.finIdxBits_injective`,
  `Cslib.BitString.isPrefixFree_range_finIdxBits`,
  `Cslib.BitString.clog_two_lt_logb_add_one`,
  `Cslib.BitString.clog_two_lt_logb_add_one_of_le`: fixed-width index code properties and ceiling
  slack bounds `(Nat.clog 2 K : ℝ) < Real.logb 2 K + 1`.
* `Cslib.BitString.encodeFintype`, `Cslib.BitString.encodeMemFinset`,
  `Cslib.BitString.encodeRestr`: canonical binary encodings, exact lengths, and injectivity for
  finite types, subsets, and restricted maps (`encodeFintype_injective`, `encodeMemFinset_inj`,
  `encodeRestr_inj`, `encodeRestr_subset_inj`).
* `Cslib.BitString.decodeEliasGamma_eliasGamma`,
  `Cslib.BitString.injOn_eliasGamma`,
  `Cslib.BitString.isPrefixFree_range_eliasGamma`,
  `Cslib.BitString.isPrefixFree_eliasGamma`: codeword length, left-invertibility, injectivity on
  `{m | 1 ≤ m}`, and prefix-freeness of `eliasGamma`.

## References

* [P. Elias, *Universal Codeword Sets and Representations of the Integers*][Elias1975].
-/

public section

namespace Cslib.BitString

open InformationTheory

/-! ### Self-delimiting and prefix-free combinators -/

/-- Equal-length prefixes of equal or prefix-related concatenations must be equal,
leaving a prefix relation on the tails. -/
theorem prefix_append_of_length_eq {α : Type*} {u₁ u₂ v₁ v₂ : List α}
    (hlen : u₁.length = u₂.length) (hp : u₁ ++ v₁ <+: u₂ ++ v₂) : u₁ = u₂ ∧ v₁ <+: v₂ :=
  let ⟨w, hw⟩ := hp
  (List.append_inj (List.append_assoc _ _ _ ▸ hw) hlen).imp_right (⟨w, ·⟩)

/-- Equal concatenations with prefixes drawn from a prefix-free set have equal prefix and suffix. -/
theorem append_inj_of_isPrefixFree {ι : Type*} {S : Set (List ι)}
    (hS : IsPrefixFree S) {u₁ u₂ v₁ v₂ : List ι}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (heq : u₁ ++ v₁ = u₂ ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  rcases List.append_eq_append_iff.mp heq with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · simp [show t = [] by simpa using (hS _ hu₁ _ hu₂ ⟨t, rfl⟩).symm]
  · simp [show t = [] by simpa using (hS _ hu₂ _ hu₁ ⟨t, rfl⟩).symm]

/-- A prefix of concatenations whose heads are drawn from a prefix-free set forces
equal heads and a prefix relation on the tails. -/
theorem prefix_append_of_isPrefixFree {α : Type*} {S : Set (List α)}
    (hpf : IsPrefixFree S) {u₁ u₂ v₁ v₂ : List α}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hp : u₁ ++ v₁ <+: u₂ ++ v₂) : u₁ = u₂ ∧ v₁ <+: v₂ :=
  let ⟨w, hw⟩ := hp
  (append_inj_of_isPrefixFree hpf hu₁ hu₂ (List.append_assoc _ _ _ ▸ hw)).imp_right (⟨w, ·⟩)

/-- Dependent concatenation of a prefix-free prefix set `S` with fiberwise prefix-free suffix sets
`T u` is prefix-free. -/
theorem _root_.InformationTheory.IsPrefixFree.bind_append {ι : Type*}
    {S : Set (List ι)} {T : List ι → Set (List ι)}
    (hS : InformationTheory.IsPrefixFree S)
    (hT : ∀ u ∈ S, InformationTheory.IsPrefixFree (T u)) :
    InformationTheory.IsPrefixFree {w | ∃ u ∈ S, ∃ v ∈ T u, w = u ++ v} := by
  rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ h
  obtain ⟨rfl, hv⟩ := prefix_append_of_isPrefixFree hS hu₁ hu₂ h
  rw [hT u₁ hu₁ v₁ hv₁ v₂ hv₂ hv]

/-- Finite `Finset.biUnion` form of `IsPrefixFree.bind_append`. -/
theorem isPrefixFree_biUnion_append {ι : Type*} [DecidableEq ι]
    {S : Finset (List ι)} {T : List ι → Finset (List ι)}
    (hS : IsPrefixFree (S : Set (List ι)))
    (hT : ∀ u ∈ S, IsPrefixFree (T u : Set (List ι))) :
    IsPrefixFree ((S.biUnion fun u => (T u).image (u ++ ·) : Finset (List ι)) : Set (List ι)) :=
  (hS.bind_append (T := fun u => (T u : Set (List ι))) hT).anti fun _ h => by
    simpa [eq_comm] using h

/-- Sequential encoding `x ↦ enc₁ x ++ enc₂ x` on `D` is prefix-free whenever `enc₁ '' D` is
prefix-free and `enc₂` is prefix-free on each `enc₁`-fiber of `D`. -/
theorem isPrefixFree_image_append {γ ι : Type*} {D : Set γ}
    {enc₁ enc₂ : γ → List ι}
    (h₁ : IsPrefixFree (enc₁ '' D))
    (h₂ : ∀ x ∈ D, IsPrefixFree (enc₂ '' {y ∈ D | enc₁ y = enc₁ x})) :
    IsPrefixFree ((fun x => enc₁ x ++ enc₂ x) '' D) :=
  (h₁.bind_append (T := fun u => enc₂ '' {y ∈ D | enc₁ y = u}) fun _ ⟨x, hx, h⟩ => h ▸ h₂ x hx).anti
    fun _ ⟨x, hx, h⟩ => ⟨enc₁ x, ⟨x, hx, rfl⟩, enc₂ x, ⟨x, ⟨hx, rfl⟩, rfl⟩, h.symm⟩

/-- Sequential encoding `x ↦ enc₁ x ++ enc₂ x` is injective on `D` whenever `enc₁ '' D` is
prefix-free and the pair `(enc₁, enc₂)` is injective on `D`. -/
theorem injOn_append {γ ι : Type*} {D : Set γ} {enc₁ enc₂ : γ → List ι}
    (h₁ : IsPrefixFree (enc₁ '' D))
    (hinj : Set.InjOn (fun x => (enc₁ x, enc₂ x)) D) :
    Set.InjOn (fun x => enc₁ x ++ enc₂ x) D :=
  fun x hx y hy h => hinj hx hy
    (Prod.ext_iff.mpr (append_inj_of_isPrefixFree h₁ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h))

/-- Dependent pair encoding `(a, b) ↦ enc₁ a ++ enc₂ a b` is injective on `D : Set (α × β)` when
`enc₁` is injective and prefix-free on `Prod.fst '' D` and `enc₂ a` is injective on each slice. -/
theorem injOn_prod_append {α β ι : Type*} {D : Set (α × β)}
    {enc₁ : α → List ι} {enc₂ : α → β → List ι}
    (hinj₁ : Set.InjOn enc₁ (Prod.fst '' D))
    (hpf₁ : IsPrefixFree (enc₁ '' (Prod.fst '' D)))
    (hinj₂ : ∀ a, Set.InjOn (enc₂ a) {b | (a, b) ∈ D}) :
    Set.InjOn (fun p : α × β => enc₁ p.1 ++ enc₂ p.1 p.2) D :=
  injOn_append (Set.image_image enc₁ Prod.fst D ▸ hpf₁) fun ⟨a₁, _⟩ h₁ ⟨_, _⟩ h₂ h => by
    cases hinj₁ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ (Prod.mk.inj h).1
    exact Prod.ext rfl (hinj₂ a₁ h₁ h₂ (Prod.mk.inj h).2)

/-- Dependent pair encoding `(a, b) ↦ enc₁ a ++ enc₂ a b` has prefix-free image on `D` when `enc₁`
is injective and prefix-free on `Prod.fst '' D` and `enc₂ a` is prefix-free on each slice. -/
theorem isPrefixFree_prod_append {α β ι : Type*} {D : Set (α × β)}
    {enc₁ : α → List ι} {enc₂ : α → β → List ι}
    (hinj₁ : Set.InjOn enc₁ (Prod.fst '' D))
    (hpf₁ : IsPrefixFree (enc₁ '' (Prod.fst '' D)))
    (hpf₂ : ∀ a, IsPrefixFree (enc₂ a '' {b | (a, b) ∈ D})) :
    IsPrefixFree ((fun p : α × β => enc₁ p.1 ++ enc₂ p.1 p.2) '' D) :=
  isPrefixFree_image_append (Set.image_image enc₁ Prod.fst D ▸ hpf₁) fun ⟨a, _⟩ hp =>
    (hpf₂ a).anti fun _ ⟨⟨_, b'⟩, ⟨hq, he⟩, h⟩ => by
      cases hinj₁ ⟨_, hq, rfl⟩ ⟨_, hp, rfl⟩ he
      exact ⟨b', hq, h⟩

/-- Any set of words of a common fixed length `k` is prefix-free. -/
theorem isPrefixFree_of_length_eq {ι : Type*} {S : Set (List ι)} {k : ℕ}
    (hlen : ∀ w ∈ S, w.length = k) : IsPrefixFree S :=
  fun u hu v hv hp => hp.eq_of_length ((hlen u hu).trans (hlen v hv).symm)

/-! ### Fixed-width binary index code (`finIdxBits`) -/

/-- Fixed-width binary encoding of `i : Fin K` in `⌈log₂ K⌉` little-endian bits. -/
@[expose] def finIdxBits (K : ℕ) (i : Fin K) : List Bool :=
  lowBits (Nat.clog 2 K) i.val

@[simp]
theorem length_finIdxBits (K : ℕ) (i : Fin K) :
    (finIdxBits K i).length = Nat.clog 2 K :=
  length_lowBits (Nat.clog 2 K) i.val

/-- `finIdxBits K` is injective on `Fin K`. -/
theorem finIdxBits_injective (K : ℕ) : Function.Injective (finIdxBits K) := by
  have hl (i : Fin K) : (finIdxBits K i).foldr Nat.bit 0 = i.val :=
    Nat.foldr_bit_testBit (Nat.size_le.mpr (i.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two K)))
  exact fun i₁ i₂ h => Fin.ext (by rw [← hl i₁, ← hl i₂, h])

/-- The codeword set of `finIdxBits K` has uniform length `⌈log₂ K⌉` and is prefix-free. -/
theorem isPrefixFree_range_finIdxBits (K : ℕ) :
    IsPrefixFree (Set.range (finIdxBits K)) :=
  isPrefixFree_of_length_eq fun _ ⟨_, h⟩ => h ▸ length_finIdxBits K _

/-- Ceiling slack bound: for `1 ≤ K`, `⌈log₂ K⌉ < log₂ K + 1`. -/
theorem clog_two_lt_logb_add_one {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) < Real.logb 2 K + 1 :=
  Real.natCeil_logb_natCast 2 K ▸ Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by simp [hK]))

/-- Monotone ceiling-log slack bound: for `1 ≤ a` and `(a : ℝ) ≤ b`,
`⌈log₂ a⌉ < log₂ b + 1`. -/
theorem clog_two_lt_logb_add_one_of_le {a : ℕ} {b : ℝ} (ha : 1 ≤ a) (hab : (a : ℝ) ≤ b) :
    (Nat.clog 2 a : ℝ) < Real.logb 2 b + 1 :=
  (clog_two_lt_logb_add_one ha).trans_le
    (add_le_add (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha) hab) le_rfl)

/-! ### Elias gamma positive-integer code (`eliasGamma`) -/

/-- Little-endian-suffix variant of Peter Elias's 1975 gamma code [Elias1975] for positive integers
`m ≥ 1`: `⌊log₂ m⌋` leading `false` bits, a `true` delimiter bit, and the `⌊log₂ m⌋` low-order
binary bits of `m` in least-significant-first order (`lowBits`). Unlike Elias's most-significant-
first suffix convention (e.g., `eliasGamma 6 = [false, false, true, false, true]` vs. `00110`),
using `lowBits` composes directly with `Nat.foldr_bit_testBit` while keeping the exact codeword
length `2 * ⌊log₂ m⌋ + 1` and prefix-freeness. -/
@[expose] def eliasGamma (m : ℕ) : List Bool :=
  let k := Nat.log 2 m
  List.replicate k false ++ true :: lowBits k m

/-- Computable left inverse for `eliasGamma` on positive integers: drops the unary prefix and `true`
delimiter and folds the remaining low-order bits with leading bit `1`. -/
def decodeEliasGamma (code : List Bool) : ℕ :=
  (code.drop (code.length / 2 + 1)).foldr Nat.bit 1

@[simp]
theorem length_eliasGamma (m : ℕ) :
    (eliasGamma m).length = 2 * Nat.log 2 m + 1 := by
  simp [eliasGamma, Nat.two_mul, Nat.add_assoc]

theorem eliasGamma_ne_nil (m : ℕ) : eliasGamma m ≠ [] := by
  simp [← List.length_pos_iff]

/-- `decodeEliasGamma` recovers every positive integer `m ≥ 1` from `eliasGamma m`. -/
@[simp]
theorem decodeEliasGamma_eliasGamma {m : ℕ} (hm : 1 ≤ m) :
    decodeEliasGamma (eliasGamma m) = m := by
  set k := Nat.log 2 m
  have hlt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hdiv : m / 2 ^ k = 1 := Nat.div_eq_of_lt_le
    (by simpa using Nat.pow_log_le_self 2 (by omega)) (by simpa [Nat.pow_succ'] using hlt)
  have hbit : m.testBit k = true := by simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  simpa [decodeEliasGamma, eliasGamma, lowBits, List.drop_append, List.range_succ, hbit, k,
    show (k + (k + 1)) / 2 + 1 = k + 1 by omega] using Nat.foldr_bit_testBit (Nat.size_le.mpr hlt)

/-- `eliasGamma` is injective on positive integers `{m : ℕ | 1 ≤ m}`. -/
theorem injOn_eliasGamma : Set.InjOn eliasGamma {m : ℕ | 1 ≤ m} :=
  fun _ h₁ _ h₂ h => by rw [← decodeEliasGamma_eliasGamma h₁, ← decodeEliasGamma_eliasGamma h₂, h]

/-- The full range of `eliasGamma` is prefix-free. -/
theorem isPrefixFree_range_eliasGamma : IsPrefixFree (Set.range eliasGamma) := by
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ ⟨r, hr⟩
  have htw (k : ℕ) (l : List Bool) :
      ((List.replicate k false ++ true :: l).takeWhile (!·)).length = k := by
    induction k <;> simp_all
  exact List.IsPrefix.eq_of_length ⟨r, hr⟩ <| by
    rw [length_eliasGamma, length_eliasGamma]
    simpa [eliasGamma, List.append_assoc, htw] using
      congrArg (fun l => (l.takeWhile (!·)).length) hr

/-- `eliasGamma '' {m : ℕ | 1 ≤ m}` is prefix-free. -/
theorem isPrefixFree_eliasGamma : IsPrefixFree (eliasGamma '' {m : ℕ | 1 ≤ m}) :=
  isPrefixFree_range_eliasGamma.anti (Set.image_subset_range _ _)

/-! ### Fixed-width encodings of finite structures -/

/-- Fixed-width binary encoding of a finite type `α` via `finIdxBits`. -/
noncomputable def encodeFintype {α : Type*} [Fintype α] (x : α) : List Bool :=
  finIdxBits (Fintype.card α) (Fintype.equivFin α x)

@[simp] theorem length_encodeFintype {α : Type*} [Fintype α] (x : α) :
    (encodeFintype x).length = Nat.clog 2 (Fintype.card α) := length_finIdxBits (Fintype.card α) _

theorem encodeFintype_injective {α : Type*} [Fintype α] :
    Function.Injective (encodeFintype (α := α)) :=
  (finIdxBits_injective (Fintype.card α)).comp (Fintype.equivFin α).injective

open Classical in
/-- Fixed-width encoding of an element `x ∈ F` of a bounded finite set `F` (`card F ≤ K`). -/
noncomputable def encodeMemFinset {β : Type*} (F : Finset β) (K : ℕ) (x : β) : List Bool :=
  if h : x ∈ F ∧ F.card ≤ K ∧ 0 < K then
    have ⟨_, hcard, _⟩ := h
    finIdxBits K (Fin.castLE ((Fintype.card_coe F).trans_le hcard) (Fintype.equivFin ↥F ⟨x, h.1⟩))
  else List.replicate (Nat.clog 2 K) false

@[simp] theorem length_encodeMemFinset {β : Type*} (F : Finset β) (K : ℕ) (x : β) :
    (encodeMemFinset F K x).length = Nat.clog 2 K := by
  simp [encodeMemFinset, apply_dite List.length]

theorem encodeMemFinset_inj {β : Type*} {F : Finset β} {K : ℕ} {x₁ x₂ : β}
    (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F) (hcard : F.card ≤ K)
    (heq : encodeMemFinset F K x₁ = encodeMemFinset F K x₂) : x₁ = x₂ := by
  have hK : 0 < K := (Finset.card_pos.mpr ⟨x₁, hx₁⟩).trans_le hcard
  simp only [encodeMemFinset, hx₁, hx₂, hcard, hK, and_self, ↓reduceDIte] at heq
  exact congrArg Subtype.val <|
    (Fintype.equivFin ↥F).injective (Fin.castLE_injective _ (finIdxBits_injective K heq))

open Classical in
/-- Fixed-width encoding of a function on a finite subset `S : Finset α` with codomain `β`. -/
noncomputable def encodeRestr {α β : Type*} [Fintype β] (S : Finset α) (f : α → β) :
    List Bool := encodeFintype (fun x : ↥S => f x.val)

@[simp] theorem length_encodeRestr {α β : Type*} [Fintype β] (S : Finset α) (f : α → β) :
    (encodeRestr S f).length = Nat.clog 2 (Fintype.card β ^ S.card) := by
  classical rw [encodeRestr, length_encodeFintype, Fintype.card_fun, Fintype.card_coe]

theorem length_encodeRestr_bool {α : Type*} (S : Finset α) (f : α → Bool) :
    (encodeRestr S f).length = S.card := by
  rw [length_encodeRestr, Fintype.card_bool, Nat.clog_pow _ _ Nat.one_lt_two]

theorem length_encodeRestr_fin_two_pow {α : Type*} (S : Finset α) (w : ℕ)
    (f : α → Fin (2 ^ w)) :
    (encodeRestr S f).length = w * S.card := by
  rw [length_encodeRestr, Fintype.card_fin, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two]

theorem encodeRestr_inj {α β : Type*} [Fintype β] {S₁ S₂ : Finset α} {f₁ f₂ : α → β}
    (hS : S₁ = S₂) (heq : encodeRestr S₁ f₁ = encodeRestr S₂ f₂) : ∀ x ∈ S₁, f₁ x = f₂ x := by
  classical exact (congrFun (encodeFintype_injective (α := ↥S₁ → β) (hS.symm ▸ heq)) ⟨·, ·⟩)

/-- Restricted characteristic-code injectivity: equal `encodeRestr` encodings of the indicator
functions of `A₁ ⊆ S₁` and `A₂ ⊆ S₂` over equal carrier sets `S₁ = S₂` imply `A₁ = A₂`. -/
theorem encodeRestr_subset_inj {α : Type*} {A₁ A₂ S₁ S₂ : Finset α}
    [DecidablePred (· ∈ A₁)] [DecidablePred (· ∈ A₂)]
    (hA₁ : A₁ ⊆ S₁) (hA₂ : A₂ ⊆ S₂) (hS : S₁ = S₂)
    (heq : encodeRestr S₁ (fun x => decide (x ∈ A₁)) =
      encodeRestr S₂ (fun x => decide (x ∈ A₂))) :
    A₁ = A₂ :=
  Finset.ext fun x => by grind [encodeRestr_inj hS heq x]

end Cslib.BitString
