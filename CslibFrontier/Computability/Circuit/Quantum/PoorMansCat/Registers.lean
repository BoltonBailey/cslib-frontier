/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Binary register encoding and support combinatorics for shallow `p`-cat protocols

This module provides little-endian binary encoding of `Fin p` registers inside `Nat.clog 2 p`
qubits, multi-register wire embeddings (`Cslib.Quantum.regEmb`), multi-register encoding/decoding
round-trips (`Cslib.Quantum.encodeRegs`, `Cslib.Quantum.decodeRegs`), monochromatic pigeonhole
extraction (`Cslib.Quantum.exists_monochromatic_subset`), and subset-supported bit-string helpers
(`Cslib.Quantum.supportedOn`, `Cslib.Quantum.supportedInputs`, `Cslib.Quantum.embedSupport`).

## Main definitions

* `Cslib.Quantum.bitsToNat`, `Cslib.Quantum.natToBits`: little-endian `b`-bit binary codecs.
* `Cslib.Quantum.regEmb`, `Cslib.Quantum.decodeRegs`, `Cslib.Quantum.encodeRegs`: multi-register
  qubit embeddings and register-wise binary codecs.
* `Cslib.Quantum.supportedOn`, `Cslib.Quantum.supportedInputs`, `Cslib.Quantum.embedSupport`:
  bit strings supported on a coordinate subset `I : Finset (Fin n)`.

## Main results

* `Cslib.Quantum.natToBits_bitsToNat`, `Cslib.Quantum.bitsToNat_natToBits`,
  `Cslib.Quantum.decodeRegs_encodeRegs`, `Cslib.Quantum.encodeRegs_decodeRegs`: exact register
  round-trip identities.
* `Cslib.Quantum.exists_monochromatic_subset`: pigeonhole bound extracting a monochromatic subset
  of size `≥ n / |α|`.
* `Cslib.Quantum.weight_embedSupport`, `Cslib.Quantum.parity_embedSupport`,
  `Cslib.Quantum.card_supportedInputs`: weight, parity, and cardinality of subset-supported inputs.
-/

public section

namespace Cslib.Quantum

open Finset Cslib.BitString

/-! ### Binary register encoding for `Fin p` -/

theorem one_le_clog_two {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.clog 2 p := by
  have h := Nat.le_pow_clog (by omega : 1 < 2) p
  by_contra hlt
  have h0 : Nat.clog 2 p = 0 := by omega
  rw [h0, pow_zero] at h
  omega

theorem clog_two_two : Nat.clog 2 2 = 1 := by
  decide

/-- Interpret a `b`-bit string in little-endian binary as a natural number `< 2 ^ b`. -/
@[expose] def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ t : Fin b, if v t then 2 ^ t.val else 0

/-- Little-endian `b`-bit binary encoding of a natural number `x`. -/
@[expose] def natToBits (b x : ℕ) : Fin b → Bool :=
  fun t => x.testBit t.val

private theorem bitsToNat_eq_equivFin {b : ℕ} (v : Fin b → Bool) :
    bitsToNat v = (BitString.equivFin b v : ℕ) := by
  rw [bitsToNat, BitString.val_equivFin_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases v t <;> simp

theorem bitsToNat_zero (b : ℕ) : bitsToNat (fun _ : Fin b => false) = 0 := by
  simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, sum_const_zero]

theorem bitsToNat_lt {b : ℕ} (v : Fin b → Bool) : bitsToNat v < 2 ^ b := by
  rw [bitsToNat_eq_equivFin]
  exact (BitString.equivFin b v).isLt

theorem natToBits_bitsToNat {b : ℕ} (v : Fin b → Bool) : natToBits b (bitsToNat v) = v := by
  funext t
  rw [natToBits, bitsToNat_eq_equivFin, BitString.testBit_equivFin]

theorem bitsToNat_natToBits {b x : ℕ} (hx : x < 2 ^ b) : bitsToNat (natToBits b x) = x := by
  have h : natToBits b x = (BitString.equivFin b).symm ⟨x, hx⟩ := by
    funext t
    rw [natToBits, BitString.equivFin_symm_apply]
  rw [bitsToNat_eq_equivFin, h, Equiv.apply_symm_apply]

theorem bitsToNat_eq_iff {b : ℕ} {v₁ v₂ : Fin b → Bool} :
    bitsToNat v₁ = bitsToNat v₂ ↔ v₁ = v₂ :=
  ⟨fun h => by rw [← natToBits_bitsToNat v₁, h, natToBits_bitsToNat], fun h => h ▸ rfl⟩

/-- Embedding of the `i`-th `b`-qubit register inside `k * b` qubits. -/
@[expose] def regEmb (k b : ℕ) (i : Fin k) : Fin b ↪ Fin (k * b) where
  toFun t := ⟨i.val * b + t.val, by
    have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
    rw [Nat.add_one_mul] at h1
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem regEmb_apply_val (k b : ℕ) (i : Fin k) (t : Fin b) :
    (regEmb k b i t).val = i.val * b + t.val :=
  rfl

theorem regEmb_disjoint {k b : ℕ} {i j : Fin k} (hij : i ≠ j) (t₁ t₂ : Fin b) :
    regEmb k b i t₁ ≠ regEmb k b j t₂ := by
  intro h
  have hv : i.val * b + t₁.val = j.val * b + t₂.val := congrArg Fin.val h
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle := Nat.mul_le_mul_right b hlt
    rw [Nat.add_one_mul] at hle
    omega
  · have hle := Nat.mul_le_mul_right b hgt
    rw [Nat.add_one_mul] at hle
    omega

/-- Decode the `i`-th `b`-qubit register of a `(k * b)`-bit string into a natural number
`< 2 ^ b`. -/
@[expose] def decodeRegs {k b : ℕ} (z : Fin (k * b) → Bool) (i : Fin k) : ℕ :=
  bitsToNat (z ∘ regEmb k b i)

/-- Encode `k` natural numbers into `k` consecutive `b`-qubit registers. -/
@[expose] def encodeRegs (k b : ℕ) (a : Fin k → ℕ) : Fin (k * b) → Bool :=
  fun q =>
    (a ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩).testBit (q.val % b)

theorem encodeRegs_comp_regEmb (k b : ℕ) (a : Fin k → ℕ) (i : Fin k) :
    encodeRegs k b a ∘ regEmb k b i = natToBits b (a i) := by
  funext t
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  simp only [Function.comp_apply, encodeRegs, regEmb_apply_val, natToBits]
  have hdiv : (i.val * b + t.val) / b = i.val := by
    rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, add_zero]
  have hmod : (i.val * b + t.val) % b = t.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  rw [show (⟨(i.val * b + t.val) / b, _⟩ : Fin k) = i from Fin.ext hdiv, hmod]

theorem decodeRegs_encodeRegs {k b : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ b) (i : Fin k) :
    decodeRegs (encodeRegs k b a) i = a i := by
  rw [decodeRegs, encodeRegs_comp_regEmb, bitsToNat_natToBits (ha i)]

theorem encodeRegs_decodeRegs {k b : ℕ} (z : Fin (k * b) → Bool) :
    encodeRegs k b (decodeRegs z) = z := by
  funext q
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    Nat.not_lt_zero q.val (Nat.lt_of_lt_of_eq q.isLt (by rw [h, mul_zero]))
  let i : Fin k := ⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩
  let t : Fin b := ⟨q.val % b, Nat.mod_lt _ hb⟩
  have hq : q = regEmb k b i t := Fin.ext (by
    simp only [regEmb_apply_val, i, t, mul_comm _ b, Nat.div_add_mod])
  rw [hq]
  change (encodeRegs k b (decodeRegs z) ∘ regEmb k b i) t = (z ∘ regEmb k b i) t
  rw [encodeRegs_comp_regEmb, decodeRegs, natToBits_bitsToNat]

theorem encodeRegs_eq_iff {k b : ℕ} {a₁ a₂ : Fin k → ℕ}
    (h₁ : ∀ i, a₁ i < 2 ^ b) (h₂ : ∀ i, a₂ i < 2 ^ b) :
    encodeRegs k b a₁ = encodeRegs k b a₂ ↔ a₁ = a₂ :=
  ⟨fun h => funext fun i => by
      rw [← decodeRegs_encodeRegs a₁ h₁ i, h, decodeRegs_encodeRegs a₂ h₂ i],
    fun h => h ▸ rfl⟩

/-! ### Pigeonhole extraction and subset-supported bit strings -/

/-- Monochromatic pigeonhole principle: for any map `f : Fin n → α` into a nonempty finite type,
some fiber has cardinality at least `n / |α|`. -/
theorem exists_monochromatic_subset {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ}
    (f : Fin n → α) :
    ∃ c : α, n ≤ Fintype.card α * (Finset.univ.filter fun i => f i = c).card := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (Finset.univ : Finset α)
    (fun a => (Finset.univ.filter fun i => f i = a).card) Finset.univ_nonempty
  refine ⟨c, ?_⟩
  calc n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ = ∑ a : α, (Finset.univ.filter fun i => f i = a).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _a : α, (Finset.univ.filter fun i => f i = c).card :=
        Finset.sum_le_sum fun a _ => hc a (Finset.mem_univ a)
    _ = Fintype.card α * (Finset.univ.filter fun i => f i = c).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A bit string `x : BitString n` is supported on `I : Finset (Fin n)` if every `true` bit lies
in `I`. -/
@[expose] def supportedOn {n : ℕ} (I : Finset (Fin n)) (x : BitString n) : Prop :=
  ∀ i : Fin n, x i = true → i ∈ I

instance {n : ℕ} (I : Finset (Fin n)) (x : BitString n) : Decidable (supportedOn I x) :=
  inferInstanceAs (Decidable (∀ i : Fin n, x i = true → i ∈ I))

/-- All `n`-bit strings supported on `I : Finset (Fin n)`. -/
@[expose] def supportedInputs {n : ℕ} (I : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter (supportedOn I)

/-- Embed an `I.card`-bit string onto coordinates `I` via `e : Fin I.card ≃ I`, setting bits
outside `I` to `false`. -/
@[expose] def embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : BitString n :=
  fun i => if h : i ∈ I then w (e.symm ⟨i, h⟩) else false

theorem supportedOn_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : supportedOn I (embedSupport I e w) := by
  intro i hi
  by_contra hnot
  simp only [embedSupport, dite_eq_right hnot, Bool.false_eq_true] at hi

theorem weight_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : BitString.weight (embedSupport I e w) = BitString.weight w := by
  simp only [BitString.weight_eq_sum_toNat, embedSupport]
  rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
      simp only [dite_eq_right hi, Bool.toNat_false],
    ← Finset.sum_attach I]
  refine Finset.sum_bij (fun a _ => e.symm a) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun j _ => ⟨e j, Finset.mem_attach I (e j), e.symm_apply_apply j⟩) fun a _ => ?_
  simp only [dite_eq_left a.property]

theorem parity_embedSupport {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (w : BitString I.card) : Cslib.parity n (embedSupport I e w) = Cslib.parity I.card w := by
  change decide (BitString.weight (embedSupport I e w) % 2 = 1) =
    decide (BitString.weight w % 2 = 1)
  rw [weight_embedSupport]

/-- There are `2 ^ I.card` bit strings of length `n` supported on `I`. -/
theorem card_supportedInputs {n : ℕ} (I : Finset (Fin n)) :
    (supportedInputs I).card = 2 ^ I.card := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hcard : (Finset.univ : Finset (BitString I.card)).card = 2 ^ I.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_nbij' (fun x j => x (e j).val) (embedSupport I e)
    (fun _ _ => Finset.mem_univ _)
    (fun w _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, supportedOn_embedSupport I e w⟩)
    (fun x hx => funext fun i => ?_) (fun w _ => funext fun j => ?_)
  · by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd ((Finset.mem_filter.1 hx).2 i hxi) hi
  · simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

end Cslib.Quantum
