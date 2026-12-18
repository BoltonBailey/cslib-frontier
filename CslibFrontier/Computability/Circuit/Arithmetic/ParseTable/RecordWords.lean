/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordCount

/-!
# Canonical binary guesses for ordered parse records

For the preorder records in the coefficient count of [OpenAI2026HamiltonianPermanent,
Section 16], we choose six fixed-width words per node. The leaf tag implies degree one
and the last three words are zero. We count pairs of assignments and binary records
for arbitrary finite wiring. The clocked verifier is a later step.

## Main results

* `RecordWords.accepts_iff_encoded` characterizes accepted certificates.
* `RecordWords.coeff_eq_card_bit_records` counts them by the wiring coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

section

variable {A Q : Type*} [Fintype A] [Fintype Q] {n : ℕ}

/-- The checked preorder records for a family of signed processor inputs. -/
noncomputable abbrev wiringRecords (s : ℕ) (word : A → Q → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :=
  checkedRecords (fun a i => parseExponent (word a i)) ν

/-- A wiring coefficient counts the checked records for its exponent. -/
theorem coeff_wiringPolynomial (s : ℕ) (word : A → Q → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s word).coeff ν = ((wiringRecords s word ν).card : ℤ) :=
  coeff_contraction_eq_card_records _ _

end

namespace RecordWords

variable {m s n : ℕ}

/-- Word layout for a leaf or an ordered split. Leaf records use zero in the final three cells. -/
@[expose] def encode : Param m s n → Fin 6 → ℕ
  | .inl (g, i) => ![0, g.val, i.val, 0, 0, 0]
  | .inr (g, d, e, l, r) => ![1, g.val, d.val, e.val, l.val, r.val]

/-- Decode the six words, rejecting malformed tags, padding or out-of-range indices. -/
@[expose] def decode (m s n : ℕ) (z : Fin 6 → ℕ) : Option (Param m s n) :=
  if hg : z 1 < s + 1 then
    if z 0 = 0 then
      if hi : z 2 < m ∧ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 then
        some (.inl (⟨z 1, hg⟩, ⟨z 2, hi.1⟩))
      else none
    else if hb : z 0 = 1 ∧ z 2 < n + 1 ∧ z 3 < n + 1 ∧ z 4 < s + 1 ∧ z 5 < s + 1 then
      let ⟨_, hd, he, hl, hr⟩ := hb
      some (.inr (⟨z 1, hg⟩, ⟨z 2, hd⟩, ⟨z 3, he⟩, ⟨z 4, hl⟩, ⟨z 5, hr⟩))
    else none
  else none

@[simp] theorem decode_encode (a : Param m s n) : decode m s n (encode a) = some a := by
  rcases a with ⟨g, i⟩ | ⟨g, d, e, l, r⟩
  · simp [decode, encode, g.isLt]
  · simp [decode, encode, g.isLt, d.isLt, e.isLt, l.isLt, r.isLt]

theorem encode_of_decode {z : Fin 6 → ℕ} {a : Param m s n} (h : decode m s n z = some a) :
    encode a = z := by
  unfold decode at h
  split at h <;> try contradiction
  split at h
  · split at h <;> try contradiction
    cases h
    rename_i htag hi
    obtain ⟨_, h3, h4, h5⟩ := hi
    funext j
    fin_cases j <;> simp_all [encode]
  · split at h <;> try contradiction
    cases h
    rename_i hb
    funext j
    fin_cases j <;> simp_all [encode]

private theorem encode_lt_width (w : ℕ) (hm : m ≤ 2 ^ w) (hs : s < 2 ^ w)
    (hn : n < 2 ^ w) (hw : 1 < 2 ^ w) (a : Param m s n) (j : Fin 6) :
    encode a j < 2 ^ w := by
  rcases a with ⟨g, i⟩ | ⟨g, d, e, l, r⟩
  · have := g.isLt
    have := i.isLt
    fin_cases j <;> dsimp [encode] <;> omega
  · have := g.isLt
    have := d.isLt
    have := e.isLt
    have := l.isLt
    have := r.isLt
    fin_cases j <;> dsimp [encode] <;> omega

/-- Every parameter record is represented by exactly one tuple of six fixed-width guesses. -/
private def bitsEquiv (w : ℕ) (hm : m ≤ 2 ^ w) (hs : s < 2 ^ w) (hn : n < 2 ^ w) (hw : 1 < 2 ^ w) :
    Param m s n ≃ {z : Fin 6 → BitString w //
      (decode m s n (fun j => (BitString.equivFin w (z j)).val)).isSome} where
  toFun a := ⟨fun j => (BitString.equivFin w).symm
      ⟨encode a j, encode_lt_width w hm hs hn hw a j⟩, by simp⟩
  invFun z := (decode m s n (fun j => (BitString.equivFin w (z.val j)).val)).get z.property
  left_inv a := by simp
  right_inv z := by
    apply Subtype.ext
    funext j
    apply (BitString.equivFin w).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact congrFun (encode_of_decode (Option.some_get _).symm) j

/-- The six-word bit decoder supplies its represented parse record. -/
private theorem decode_bitsEquiv (w : ℕ) (hm : m ≤ 2 ^ w) (hs : s < 2 ^ w) (hn : n < 2 ^ w)
    (hw : 1 < 2 ^ w) (a : Param m s n) :
    decode m s n (fun j => (BitString.equivFin w ((bitsEquiv w hm hs hn hw a).val j)).val) =
      some a := by simp [bitsEquiv]

/-- Decode the six bit strings of one record using the common machine word width. -/
private def decodeBits (m s n w : ℕ) (z : Fin 6 → BitString w) : Option (Param m s n) :=
  decode m s n fun j => (BitString.equivFin w (z j)).val

private def placeholder (m s n : ℕ) : Param m s n := .inr (0, 0, 0, 0, 0)

variable {A P : Type*} [Fintype A] [Fintype P]

/-- The binary certificate of one wiring assignment and one stream of literal records per
processor. Decoding must succeed at every position before the shared histogram is accepted. -/
def Accepts (s w : ℕ) (word : A → P → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (z : A × (P → Fin (2 * n - 1) → Fin 6 → BitString w)) : Prop :=
  (∀ i j, (decodeBits (n * 2) s n w (z.2 i j)).isSome) ∧
    (z.1, fun i j => (decodeBits _ s n w (z.2 i j)).getD (placeholder _ _ _)) ∈
      checkedRecords (fun a p => parseExponent (word a p)) ν

/-- Admission of raw bit records supplies a decoded array satisfying all three wiring checks.
Conversely any such array accounts for the original bit certificate. -/
theorem accepts_iff_encoded (w : ℕ) (word : A → P → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ)
    (z : A × (P → Fin (2 * n - 1) → Fin 6 → BitString w)) :
    Accepts s w word ν z ↔ ∃ rows : P → Fin (2 * n - 1) → Param (n * 2) s n,
      (∀ i j, encode (rows i j) = fun f => (BitString.equivFin w (z.2 i j f)).val) ∧
        (z.1, rows) ∈ checkedRecords (fun a p => parseExponent (word a p)) ν := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨_, fun i j => encode_of_decode ?_, h⟩
    change decodeBits _ s n w (z.2 i j) = some ((decodeBits _ s n w (z.2 i j)).getD _)
    rw [← Option.get_eq_getD _ (h := hd i j)]
    exact (Option.some_get _).symm
  · rintro ⟨rows, hrow, hmem⟩
    have hd (i j) : decodeBits _ s n w (z.2 i j) = some (rows i j) := by
      change decode _ s n _ = _
      rw [← hrow i j, decode_encode]
    exact ⟨fun i j => by simp [hd], by simpa only [hd, Option.getD_some] using hmem⟩

/-- The accepted bit-level histories are in bijection with the checked ordered trees in
the coefficient formula. In particular unused fields introduce no extra paths. -/
noncomputable def wiringEquiv (w : ℕ) (hm : n * 2 ≤ 2 ^ w) (hs : s < 2 ^ w)
    (word : A → P → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :
    ↥(checkedRecords (fun a p => parseExponent (word a p)) ν) ≃ {z // Accepts s w word ν z} :=
  let hn : n < 2 ^ w := by omega
  let hw (j : Fin (2 * n - 1)) : 1 < 2 ^ w := by have := j.isLt; omega
  let E (j : Fin (2 * n - 1)) := bitsEquiv w hm hs hn (hw j)
  have hd (j) (a : Param (n * 2) s n) : decodeBits _ s n w (E j a).val = some a :=
    decode_bitsEquiv w hm hs hn (hw j) a
  { toFun := fun a => ⟨(a.val.1, fun i j => (E j (a.val.2 i j)).val),
      fun i j => (E j _).property, by simpa only [hd, Option.getD_some] using a.property⟩
    invFun := fun z => ⟨(z.val.1, fun i j => (decodeBits _ s n w (z.val.2 i j)).getD
      (placeholder _ _ _)), z.property.2⟩
    left_inv := by
      intro a
      apply Subtype.ext
      ext i j
      · rfl
      · simp [hd]
    right_inv := by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · rfl
      funext i j
      let b : {v : Fin 6 → BitString w // (decodeBits (n * 2) s n w v).isSome} :=
        ⟨z.val.2 i j, z.property.1 i j⟩
      have he := congrArg Subtype.val ((E j).apply_symm_apply b)
      change (E j ((decodeBits _ s n w b.val).getD _)).val = b.val
      rw [← Option.get_eq_getD _ (h := b.property)]
      exact he }

/-- The coefficient counts assignment and bit-record pairs. The assignment type is
arbitrary and includes every choice contributing to the wiring. -/
theorem coeff_eq_card_bit_records (w : ℕ) (hm : n * 2 ≤ 2 ^ w) (hs : s < 2 ^ w)
    (word : A → P → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s word).coeff ν = (Nat.card {z // Accepts s w word ν z} : ℤ) := by
  rw [coeff_wiringPolynomial, ← Nat.card_congr (wiringEquiv w hm hs word ν)]
  simp

end RecordWords

end Cslib.Circuits.Arithmetic.ParseTable
