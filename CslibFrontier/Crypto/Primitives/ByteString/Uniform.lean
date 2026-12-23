/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Foundations.Data.Finset.CardFilter

/-!
# Uniform sampling of fixed-length byte strings

An observation which is true at most once on an `n`-byte space succeeds with probability
at most `2^(-8n)` on a uniformly random string.
-/

public section

namespace Cslib.Crypto.FixedBytes
open Cslib.Probability
open scoped ENNReal

/-- `FixedBytes.toList` is injective. -/
theorem toList_injective {n : ℕ} : Function.Injective (toList (n := n)) := fun _ _ h =>
  List.ofFn_injective h

/-- There are `2^(8n)` strings of exactly `n` bytes. -/
theorem card (n : ℕ) : Fintype.card (FixedBytes n) = 2 ^ (8 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- A test accepting at most one uniform byte string has success at most `2^(-8n)`. -/
theorem uniform_test_le {n : ℕ} {win : FixedBytes n → Bool}
    (unique : {x | win x = true}.Subsingleton) :
    ((PMF.uniformOfFintype (FixedBytes n)).map win) true ≤ (2 ^ (8 * n) : ℝ≥0∞)⁻¹ := by
  simpa only [PMF.map, Function.comp_def, FixedBytes.card, Nat.cast_pow, Nat.cast_ofNat] using
    PMF.uniformOfFintype_bind_pure_apply_true_le unique

/-- Exact count of `m`-byte big-endian seeds rejected by range-rejection sampling onto `[1, n)`
(`os2ip b.toList = 0 ∨ n ≤ os2ip b.toList`): `2 ^ (8 * m) - (n - 1)` whenever `n ≤ 256 ^ m`. -/
theorem card_filter_reject_os2ip {m n : ℕ} (hle : n ≤ 256 ^ m)
    (p : FixedBytes m → Prop) [DecidablePred p]
    (hp : ∀ b : FixedBytes m, p b ↔ os2ip b.toList = 0 ∨ n ≤ os2ip b.toList) :
    (Finset.univ.filter p).card = 2 ^ (8 * m) - (n - 1) := by
  have hgood : (Finset.univ.filter fun b : FixedBytes m => ¬p b).card = n - 1 := by
    have hbij : (Finset.Ico 1 n).card =
        (Finset.univ.filter fun b : FixedBytes m => ¬p b).card := by
      refine Finset.card_bij (fun s _ => natToFixedBytesBE m s) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Ico] at hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, not_or, not_le]
        have hos : os2ip (natToFixedBytesBE m s).toList = s := by
          rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hs.2 hle)]
        rw [hos]
        exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hs.1), hs.2⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_Ico] at hs₁ hs₂
        have h1 : os2ip (natToFixedBytesBE m s₁).toList = s₁ := by
          rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hs₁.2 hle)]
        have h2 : os2ip (natToFixedBytesBE m s₂).toList = s₂ := by
          rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hs₂.2 hle)]
        rw [← h1, ← h2, heq]
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, not_or, not_le] at hb
        refine ⟨os2ip b.toList, Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb.1),
          hb.2⟩, FixedBytes.toList_injective ?_⟩
        have hblt : os2ip b.toList < 256 ^ m := by
          simpa [FixedBytes.length_toList] using os2ip_lt_pow b.toList
        apply os2ip_injective_of_length_eq
          ((FixedBytes.length_toList _).trans (FixedBytes.length_toList _).symm)
        rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hblt]
    rw [← hbij, Nat.card_Ico]
  rw [Finset.card_filter_eq_sub, Finset.card_univ, FixedBytes.card, hgood]

end Cslib.Crypto.FixedBytes
