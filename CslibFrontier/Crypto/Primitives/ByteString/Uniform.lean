/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.PMF.UniformPoint -- shake: keep
import CslibFrontier.Foundations.Data.Finset.CardFilter

/-!
# Uniform sampling of fixed-length byte strings

Provides computable uniform samplers (`Cslib.Crypto.FixedBytes.sample`,
`Cslib.Crypto.FixedBytes.sampleList`) over `FixedBytes n` via `OracleComp.replicateFin` and
`ProbComp.unifFin 255`, exact cardinality and rejection-sampling counts, and the observation bound
that a test true at most once on an `n`-byte space succeeds with probability at most `2^(-8n)`.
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

/-- Computable uniform sampler for fixed-length byte arrays `FixedBytes n`, built via
`OracleComp.replicateFin` over `ProbComp.unifFin 255`. -/
@[expose] def sample (n : ℕ) : ProbComp (FixedBytes n) :=
  OracleComp.replicateFin n (ProbComp.unifFin 255)

/-- Computable uniform sampler for `n`-byte lists. -/
@[expose] def sampleList (n : ℕ) : ProbComp (List Byte) :=
  toList <$> sample n

/-- `sample n` denotes the exact uniform distribution on `FixedBytes n`. -/
theorem eval_sample (n : ℕ) :
    ProbComp.eval (sample n) = PMF.uniformOfFintype (FixedBytes n) := by
  simp only [sample, ProbComp.eval_replicateFin, ProbComp.eval_unifFin, PMF.pi_uniformOfFintype]

/-- `sampleList n` denotes `FixedBytes.toList` mapped over uniform `FixedBytes n`. -/
theorem eval_sampleList (n : ℕ) :
    ProbComp.eval (sampleList n) = (PMF.uniformOfFintype (FixedBytes n)).map toList := by
  rw [sampleList, ProbComp.eval_map, eval_sample]

/-- A byte list lies in the support of `FixedBytes.sampleList n` iff it has length `n`. -/
theorem mem_support_sampleList_iff {n : ℕ} {bs : List Byte} :
    bs ∈ (ProbComp.eval (sampleList n)).support ↔ bs.length = n := by
  simp only [eval_sampleList, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact length_toList b
  · intro hlen
    refine ⟨ofListExact bs hlen, ?_, toList_ofListExact bs hlen⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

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
