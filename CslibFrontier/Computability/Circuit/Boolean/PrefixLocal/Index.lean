/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.CertificateAccuracy
import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Growth
import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.IndexUpper
import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Simulation

/-!
# The indexing hierarchy for deterministic prefix-local circuits

For locality order `k + 2` the optimal cost raised to the power `k + 1` is within
constant factors of the table size. This holds from exact deterministic computation
through existential verification with constant advantage over random guessing.
All input bits are supplied first. Each intermediate step, the output, and each
guess bit cost one. There is no fan-in restriction.

These are original results. The data certificate need only exist at each word.
Pairing words that differ in the addressed bit gives the average-case bound without
constructing a decision tree.

## Main results

* `index_tradeoff` separates the gate cost from the number of guesses.
* `index_lower_of_advantage` allows guesses and any fixed positive advantage.
* `index_hierarchy` gives matching bounds for exact indexing.
* `index_separation` separates adjacent orders by an arbitrarily large factor.
-/

public section

namespace Cslib.BitString.PrefixLocal

open Finset

variable {d : ℕ} {r : IndexInput d → Bool}

/-- Success at least `1/2 + 1/(2(m+1))` on a uniform table and an independent uniform
address, written by counting pairs. The parameter `m = 0` requires perfect accuracy. -/
@[expose] def IndexAdvantage (m : ℕ) (r : IndexInput d → Bool) : Prop :=
  (m + 2) * (2 ^ (2 ^ d) * 2 ^ d) ≤ (m + 1) * (2 * correctCount (Function.curry r))

/-- An exact read succeeds on every pair of table and address. -/
theorem indexAdvantage_index (d : ℕ) : IndexAdvantage 0 (index (d := d)) := by
  change 2 * _ ≤ 1 * (2 * correctCount (id : ((Fin d → Bool) → Bool) → (Fin d → Bool) → Bool))
  rw [correctCount_id, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_mul]

private theorem tableSize_le_of_advantage {q m : ℕ} (hr : IndexAdvantage m r)
    (hq : ∀ x, ∃ P : Finset (Fin d → Bool), P.card ≤ q ∧
      ∀ y, (∀ i ∈ P, y i = x i) → ∀ a, r (y, a) = r (x, a)) :
    2 ^ d ≤ (m + 1) * q := by
  have hc := two_mul_correctCount_le (r := Function.curry r) hq
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  have hh := hr.trans (Nat.mul_le_mul_left (m + 1) hc)
  rw [mul_left_comm, mul_left_comm (m + 1)] at hh
  have ht := Nat.le_of_mul_le_mul_left hh (Nat.two_pow_pos _)
  rw [Nat.succ_mul, Nat.mul_add (m + 1)] at ht
  exact Nat.le_of_add_le_add_left ht

/-- Tradeoff between guesses and deterministic gates. The gate factor is separate:
at order two, the entire bound is independent of the guess length. -/
theorem index_tradeoff (k : ℕ) :
    ∃ B : ℕ, ∀ {d g s m : ℕ} {r : IndexInput d → Bool},
      Verifies (k + 2) (indexInputs d) g s r → IndexAdvantage m r →
      2 ^ d ≤ (m + 1) * (B * (s + 1) * (1 + (d + g + (s + 1)) ^ k)) := by
  classical
  obtain ⟨B, hB⟩ := exists_prefix_certificate_bound k
  refine ⟨B, ?_⟩
  intro d g s m r hv hr
  obtain ⟨v, hv, ha⟩ := hv
  let z (a : (Fin d → Bool) × (Fin g → Bool)) (x : (Fin d → Bool) → Bool) := ((x, a.1), a.2)
  let addr (i : Fin d) : IndexInput d × (Fin g → Bool) → Bool := fun ⟨⟨_, a⟩, _⟩ => a i
  let guess := fun (i : Fin g) (x : IndexInput d × (Fin g → Bool)) => x.2 i
  let F := univ.image addr ∪ univ.image guess
  have hF : F.card ≤ d + g := by
    simpa using (card_union_le (univ.image addr) (univ.image guess)).trans
      (Nat.add_le_add card_image_le card_image_le)
  have hc := hB z F (S := (fun w (x : IndexInput d × (Fin g → Bool)) => w x.1) ''
      indexInputs d ∪ Set.range guess) (by
        rintro ⟨w, hw⟩
        rcases hw with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩
        · rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact .inl ⟨i, fun _ _ => rfl⟩
          exact .inr (mem_union_left _ (mem_image_of_mem addr (mem_univ i)))
        exact .inr (mem_union_right _ (mem_image_of_mem guess (mem_univ i)))) (by
        intro w hw a y x
        rcases mem_union.mp hw with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.mp h <;> rfl) hv
  apply tableSize_le_of_advantage hr
  intro x
  obtain ⟨P, hP, hp⟩ := hc x
  refine ⟨P, hP.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right hF _) _) _)), fun y hy a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [ha, ha]
  exact exists_congr fun b => iff_of_eq (congrArg (· = true) (hp y hy (a, b)))

/-- At fixed advantage, even a verifier making an existential choice of `g` bits
must pay order `(2^d)^(1/(k+1))` in guesses and gates together. -/
theorem index_lower_of_advantage (k m : ℕ) :
    ∃ C : ℕ, ∀ {d g s : ℕ} {r : IndexInput d → Bool},
      Verifies (k + 2) (indexInputs d) g s r → IndexAdvantage m r →
      2 ^ d ≤ C * (g + s + 1) ^ (k + 1) := by
  obtain ⟨B, hB⟩ := index_tradeoff k
  obtain ⟨C, hC⟩ := exists_power_bound k ((m + 1) * B)
  refine ⟨C, ?_⟩
  intro d g s r hv hr
  apply hC
  have h := hB hv hr
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_assoc d, ← Nat.add_assoc g] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by lia)))

/-- For all address lengths the cost to index a table is `Θ((2^d)^(1/(k+1)))` at
order `k+2`. The upper bound uses no guesses. The lower bound even charges a verifier
only one unit per guess bit. Use `Computes.verifies` with zero guesses for the
deterministic lower bound. -/
theorem index_hierarchy (k : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ,
      (∃ s : ℕ, Computes (k + 2) (indexInputs d) s index ∧ (s + 1) ^ (k + 1) ≤ C * 2 ^ d) ∧
      ∀ {g s : ℕ}, Verifies (k + 2) (indexInputs d) g s index →
        2 ^ d ≤ C * (g + s + 1) ^ (k + 1) := by
  obtain ⟨A, ha⟩ := index_upper k
  obtain ⟨B, hb⟩ := index_lower_of_advantage k 0
  refine ⟨max (A ^ (k + 1) * 2 ^ k) B, fun d => ?_⟩
  obtain ⟨s, hs, h⟩ := ha d
  exact ⟨⟨s, hs, (pow_le_of_chunk_bound h).trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩,
    fun hv => (hb hv (indexAdvantage_index d)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

/-- One extra order beats any fixed factor `L` for all sufficiently long addresses,
even comparing an exact deterministic circuit with an existential verifier that needs
only the advantage specified by `m`. -/
theorem index_separation (k m L : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ t : ℕ, Computes (k + 3) (indexInputs d) t index ∧
      ∀ {g s : ℕ} {r : IndexInput d → Bool}, Verifies (k + 2) (indexInputs d) g s r →
        IndexAdvantage m r → L * (t + 1) < g + s + 1 := by
  obtain ⟨A, ha⟩ := index_hierarchy (k + 1)
  obtain ⟨B, hb⟩ := index_lower_of_advantage k m
  let M := B * L ^ (k + 1)
  refine ⟨M * (M * A) ^ (k + 1), fun d hd => ?_⟩
  obtain ⟨t, ht, hu⟩ := (ha d).1
  refine ⟨t, ht, ?_⟩
  intro g s r hv hr
  by_contra! h
  have hi : 2 ^ d ≤ M * (t + 1) ^ (k + 1) := by
    have h' := (hb hv hr).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h (k + 1)))
    rwa [mul_pow, ← mul_assoc] at h'
  have hsmall : t + 1 ≤ M * A := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    calc
      2 ^ d * (t + 1) ≤ M * (t + 1) ^ (k + 1) * (t + 1) := Nat.mul_le_mul_right _ hi
      _ = M * (t + 1) ^ (k + 2) := by rw [mul_assoc, ← pow_succ]
      _ ≤ M * (A * 2 ^ d) := Nat.mul_le_mul_left _ hu
      _ = 2 ^ d * (M * A) := by rw [← mul_assoc, mul_comm]
  have hle := hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _))
  exact Nat.lt_two_pow_self.not_ge (hle.trans hd)

end Cslib.BitString.PrefixLocal
