/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.Combinators
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size

/-!
# Streaming folds over binary indices

`IndexFold.run` calls a body at indices `0, …, n - 1`, retaining only its binary index and
accumulator. `List.range` occurs only in the correctness specification. The native certificate
uses the existing binary-counted iterator, not a unary clock or a materialized range.

This is an enumeration building block for the local-assignment and measurement loops of
[OpenAI2026ETH], Lemma 3.2 and Proposition 3.4 (pp. 22–26). Alongside the raw binary-indexed
iteration `IndexFold.run` and its resource bounds (`computableInO`, `certificate_bounds`,
`certificate_factorTimePolySpace`, `exists_computableInO`, `computableInO_snd_indexFold`, and
`computableInO_snd_indexFold_polyOverhead`), this module lifts
the shared decoded-index / parameter-retaining fold compiler (`run_proj_eq_of_step`,
`run_acc_eq_foldl_range`, `run_acc_eq_foldl_map`, `run_acc_eq_sum_range`, `length_run_le_of_proj`,
`computableInO_decoded`, and `Cslib.GenericRAM.polyEnvelope`) consumed by `BooleanFold`,
`MeasurementFold`, `SubsetPairFold`, `BooleanSearch`, and `HeavyBranchFold`. A callback may retain
captured inputs in its accumulator; its certificate must cover the full index/accumulator encoding.
Arbitrary callbacks need not have small outputs: the reachable-prefix size bound is an explicit
hypothesis of every resource bound below, paired with the workspace predicate `HasPolySpace` and
`exists_cert_of_polySpace` on `NativeCertificate`. No polynomial-time claim is made for an
exponentially long whole loop.
-/

@[expose] public section

namespace Cslib.GenericRAM.IndexFold

open Turing.MultiTapeTM

variable {β α : Type}

/-- Advance the binary index after applying the body to the old index and accumulator. -/
def step (body : ℕ × β → β) (p : ℕ × β) : ℕ × β :=
  (p.1 + 1, body p)

/-- A streaming prefix, including its next index. No list of visited indices is constructed. -/
def run (body : ℕ × β → β) (n : ℕ) (initial : β) : ℕ × β :=
  (step body)^[n] (0, initial)

/-- The empty prefix invokes no callback. -/
@[simp] theorem run_zero (body : ℕ × β → β) (initial : β) :
    run body 0 initial = (0, initial) := rfl

/-- A prefix is extended by exactly one callback at the current index. -/
theorem run_succ (body : ℕ × β → β) (n : ℕ) (initial : β) :
    run body (n + 1) initial = step body (run body n initial) := by
  exact Function.iterate_succ_apply' _ _ _

/-- Every prefix has the expected next index, including the final prefix. -/
@[simp] theorem run_index (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (run body n initial).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run_succ, step, ih]

/-- The accumulator agrees with the ordered range fold. The list is specification-only. -/
theorem run_accumulator (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (run body n initial).2 =
      (List.range n).foldl (fun acc i => body (i, acc)) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : run body n initial =
        (n, (List.range n).foldl (fun acc i => body (i, acc)) initial) :=
      Prod.ext (run_index body n initial) ih
    simp only [run_succ, step, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [hp]

/-- The exact ordered state of every prefix. In particular, no index is skipped or repeated. -/
theorem run_eq (body : ℕ × β → β) (n : ℕ) (initial : β) :
    run body n initial =
      (n, (List.range n).foldl (fun acc i => body (i, acc)) initial) := by
  exact Prod.ext (run_index _ _ _) (run_accumulator _ _ _)

/-- If `body` preserves a projection `proj : β → π` at every step, then `proj` is invariant across
every prefix of `IndexFold.run`. -/
theorem run_proj_eq_of_step {π : Type} (body : ℕ × β → β) (proj : β → π)
    (hstep : ∀ p : ℕ × β, proj (body p) = proj p.2) (n : ℕ) (initial : β) :
    proj (run body n initial).2 = proj initial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, step, hstep, ih]

/-- If `body` preserves a projection `proj : β → π` and updates an accumulator view `acc : β → γ`
by `f (acc s) i` whenever `proj s = proj initial`, then `acc` after `n` steps agrees with the
ordered range fold `(List.range n).foldl f (acc initial)`. -/
theorem run_acc_eq_foldl_range {π γ : Type} (body : ℕ × β → β)
    (proj : β → π) (acc : β → γ) (f : γ → ℕ → γ) (initial : β)
    (hproj : ∀ p : ℕ × β, proj (body p) = proj p.2)
    (hacc : ∀ i s, proj s = proj initial → acc (body (i, s)) = f (acc s) i)
    (n : ℕ) :
    acc (run body n initial).2 = (List.range n).foldl f (acc initial) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, step, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    conv_lhs => rw [← Prod.mk.eta (p := run body n initial), run_index]
    exact hacc n (run body n initial).2 (run_proj_eq_of_step body proj hproj n initial)

/-- Decoded-index range fold: when `body` preserves `proj : β → π` and updates `acc : β → γ` via
`g (acc s) (decode i)`, the accumulator after `n` steps equals
`((List.range n).map decode).foldl g (acc initial)`. -/
theorem run_acc_eq_foldl_map {π γ ε : Type} (body : ℕ × β → β)
    (proj : β → π) (acc : β → γ) (decode : ℕ → ε) (g : γ → ε → γ) (initial : β)
    (hproj : ∀ p : ℕ × β, proj (body p) = proj p.2)
    (hacc : ∀ i s, proj s = proj initial → acc (body (i, s)) = g (acc s) (decode i))
    (n : ℕ) :
    acc (run body n initial).2 = ((List.range n).map decode).foldl g (acc initial) := by
  rw [List.foldl_map]
  exact run_acc_eq_foldl_range body proj acc (fun a i => g a (decode i)) initial hproj hacc n

/-- Additive specialization of `run_acc_eq_foldl_range`: when `body` preserves `proj` and adds
`term i` into an associative unital accumulator `acc` initialized at `0`, `acc` after `n` steps
equals `((List.range n).map term).sum`. -/
theorem run_acc_eq_sum_range {π M : Type} [Zero M] [Add M]
    [Std.Associative (· + · : M → M → M)] [Std.LawfulIdentity (· + · : M → M → M) 0]
    (body : ℕ × β → β) (proj : β → π) (acc : β → M) (term : ℕ → M) (initial : β)
    (hinit : acc initial = 0)
    (hproj : ∀ p : ℕ × β, proj (body p) = proj p.2)
    (hacc : ∀ i s, proj s = proj initial → acc (body (i, s)) = acc s + term i) (n : ℕ) :
    acc (run body n initial).2 = ((List.range n).map term).sum := by
  rw [run_acc_eq_foldl_range body proj acc (fun a i => a + term i) initial hproj hacc n, hinit,
    ← List.foldl_map, ← List.sum_eq_foldl]

variable {encB : β ↪ List Bool}

/-- The binary index adds only its encoded length to the live accumulator. -/
theorem length_run (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (encProd encNat encB (run body n initial)).length =
      2 * (encNat n).length + 1 + (encB (run body n initial).2).length := by
  rw [length_encProd, run_index]

/-- A common prefix accumulator bound gives a common full-state bound, without multiplying
workspace by the number of visited indices. -/
theorem length_run_le (body : ℕ × β → β) {n j B : ℕ} (initial : β)
    (hj : j ≤ n) (hB : (encB (run body j initial).2).length ≤ B) :
    (encProd encNat encB (run body j initial)).length ≤
      2 * (encNat n).length + 1 + B := by
  rw [length_run]
  have : (encNat j).length ≤ (encNat n).length := by
    simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
  omega

/-- When `encB` frames an invariant projection `proj` before an accumulator view `acc`, a prefix
bound `B` on `(encG (acc ...)).length` lifts directly to a full-state bound on
`encProd encNat encB (run body j initial)`. -/
theorem length_run_le_of_proj {π γ : Type} {encP : π ↪ List Bool} {encG : γ ↪ List Bool}
    (body : ℕ × β → β) (proj : β → π) (acc : β → γ)
    (hproj : ∀ p : ℕ × β, proj (body p) = proj p.2)
    (hlen : ∀ s, (encB s).length = 2 * (encP (proj s)).length + 1 + (encG (acc s)).length)
    {n j B : ℕ} (initial : β) (hj : j ≤ n)
    (hB : (encG (acc (run body j initial).2)).length ≤ B) :
    (encProd encNat encB (run body j initial)).length ≤
      2 * (encNat n).length + 2 * (encP (proj initial)).length + 2 + B := by
  have hst : (encB (run body j initial).2).length ≤ 2 * (encP (proj initial)).length + 1 + B := by
    rw [hlen, run_proj_eq_of_step body proj hproj]; omega
  exact (length_run_le body initial hj hst).trans (by omega)

/-- The native round is constructed from the existing binary successor and the actual callback
certificate. Its input contains both the complete binary index and the complete accumulator. -/
def roundCertificate {body : ℕ × β → β}
    (cb : NativeCertificate body (encProd encNat encB) encB) :
    NativeCertificate (step body) (encProd encNat encB) (encProd encNat encB) where
  time p := (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + cb.time p
  space p := (encProd encNat encB p).length + ((encNat p.1).length + 1) + cb.space p
  computes :=
    (ComputableInOWithOutput.natSucc.comp (ComputableInOWithOutput.fst encNat encB)).prod
    cb.computes

/-- A polynomial callback gives a polynomial round: advancing the binary index costs a polynomial
in its length. -/
theorem roundCertificate_isPolynomial {body : ℕ × β → β}
    (cb : NativeCertificate body (encProd encNat encB) encB) (hcb : cb.IsPolynomial) :
    (roundCertificate cb).IsPolynomial :=
  ⟨by growth_poly, by growth_poly⟩

/-- One fixed native machine streams a runtime binary number of indices. Its bound is the
existing iterator's trajectory-max bound; neither a finite state type nor a machine is selected
separately for each runtime `n`. -/
noncomputable def certificate {encIn : α ↪ List Bool} {count : α → ℕ}
    {initial : α → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB) :
    NativeCertificate (fun a => run body (count a) (initial a))
      encIn (encProd encNat encB) :=
  NativeCertificate.iterate cn ((NativeCertificate.const (em := encNat) 0).prod ci)
    (roundCertificate cb)

/-- Independent time/workspace bounds under explicit reachable-prefix callback and accumulator
bounds. The runtime count stays binary. These are charged native `O` bounds, not exact clocks.
`R`, `Q`, and `B` need not be polynomial; a polynomial live-state invariant can be supplied without
asserting that the entire exponentially long computation is polynomial-time. -/
theorem computableInO {encIn : α ↪ List Bool} {count : α → ℕ} {initial : α → β}
    {body : ℕ × β → β} (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (R Q B : α → ℕ)
    (hR : ∀ a j, j ≤ count a → cb.time (run body j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ count a → cb.space (run body j (initial a)) ≤ Q a)
    (hB : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    ComputableInOWithOutput (fun a => run body (count a) (initial a)) encIn (encProd encNat encB)
      (fun a => cn.time a + ((encIn a).length + ci.time a) +
        (count a + 1) *
          ((2 * (encNat (count a)).length + 1 + B a +
            ((encNat (count a)).length + 1) ^ 2 + R a) +
            (2 * (encNat (count a)).length + 1 + B a) +
            ((encNat (count a)).length + 1) ^ 2))
      (fun a => cn.space a + ((encIn a).length + ci.space a) +
        (2 * (encNat (count a)).length + 1 + B a +
          ((encNat (count a)).length + 1) + Q a) +
        (2 * (encNat (count a)).length + 1 + B a) +
        (encNat (count a)).length) := by
  rcases isEmpty_or_nonempty β with h | ⟨⟨b⟩⟩
  · exact (((NativeCertificate.const (em := encNat) 0).prod ci).computes.mono_le
      (fun _ => by simp only [NativeCertificate.prod_time, NativeCertificate.const_time]; omega)
      (fun _ => by simp only [NativeCertificate.prod_space, NativeCertificate.const_space]; omega)
      ).of_enc_eq fun a => isEmptyElim (initial a)
  let : Inhabited β := ⟨b⟩
  apply ComputableInOWithOutput.iterate cn.computes
    ((NativeCertificate.const (em := encNat) 0).prod ci).computes (roundCertificate cb).computes
  · intro a j hj
    have hs := length_run_le body (initial a) hj (hB a j hj)
    have hn : (encNat j).length ≤ (encNat (count a)).length := by
      simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
    have hp := Nat.pow_le_pow_left (by omega :
      (encNat j).length + 1 ≤ (encNat (count a)).length + 1) 2
    have := hR a j hj
    dsimp only [roundCertificate, run] at hs this ⊢
    rw [show ((step body)^[j] (0, initial a)).1 = j from run_index body j (initial a)]; omega
  · intro a j hj
    have hs := length_run_le body (initial a) hj (hB a j hj)
    have hn : (encNat j).length ≤ (encNat (count a)).length := by
      simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
    have := hQ a j hj
    dsimp only [roundCertificate, run] at hs this ⊢
    rw [show ((step body)^[j] (0, initial a)).1 = j from run_index body j (initial a)]; omega
  · intro a j hj
    exact length_run_le body (initial a) hj (hB a j hj)

/-- Simplified explicit resource bound for `IndexFold.run` absorbing the constant loop-maintenance
multipliers into the `O(·)` factor: given an upper bound `L` on `(encNat (count a)).length` and
prefix bounds `B`, `R`, `Q`, runs in time `O(cn.time + |encIn| + ci.time + (count + 1) *
((L + 1) ^ 2 + B + R))` and workspace `O(cn.space + |encIn| + ci.space + (L + 1) + B + Q)`. -/
private theorem computableInO_simplified {encIn : α ↪ List Bool} {count : α → ℕ} {initial : α → β}
    {body : ℕ × β → β} (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    {L R Q B : α → ℕ}
    (hL : ∀ a, (encNat (count a)).length ≤ L a)
    (hR : ∀ a j, j ≤ count a → cb.time (run body j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ count a → cb.space (run body j (initial a)) ≤ Q a)
    (hB : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    ComputableInOWithOutput (fun a => run body (count a) (initial a)) encIn (encProd encNat encB)
      (fun a => cn.time a + (encIn a).length + ci.time a +
        (count a + 1) * ((L a + 1) ^ 2 + B a + R a))
      (fun a => cn.space a + (encIn a).length + ci.space a + (L a + 1) + B a + Q a) := by
  refine (computableInO cn ci cb R Q B hR hQ hB).mono 6 (fun a => ?_) (fun a => ?_)
  · have hl := hL a
    have hsq : ((encNat (count a)).length + 1) ^ 2 ≤ (L a + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hlin : L a + 1 ≤ (L a + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hstep : (2 * (encNat (count a)).length + 1 + B a + ((encNat (count a)).length + 1) ^ 2 +
        R a) + (2 * (encNat (count a)).length + 1 + B a) + ((encNat (count a)).length + 1) ^ 2 ≤
        6 * ((L a + 1) ^ 2 + B a + R a) := by omega
    have hmul := Nat.mul_le_mul_left (count a + 1) hstep
    rw [Nat.mul_left_comm] at hmul; omega
  · have := hL a; omega

/-- Decoded-index / parameter-retaining `IndexFold` resource compiler: when `encB` frames an
invariant projection `proj : β → π` before an accumulator view `acc : β → γ`, prefix bounds on
`encG (acc ...)` and per-step callback costs (evaluated with index `j`, invariant parameter
`proj (initial a)`, and bounded encoded loop state `≤ 2 * L a + 2 * P_len a + 2 + B a`) compile
directly into a clean `ComputableInOWithOutput` bound for `IndexFold.run`. -/
theorem computableInO_decoded {π γ : Type} {encIn : α ↪ List Bool}
    {encP : π ↪ List Bool} {encG : γ ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    (proj : β → π) (acc : β → γ)
    (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hproj : ∀ p : ℕ × β, proj (body p) = proj p.2)
    (hlen : ∀ s, (encB s).length = 2 * (encP (proj s)).length + 1 + (encG (acc s)).length)
    {L P_len B R Q : α → ℕ}
    (hL : ∀ a, (encNat (count a)).length ≤ L a)
    (hP : ∀ a, (encP (proj (initial a))).length ≤ P_len a)
    (hB : ∀ a j, j ≤ count a → (encG (acc (run body j (initial a)).2)).length ≤ B a)
    (hR : ∀ a j, j ≤ count a →
      (encProd encNat encB (run body j (initial a))).length ≤ 2 * L a + 2 * P_len a + 2 + B a →
      cb.time (run body j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ count a →
      (encProd encNat encB (run body j (initial a))).length ≤ 2 * L a + 2 * P_len a + 2 + B a →
      cb.space (run body j (initial a)) ≤ Q a) :
    ComputableInOWithOutput (fun a => run body (count a) (initial a)) encIn (encProd encNat encB)
      (fun a => cn.time a + (encIn a).length + ci.time a +
        (count a + 1) * ((L a + 1) ^ 2 + P_len a + B a + R a))
      (fun a => cn.space a + (encIn a).length + ci.space a + (L a + 1) + P_len a + B a + Q a) := by
  have hst (a : α) (j : ℕ) (hj : j ≤ count a) :
      (encProd encNat encB (run body j (initial a))).length ≤ 2 * L a + 2 * P_len a + 2 + B a :=
    (length_run_le_of_proj body proj acc hproj hlen (initial a) hj (hB a j hj)).trans
      (by have := hL a; have := hP a; omega)
  have hloop := computableInO_simplified cn ci cb (L := L) (B := fun a => 2 * P_len a + 1 + B a)
    hL (fun a j hj => hR a j hj (hst a j hj)) (fun a j hj => hQ a j hj (hst a j hj))
    (fun a j hj => by
      rw [hlen, run_proj_eq_of_step body proj hproj]; have := hP a; have := hB a j hj; omega)
  refine hloop.mono 2 (fun a => ?_) (fun a => ?_)
  · have h1 : 1 ≤ (L a + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hmul := Nat.mul_le_mul_left (count a + 1)
      (show (L a + 1) ^ 2 + (2 * P_len a + 1 + B a) + R a ≤
        2 * ((L a + 1) ^ 2 + P_len a + B a + R a) by omega)
    rw [Nat.mul_left_comm] at hmul; omega
  · omega

end Cslib.GenericRAM.IndexFold
end

public section

namespace Cslib.GenericRAM.IndexFold

open Turing.MultiTapeTM

variable {α β : Type} {encB : β ↪ List Bool}

private theorem roundCertificate_factorTimePolySpace {body : ℕ × β → β}
    {cb : NativeCertificate body (encProd encNat encB) encB} {Kbody : ℕ × β → ℕ}
    (hcb : cb.FactorTimePolySpace Kbody) :
    (roundCertificate cb).FactorTimePolySpace (fun p => Kbody p + 1) := by
  obtain ⟨T, hT, ht⟩ := hcb.exists_time_polyBounded
  refine .of_polyBounded
    (T := fun p => (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + T p)
    (by growth_poly) (by growth_poly [hcb.space_polyBounded]) fun p => ?_
  change (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + cb.time p ≤ _
  have := ht p; nlinarith

/-- **Streaming `IndexFold` in factored time and polynomial space** for an arbitrary binary-computed
round count `count a`, yielding time factor `(count a + 1) * K a`. -/
theorem certificate_factorTimePolySpace {encIn : α ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    {cn : NativeCertificate count encIn encNat}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encProd encNat encB) encB}
    {Kbody : ℕ × β → ℕ} {K B : α → ℕ}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    (hcb : cb.FactorTimePolySpace Kbody)
    (hK : ∀ a, 1 ≤ K a)
    (hB : PolyBounded (fun a => (encIn a).length) B)
    (hKbody : ∀ a j, j ≤ count a → Kbody (run body j (initial a)) ≤ K a)
    (hb : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    (certificate cn ci cb).FactorTimePolySpace (fun a => (count a + 1) * K a) := by
  let Bfull a := 2 * (encNat (count a)).length + 1 + B a
  have hBfull : PolyBounded (fun a => (encIn a).length) Bfull := by growth_poly
  have hci' := NativeCertificate.prod_isPolynomial
    (NativeCertificate.const (em := encNat) 0) ci (NativeCertificate.const_isPolynomial 0) hci
  refine (NativeCertificate.FactorTimePolySpace.iterate cn _ (roundCertificate cb) hcn hci'
    (roundCertificate_factorTimePolySpace hcb) (K := fun a => 2 * K a)
    (fun a => by have := hK a; omega) hBfull
    (fun a j hj => by
      change Kbody (run body j (initial a)) + 1 ≤ 2 * K a
      have := hKbody a j hj; have := hK a; omega)
    (fun a j hj => length_run_le body (initial a) hj (hb a j hj))).mono_const 2 fun a => ?_
  ring_nf; exact le_rfl

/-- **Streaming `IndexFold` with polynomially bounded `count`**: absorbs `count a + 1` into the
polynomial overhead, retaining the per-step factor `K`. -/
theorem certificate_factorTimePolySpace_of_polyBounded {encIn : α ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    {cn : NativeCertificate count encIn encNat}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encProd encNat encB) encB}
    {Kbody : ℕ × β → ℕ} {K B : α → ℕ}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    (hcb : cb.FactorTimePolySpace Kbody)
    (hcount : PolyBounded (fun a => (encIn a).length) count)
    (hK : ∀ a, 1 ≤ K a)
    (hB : PolyBounded (fun a => (encIn a).length) B)
    (hKbody : ∀ a j, j ≤ count a → Kbody (run body j (initial a)) ≤ K a)
    (hb : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    (certificate cn ci cb).FactorTimePolySpace K :=
  (certificate_factorTimePolySpace hcn hci hcb hK hB hKbody hb).absorb_polyBounded
    (hcount.add (.const 1))

/-- **Polynomial workspace and factored time `(count a + 1) * T a`** for a streaming
`IndexFold.certificate` with polynomial `count`, `initial`, and `body`, whenever every reached
prefix accumulator stays within a polynomial bound `B`. -/
theorem certificate_bounds {encIn : α ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    {cn : NativeCertificate count encIn encNat}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encProd encNat encB) encB}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : cb.IsPolynomial)
    {B : α → ℕ} (hB : PolyBounded (fun a => (encIn a).length) B)
    (hb : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    PolyBounded (fun a => (encIn a).length) (certificate cn ci cb).space ∧
      ∃ T : α → ℕ, PolyBounded (fun a => (encIn a).length) T ∧
        ∀ a, (certificate cn ci cb).time a ≤ (count a + 1) * T a := by
  have hftp := (certificate_factorTimePolySpace hcn hci (.ofIsPolynomial hcb) (K := fun _ => 1)
    (fun _ => le_rfl) hB (fun _ _ _ => le_rfl) hb).mono fun a => by rw [mul_one]
  exact ⟨hftp.space_polyBounded, hftp.exists_time_polyBounded⟩

/-- Streaming `IndexFold` under polynomial `count`, `initial`, and prefix-accumulator bound `B`,
with arbitrary independent per-step bounds `R` (time) and `Q` (workspace). Packs all loop and
binary-index maintenance into a single polynomial `overhead` so time is
`O((count a + 1) * (overhead a + R a))` and workspace is `O(overhead a + Q a)`. -/
theorem exists_computableInO {encIn : α ↪ List Bool} {count : α → ℕ} {initial : α → β}
    {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    {R Q B : α → ℕ} (hB_pb : PolyBounded (fun a => (encIn a).length) B)
    (hR : ∀ a j, j ≤ count a → cb.time (run body j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ count a → cb.space (run body j (initial a)) ≤ Q a)
    (hB : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    ∃ overhead : α → ℕ,
      PolyBounded (fun a => (encIn a).length) overhead ∧
      ComputableInOWithOutput (fun a => run body (count a) (initial a)) encIn (encProd encNat encB)
        (fun a => (count a + 1) * (overhead a + R a))
        (fun a => overhead a + Q a) := by
  let overhead : α → ℕ := fun a =>
    cn.time a + cn.space a + (encIn a).length + ci.time a + ci.space a +
      ((encNat (count a)).length + 1) ^ 2 + ((encNat (count a)).length + 1) + B a
  refine ⟨overhead, by growth_poly,
    (computableInO_simplified cn ci cb (fun _ => le_rfl) hR hQ hB).mono_le
      (fun a => ?_) (fun a => ?_)⟩
  · refine (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos (count a))) le_rfl).trans ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (count a + 1) (by dsimp only [overhead]; omega)
  · dsimp only [overhead]; omega

end Cslib.GenericRAM.IndexFold

namespace Cslib.GenericRAM

open Turing.MultiTapeTM

/-- Canonical monotone polynomial envelope extracted from a `PolyBounded` witness. -/
noncomputable def polyEnvelope {α : Type} {size u : α → ℕ} (h : PolyBounded size u) : ℕ → ℕ :=
  (exists_mono_poly h).choose

/-- `polyEnvelope h` is polynomially bounded. -/
@[fun_prop] theorem polynomiallyBounded_polyEnvelope {α : Type} {size u : α → ℕ}
    (h : PolyBounded size u) : Cslib.PolynomiallyBounded (polyEnvelope h) :=
  (exists_mono_poly h).choose_spec.1

/-- `polyEnvelope h` is monotone. -/
theorem monotone_polyEnvelope {α : Type} {size u : α → ℕ}
    (h : PolyBounded size u) : Monotone (polyEnvelope h) :=
  (exists_mono_poly h).choose_spec.2.1

/-- Every value `u a` is bounded by `polyEnvelope h M` whenever `size a ≤ M`. -/
theorem le_polyEnvelope {α : Type} {size u : α → ℕ} (h : PolyBounded size u)
    (a : α) {M : ℕ} (hM : size a ≤ M) : u a ≤ polyEnvelope h M :=
  ((exists_mono_poly h).choose_spec.2.2 a).trans (monotone_polyEnvelope h hM)

/-- Composing `polyEnvelope h` with a `PolyBounded` size bound `M` remains `PolyBounded`. -/
theorem polyBounded_polyEnvelope_comp {α γ : Type} {size u : α → ℕ} {size' M : γ → ℕ}
    (h : PolyBounded size u) (hM : PolyBounded size' M) :
    PolyBounded size' (fun c => polyEnvelope h (M c)) :=
  (PolyBounded.of_polynomiallyBounded M (polynomiallyBounded_polyEnvelope h)).comp hM

/-- A native certificate `c` has polynomially bounded workspace in the encoded input length. -/
@[expose] def HasPolySpace {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (c : NativeCertificate f ei eo) : Prop :=
  PolyBounded (fun a => (ei a).length) c.space

/-- Convert a plain `ComputableInPolySpace` proof into a `NativeCertificate` with `HasPolySpace`. -/
theorem exists_cert_of_polySpace {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolySpace f ei eo) :
    ∃ c : NativeCertificate f ei eo, HasPolySpace c := by
  obtain ⟨t, s, hs, hc, hl⟩ := h
  exact ⟨⟨t, fun a => s (ei a).length, 1,
    hc.mono (fun _ => by omega) (fun _ => by dsimp only; omega),
    fun a => (hl a).trans (by dsimp only; omega)⟩,
    .of_polynomiallyBounded (fun a => (ei a).length) hs⟩

/-- Composing two native certificates with polynomial workspace preserves polynomial workspace. -/
theorem hasPolySpace_comp {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : β → γ} {d : NativeCertificate g em eo}
    {c : NativeCertificate f ei em} (hd : HasPolySpace d) (hc : HasPolySpace c) :
    HasPolySpace (d.comp c) :=
  hc.add (hd.comp (NativeCertificate.polyBounded_length_of_space hc))

/-- Pairing two native certificates with polynomial workspace preserves polynomial workspace. -/
theorem hasPolySpace_prod {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : α → γ} {c : NativeCertificate f ei em}
    {d : NativeCertificate g ei eo} (hc : HasPolySpace c) (hd : HasPolySpace d) :
    HasPolySpace (c.prod d) := hc.add hd

/-- Extract an explicit `ComputableInOWithOutput` time `O((count + 1) * (R + P))` and
polynomial-space `O(P)`
bound for the accumulator component `(IndexFold.run body (count x) (initial x)).2`, given
polynomial `count` and `initial`, a polynomial-space callback `cb`, a polynomial prefix-length
bound `B`, and a per-step time bound `R + P_cb`. -/
theorem computableInO_snd_indexFold {ι β : Type} {encIn : ι ↪ List Bool}
    {encB : β ↪ List Bool} {count : ι → ℕ} {initial : ι → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat) (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : HasPolySpace cb)
    {B : ι → ℕ} (hB_pb : PolyBounded (fun x => (encIn x).length) B)
    (hB : ∀ x j, j ≤ count x → (encB (IndexFold.run body j (initial x)).2).length ≤ B x)
    (R P_cb : ι → ℕ) (hP_cb : PolyBounded (fun x => (encIn x).length) P_cb)
    (hR : ∀ x j, j ≤ count x →
      (encProd encNat encB (IndexFold.run body j (initial x))).length ≤
        2 * (encNat (count x)).length + 1 + B x →
      cb.time (IndexFold.run body j (initial x)) ≤ R x + P_cb x) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => (IndexFold.run body (count x) (initial x)).2) encIn encB
        (fun x => (count x + 1) * (R x + P x)) P := by
  let S_st : ι → ℕ := fun x => 2 * (encNat (count x)).length + 1 + B x
  let Q : ι → ℕ := fun x => polyEnvelope hcb (S_st x)
  obtain ⟨overhead, hov, hloop⟩ := IndexFold.exists_computableInO cn ci cb hcn hci hB_pb
    (R := fun x => R x + P_cb x) (Q := Q)
    (fun x j hj => hR x j hj (IndexFold.length_run_le body (initial x) hj (hB x j hj)))
    (fun x j hj => le_polyEnvelope hcb _ (IndexFold.length_run_le body (initial x) hj (hB x j hj)))
    hB
  have hQ : PolyBounded (fun x => (encIn x).length) Q :=
    polyBounded_polyEnvelope_comp hcb (by growth_poly)
  refine ⟨fun x => overhead x + P_cb x + Q x, by growth_poly,
    ((ComputableInOWithOutput.snd encNat encB).comp_linear hloop).mono_le
      (fun x => Nat.mul_le_mul_left _ (by dsimp only; omega)) (fun x => by omega)⟩

/-- Variant of `computableInO_snd_indexFold` when the callback time is bounded by an external
per-step cost `R x` plus a polynomial overhead `c * (|state| + 1) ^ d` in the encoded loop state. -/
theorem computableInO_snd_indexFold_polyOverhead {ι β : Type} {encIn : ι ↪ List Bool}
    {encB : β ↪ List Bool} {count : ι → ℕ} {initial : ι → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat) (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : HasPolySpace cb)
    {B : ι → ℕ} (hB_pb : PolyBounded (fun x => (encIn x).length) B)
    (hB : ∀ x j, j ≤ count x → (encB (IndexFold.run body j (initial x)).2).length ≤ B x)
    (R : ι → ℕ) (c d : ℕ)
    (hR : ∀ x j, j ≤ count x →
      cb.time (IndexFold.run body j (initial x)) ≤
        R x + c * ((encProd encNat encB (IndexFold.run body j (initial x))).length + 1) ^ d) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => (IndexFold.run body (count x) (initial x)).2) encIn encB
        (fun x => (count x + 1) * (R x + P x)) P := by
  let S_st : ι → ℕ := fun x => 2 * (encNat (count x)).length + 1 + B x
  exact computableInO_snd_indexFold cn ci cb hcn hci hcb hB_pb hB R
    (fun x => c * (S_st x + 1) ^ d) (by growth_poly) fun x j hj hst_len =>
      (hR x j hj).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hst_len 1) d)) _)

end Cslib.GenericRAM
end
