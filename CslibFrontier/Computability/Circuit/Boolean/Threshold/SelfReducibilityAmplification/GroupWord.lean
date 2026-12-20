/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Internal.CircuitHelpers
import CslibFrontier.Foundations.Data.List.OfFnPad

/-!
# Finite-group identity word languages in `NC¹`

Defines the binary-encoded identity word language `groupWordLanguage enc` over a group `G` with an
injective `k`-bit block encoding `enc : G ↪ BitString k` (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]), proves
block-indexing and padded-product algebra lemmas, and establishes membership in `NC 1` via a
balanced binary tree (`groupWordLanguage_mem_NC_one`).

**Boundary conventions.** Invalid `k`-bit blocks outside `Set.range enc` are decoded to `1 : G`
via `decodeGroupBlock`, trailing `|w| % k` bits are ignored, and inputs with `|w| < k` (or any
input when `k = 0`) have empty block product `1` (hence are accepted).

## Main definitions

* `Cslib.Circuits.Boolean.decodeGroupBlock`, `Cslib.Circuits.Boolean.groupWordLanguage`:
  binary-encoded finite-group identity word languages.

## Main results

* `Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one`: finite-group identity word languages lie
  in `NC 1` (after [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]).

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset SelfReducibilityAmplification.Internal

/-- Decode a `k`-bit block along `enc : G ↪ BitString k`, mapping words outside `Set.range enc` to
the identity `1 : G`. -/
@[expose] noncomputable def decodeGroupBlock {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : BitString k → G :=
  Function.extend enc id 1

/-- Decoding `enc g` recovers `g`. -/
@[simp] theorem decodeGroupBlock_enc {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) (g : G) : decodeGroupBlock enc (enc g) = g :=
  enc.injective.extend_apply id 1 g

/-- Product of the `n / k` full `k`-bit blocks of an `n`-bit string `x` in `G`. -/
private noncomputable def groupWordProd {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) : G :=
  (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
    x ⟨i.val * k + j.val, blockIdx_lt i.isLt j⟩).prod

/-- **Binary-encoded identity word language** over a group `G` (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): a word
`w` belongs to `groupWordLanguage enc` when the product of its `|w| / k` consecutive `k`-bit blocks
equals `1 : G`. Boundary behavior: invalid `k`-bit blocks outside `Set.range enc` are mapped to `1`
via `decodeGroupBlock`, trailing `|w| % k` bits are ignored, and any word with `|w| < k` (or any
word when `k = 0`) has empty block product `1` (so is a member). Over a group, checking
`g₁ ⋯ gₘ = t` reduces to prepending `enc t⁻¹`. -/
noncomputable def groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : Language Bool :=
  Language.ofSlices fun _ x =>
    open scoped Classical in decide (groupWordProd enc x = 1)

/-- Membership of an `n`-bit slice input in `groupWordLanguage enc`. -/
theorem slice_groupWordLanguage_eq_true_iff {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) :
    (groupWordLanguage enc).slice n x = true ↔
      (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
        x ⟨i.val * k + j.val, by
          have hi : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.isLt
          have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
          nlinarith [j.isLt]⟩).prod = 1 := by
  rw [groupWordLanguage, Language.slice_ofSlices]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Block index recovery from a flat block-offset position `(i * k + j) / k = i`. -/
theorem block_div {k : ℕ} (hk : 0 < k) (i : ℕ) (j : Fin k) :
    (i * k + j.val) / k = i := by
  rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Intra-block offset recovery from a flat block-offset position `(i * k + j) % k = j`. -/
theorem block_mod {k : ℕ} (i : ℕ) (j : Fin k) :
    (i * k + j.val) % k = j.val := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Padding a list of `m ≤ M` elements with `1`s leaves its monoid product unchanged. -/
theorem prod_ofFn_pad_ones {G : Type*} [Monoid G] {M m : ℕ} (hm : m ≤ M)
    (f : ∀ i < m, G) :
    (List.ofFn fun i : Fin M => if hi : i.val < m then f i.val hi else 1).prod =
      (List.ofFn fun i : Fin m => f i.val i.isLt).prod :=
  Cslib.ForMathlib.List.prod_ofFn_dite_lt hm fun i => f i.val i.isLt

/-- Grouping a product of `R * B` elements into `R` consecutive blocks of length `B` preserves the
monoid product. -/
theorem prod_ofFn_prod_ofFn {G : Type*} [Monoid G] {R B : ℕ} (g : ℕ → G) :
    (List.ofFn fun r : Fin R => (List.ofFn fun c : Fin B => g (r.val * B + c.val)).prod).prod =
      (List.ofFn fun i : Fin (R * B) => g i.val).prod := by
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  rfl

/-- Every finite-group identity word language `groupWordLanguage enc` lies in `NC 1`: a balanced
binary tree of constant-size `2k`-to-`k` group-multiplication gadgets reduces `n / k` blocks to a
single `k`-bit block in depth `O(log n)` and linear size `O(n)`. -/
theorem groupWordLanguage_mem_NC_one {G : Type*} [Group G] {k : ℕ} (enc : G ↪ BitString k) :
    groupWordLanguage enc ∈ NC 1 := by
  classical
  choose mulC hmulC _ using fun t : Fin k =>
    exists_computes_size_eq_complexity (I := interpretation)
      (f := single fun z : BitString (k + k) =>
        enc ((decodeGroupBlock enc fun j => z (Fin.castAdd k j)) *
          (decodeGroupBlock enc fun j => z (Fin.natAdd k j))) t)
  let mulStep : Circuit signature (k + k) k := Circuit.pi mulC
  have hmul : ∀ y₁ y₂ : BitString k,
      mulStep.eval interpretation (Fin.append y₁ y₂) =
        enc (decodeGroupBlock enc y₁ * decodeGroupBlock enc y₂) := fun y₁ y₂ => funext fun t => by
    simp only [mulStep, Circuit.eval_pi]
    rw [congrFun (hmulC t (Fin.append y₁ y₂)) 0, single_apply]
    simp only [Fin.append_left, Fin.append_right]
  obtain ⟨eq1C, heq1C, _⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single fun y : BitString k => decide (decodeGroupBlock enc y = 1))
  refine PolylogDepth.mem_iff.2 ⟨mulStep.depth + eq1C.depth + 1,
    fun n => eq1C.size + k + n * mulStep.size, by fun_prop, fun n => ?_⟩
  let oneConst : Circuit signature n k :=
    Circuit.pi fun t : Fin k => Circuit.oneGate (Op.const (enc 1 t)) Fin.elim0
  let leaves : List (Circuit signature n k) := List.ofFn fun i : Fin (n / k) =>
    Circuit.wiring signature fun j : Fin k => ⟨i.val * k + j.val, blockIdx_lt i.isLt j⟩
  refine ⟨eq1C.comp (Circuit.balanced mulStep oneConst leaves), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (heq1C _) 0, single_apply, single_apply,
      Bool.eq_iff_iff, decide_eq_true_iff, slice_groupWordLanguage_eq_true_iff]
    have hone : decodeGroupBlock enc (oneConst.eval interpretation x) = 1 :=
      (congrArg (decodeGroupBlock enc) (funext fun t => by
        simp only [oneConst, Circuit.eval_pi, Circuit.eval_oneGate, interpretation])).trans
        (decodeGroupBlock_enc enc 1)
    have hfold : ∀ (l : List (Circuit signature n k)),
        l.balancedFold (· * ·) (1 : G) (fun C => decodeGroupBlock enc (C.eval interpretation x)) =
          (l.map fun C => decodeGroupBlock enc (C.eval interpretation x)).prod :=
      List.balancedFold_induction
        (p := fun (l : List (Circuit signature n k)) (g : G) =>
          g = (l.map fun C => decodeGroupBlock enc (C.eval interpretation x)).prod)
        rfl (fun _ => (mul_one _).symm)
        fun _ _ _ _ _ _ h₁ h₂ => by rw [h₁, h₂, List.map_append, List.prod_append]
    rw [Circuit.eval_balanced, List.balancedFold_hom (decodeGroupBlock enc) (op' := (· * ·))
      (fun u v => by rw [hmul, decodeGroupBlock_enc]), hone, Function.comp_def, hfold]
    simp only [leaves, List.map_ofFn, Function.comp_def, Circuit.eval_wiring]
  · have htree_d := (Circuit.depth_balanced_le_max mulStep oneConst (l := leaves) fun C hC => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hC
      exact (Circuit.depth_wiring _).le).trans
      (Nat.add_le_add (max_le (Nat.zero_le 1) (by circuit_bound [oneConst])) (Nat.mul_le_mul_left _
        ((Nat.clog_le_iff_le_pow one_lt_two).2 (by
          rw [List.length_ofFn]
          exact (Nat.div_le_self n k).trans (Nat.lt_pow_succ_log_self one_lt_two n).le))))
    have hd_comp := (Circuit.depth_comp_le eq1C _).trans (Nat.add_le_add_left htree_d _)
    change (eq1C.comp _).depth ≤ (mulStep.depth + eq1C.depth + 1) * (Nat.log 2 n + 1) ^ 1
    rw [pow_one]
    nlinarith
  · have htree_sz : (Circuit.balanced mulStep oneConst leaves).size ≤ k + n * mulStep.size :=
      (Circuit.size_balanced_le mulStep oneConst leaves).trans (by
        simp only [oneConst, leaves, Circuit.size_pi, Circuit.size_oneGate, Circuit.size_wiring,
          sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, List.map_ofFn,
          Function.comp_def, List.sum_ofFn, List.length_ofFn]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_self n k)) k)
    rw [Circuit.size_comp]
    beta_reduce
    omega

end Cslib.Circuits.Boolean
