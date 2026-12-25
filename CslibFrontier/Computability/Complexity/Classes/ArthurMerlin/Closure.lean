/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Tactic.PolyTime

/-!
# Closure properties of Arthur–Merlin classes

This module proves basic closure properties of `AM` and `coAM` needed for oracle simulations such
as `NP^(NP ∩ coAM) ⊆ AM` [Schöning][Schoening1988].

## Main results

* `Cslib.Complexity.union_mem_AM_of_mem_P`, `Cslib.Complexity.inter_mem_AM_of_mem_P`: union and
  intersection of an `AM` language with a polynomial-time language.
* `Cslib.Complexity.inter_mem_AM_of_mem_NP`: intersection of an `NP` language with an `AM`
  language, via existential closure `Cslib.Complexity.mem_AM_of_exists`.
* `Cslib.Complexity.mem_AM_of_forall_lt`: closure of `AM` under polynomially bounded conjunction,
  amplifying the verifier to error at most `2 ^ (-(M n + 2))` and sharing a single random string
  across all `i < N a` while Merlin supplies one reply row per index.
* `Cslib.Complexity.mem_coAM_image`: raw-word encoded images of `coAM` problems under encodings
  with a polynomial-time `Turing.MultiTapeTM.Decoder`.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [U. Schöning, *Graph Isomorphism is in the Low Hierarchy*][Schoening1988]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Closure with `P` and `NP` -/

/-- The union of a `P` problem and an `AM` problem lies in `AM`. -/
theorem union_mem_AM_of_mem_P {G B : Set α} (hG : G ∈ P enc) (hB : B ∈ AM enc) :
    G ∪ B ∈ AM enc := by
  obtain ⟨g, hg, hGg⟩ := hG
  obtain ⟨p, q, V, hV, hBV⟩ := hB
  refine ⟨p, q, fun x => g x.1 || V x, by fun_prop, fun a => ?_⟩
  by_cases ha : a ∈ G
  · have hga : g a = true := (hGg a).1 ha
    refine ⟨fun _ => ?_, fun h => (h (Or.inl ha)).elim⟩
    have hfilt : (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∃ y : Fin (q.eval (enc a).length) → Bool, (g a || V (a, List.ofFn r ++ List.ofFn y)) = true)
        = univ := filter_true_of_mem fun _ _ => ⟨fun _ => false, by simp [hga]⟩
    rw [hfilt, card_univ, BitString.card]
    omega
  · have hga : g a = false := Bool.eq_false_iff.mpr fun h => ha ((hGg a).2 h)
    simpa [hga, ha] using hBV a

/-- The intersection of a `P` problem and an `AM` problem lies in `AM`. -/
theorem inter_mem_AM_of_mem_P {G B : Set α} (hG : G ∈ P enc) (hB : B ∈ AM enc) :
    G ∩ B ∈ AM enc := by
  obtain ⟨g, hg, hGg⟩ := hG
  obtain ⟨p, q, V, hV, hBV⟩ := hB
  refine ⟨p, q, fun x => g x.1 && V x, by fun_prop, fun a => ?_⟩
  by_cases ha : a ∈ G
  · have hga : g a = true := (hGg a).1 ha
    simpa [hga, ha] using hBV a
  · have hga : g a = false := Bool.eq_false_iff.mpr fun h => ha ((hGg a).2 h)
    refine ⟨fun h => (ha h.1).elim, fun _ => ?_⟩
    have hfilt : (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∀ y : Fin (q.eval (enc a).length) → Bool,
          (g a && V (a, List.ofFn r ++ List.ofFn y)) = false) = univ :=
      filter_true_of_mem fun _ _ _ => by simp [hga]
    rw [hfilt, card_univ, BitString.card]
    omega

/-- The intersection of an `NP` problem and an `AM` problem lies in `AM`. -/
theorem inter_mem_AM_of_mem_NP {A B : Set α} (hA : A ∈ NP enc) (hB : B ∈ AM enc) :
    A ∩ B ∈ AM enc := by
  obtain ⟨p, V, hV, hAV⟩ := mem_NP.1 hA
  have hP : {z : α × List Bool | V z = true} ∈ P (encProd enc encBits) :=
    ⟨V, hV, fun _ => Iff.rfl⟩
  have hB' : {z : α × List Bool | z.1 ∈ B} ∈ AM (encProd enc encBits) :=
    (show PolyTimeReducible (encProd enc encBits) enc {z | z.1 ∈ B} B from
      ⟨Prod.fst, by fun_prop, fun _ => Iff.rfl⟩).mem_AM hB
  convert mem_AM_of_exists (inter_mem_AM_of_mem_P hP hB') p using 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hAV a]
  constructor
  · rintro ⟨⟨w, hw, hVw⟩, haB⟩
    exact ⟨w, hw, hVw, haB⟩
  · rintro ⟨w, hw, hVw, haB⟩
    exact ⟨⟨w, hw, hVw⟩, haB⟩

/-! ### Polynomially bounded conjunction in `AM` -/

/-- Verifier for the bounded conjunction `{a | ∀ i < N a, (a, i) ∈ B}`: Arthur sends one shared
random string of length `P(|enc a|)` and Merlin sends `M(|enc a|)` replies of width `Q(|enc a|)`;
each index `i < N a` runs `V` on the appropriate prefixes of Arthur's coins and row `i`. -/
private def forallLtAMVerifier (enc : α ↪ List Bool) (N : α → ℕ) (P Q p q : Polynomial ℕ)
    (V : (α × ℕ) × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let r := x.2.take (P.eval n)
  let Y := x.2.drop (P.eval n)
  (List.range (N x.1)).all fun i =>
    let li := (encProd enc encUnary (x.1, i)).length
    V ((x.1, i), r.take (p.eval li) ++ (BitString.listRow (Q.eval n) i Y).take (q.eval li))

private theorem exists_forallLtAMVerifier_iff {N : α → ℕ} {M P Q p q : Polynomial ℕ}
    {V : (α × ℕ) × List Bool → Bool} {a : α}
    (hNM : N a ≤ M.eval (enc a).length)
    (hq : ∀ i < N a, q.eval (encProd enc encUnary (a, i)).length ≤ Q.eval (enc a).length)
    (r : BitString (P.eval (enc a).length)) :
    (∃ Y : BitString ((M * Q).eval (enc a).length),
      forallLtAMVerifier enc N P Q p q V (a, List.ofFn r ++ List.ofFn Y) = true) ↔
    ∀ i < N a, ∃ z : BitString (q.eval (encProd enc encUnary (a, i)).length),
      V ((a, i), (List.ofFn r).take (p.eval (encProd enc encUnary (a, i)).length) ++
        List.ofFn z) = true := by
  classical
  rw [Polynomial.eval_mul]
  simp only [forallLtAMVerifier, List.all_eq_true, List.mem_range,
    List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  refine ⟨fun ⟨Y, hY⟩ i hi => (BitString.exists_take_ofFn_iff (hq i hi)
      (g := fun w => V ((a, i), (List.ofFn r).take (p.eval (encProd enc encUnary (a, i)).length) ++
        w) = true)).mp ⟨BitString.block Y ⟨i, hi.trans_le hNM⟩, by
      simpa [BitString.listRow_eq_ofFn (count := M.eval (enc a).length) _ ⟨i, hi.trans_le hNM⟩]
        using hY i hi⟩, fun hall => ?_⟩
  refine ⟨BitString.blocksEquiv.symm fun i => if hi : i.val < N a then
      BitString.ofList (Q.eval (enc a).length) (List.ofFn (hall i.val hi).choose)
    else fun _ => false, fun i hi => ?_⟩
  rw [BitString.listRow_eq_ofFn (count := M.eval (enc a).length) _ ⟨i, hi.trans_le hNM⟩,
    BitString.ofList_ofFn, BitString.block_blocksEquiv_symm]
  simp only [hi, dite_true]
  rw [BitString.take_ofFn_ofList (hq i hi)]
  exact (hall i hi).choose_spec

/-- Scaling a single-index AM error-exponent bound to the padded shared random string length `P`. -/
private theorem scaled_bad_card_le {e p q : Polynomial ℕ} {V : (α × ℕ) × List Bool → Bool}
    {B : Set (α × ℕ)}
    (hV : IsArthurMerlinVerifierWithErrorExponent (encProd enc encUnary) e p q V B)
    {a : α} {i P : ℕ} (hp : p.eval (encProd enc encUnary (a, i)).length ≤ P) :
    ((a, i) ∈ B →
      2 ^ e.eval (encProd enc encUnary (a, i)).length *
        #{r : BitString P | ∀ z : BitString (q.eval (encProd enc encUnary (a, i)).length),
          V ((a, i), (List.ofFn r).take (p.eval (encProd enc encUnary (a, i)).length) ++
            List.ofFn z) = false} ≤ 2 ^ P) ∧
    ((a, i) ∉ B →
      2 ^ e.eval (encProd enc encUnary (a, i)).length *
        #{r : BitString P | ∃ z : BitString (q.eval (encProd enc encUnary (a, i)).length),
          V ((a, i), (List.ofFn r).take (p.eval (encProd enc encUnary (a, i)).length) ++
            List.ofFn z) = true} ≤ 2 ^ P) := by
  set li := (encProd enc encUnary (a, i)).length
  have hmul (g : List Bool → Prop) [DecidablePred g]
      (hg : 2 ^ e.eval li * #{r : BitString (p.eval li) | g (List.ofFn r)} ≤ 2 ^ p.eval li) :
      2 ^ e.eval li * #{r : BitString P | g ((List.ofFn r).take (p.eval li))} ≤ 2 ^ P := by
    rw [BitString.card_filter_take hp g, mul_left_comm]
    calc 2 ^ (P - p.eval li) * (2 ^ e.eval li * #{r : BitString (p.eval li) | g (List.ofFn r)})
        ≤ 2 ^ (P - p.eval li) * 2 ^ p.eval li := Nat.mul_le_mul_left _ hg
      _ = 2 ^ P := by rw [← pow_add, Nat.sub_add_cancel hp]
  exact ⟨fun h => hmul (fun w => ∀ z : BitString (q.eval li), V ((a, i), w ++ List.ofFn z) = false)
      ((hV (a, i)).1 h),
    fun h => hmul (fun w => ∃ z : BitString (q.eval li), V ((a, i), w ++ List.ofFn z) = true)
      ((hV (a, i)).2 h)⟩

/-- **`AM` is closed under polynomially bounded conjunction.** Amplifying the verifier error below
`2 ^ (-(M n + 2))` (for a polynomial upper bound `M` on `N`) lets Arthur share one random string
across all `i < N a` while Merlin supplies one reply block per index. -/
theorem mem_AM_of_forall_lt {N : α → ℕ} (hN : ComputableInPolyTime N enc encUnary)
    {B : Set (α × ℕ)} (hB : B ∈ AM (encProd enc encUnary)) :
    {a | ∀ i < N a, (a, i) ∈ B} ∈ AM enc := by
  classical
  obtain ⟨M, hM⟩ := hN.polyBounded.exists_polynomial
  obtain ⟨p, q, V, hV_pt, hV⟩ := mem_AM_iff_forall_errorExponent.1 hB (M + 2)
  let L : Polynomial ℕ := 2 * Polynomial.X + 1 + M
  have hpe (a : α) {i : ℕ} (hi : i < N a) (r : Polynomial ℕ) :
      r.eval (encProd enc encUnary (a, i)).length ≤ (r.comp L).eval (enc a).length := by
    have hli : (encProd enc encUnary (a, i)).length ≤ L.eval (enc a).length := by
      have := hM a
      simp [L]
      omega
    exact (r.eval_mono hli).trans_eq (Polynomial.eval_comp ..).symm
  refine ⟨p.comp L, M * q.comp L, forallLtAMVerifier enc N (p.comp L) (q.comp L) p q V,
    by polytime [forallLtAMVerifier], fun a => ?_⟩
  set n := (enc a).length
  let li (i : ℕ) := (encProd enc encUnary (a, i)).length
  have heq (r : BitString ((p.comp L).eval n)) :=
    exists_forallLtAMVerifier_iff (p := p) (V := V) (hM a) (fun i hi => hpe a hi q) r
  have he_ge (i : ℕ) : M.eval n + 2 ≤ (M + 2).eval (li i) := by
    simpa [n, li] using Nat.add_le_add_right
      (M.eval_mono (length_le_encProd_left enc encUnary (a, i))) 2
  refine ⟨fun ha => BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le _ ?_,
    fun ha => BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le _ ?_⟩
  · let BadI (i : ℕ) : Finset (BitString ((p.comp L).eval n)) := univ.filter fun r =>
      ∀ z : BitString (q.eval (li i)),
        V ((a, i), (List.ofFn r).take (p.eval (li i)) ++ List.ofFn z) = false
    have hsub : (univ.filter fun r : BitString ((p.comp L).eval n) =>
        ¬∃ Y : BitString ((M * q.comp L).eval n),
          forallLtAMVerifier enc N (p.comp L) (q.comp L) p q V
            (a, List.ofFn r ++ List.ofFn Y) = true) ⊆
        (Finset.range (N a)).biUnion BadI := fun r hr => by
      obtain ⟨i, hi, hzi⟩ : ∃ i < N a, ∀ z : BitString (q.eval (li i)),
          V ((a, i), (List.ofFn r).take (p.eval (li i)) ++ List.ofFn z) ≠ true := by
        simpa only [not_forall, not_imp, not_exists, exists_prop] using
          mt (heq r).mpr (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨i, mem_range.mpr hi,
        mem_filter.mpr ⟨mem_univ _, fun z => Bool.eq_false_iff.mpr (hzi z)⟩⟩
    rcases Nat.eq_zero_or_pos (N a) with h0 | hpos
    · rw [h0, Finset.range_zero, Finset.biUnion_empty] at hsub
      rw [Finset.subset_empty.mp hsub]
      simp
    · have hper (i : ℕ) (hi : i < N a) : 4 * N a * (BadI i).card ≤ 2 ^ (p.comp L).eval n :=
        (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 4 ((hM a).trans Nat.lt_two_pow_self.le)).trans
          ((by rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 from rfl] :
              4 * 2 ^ M.eval n = 2 ^ (M.eval n + 2)).trans_le
            (Nat.pow_le_pow_right (by norm_num) (he_ge i))))).trans
          ((scaled_bad_card_le hV (hpe a hi p)).1 (ha i hi))
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 4 * _ * N a ≤ ∑ i ∈ Finset.range (N a), 4 * N a * (BadI i).card := by
            rw [← mul_sum, mul_right_comm]
            exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
        _ ≤ ∑ _i ∈ Finset.range (N a), 2 ^ (p.comp L).eval n :=
            sum_le_sum fun i hi => hper i (mem_range.mp hi)
        _ = 2 ^ (p.comp L).eval n * N a := by simp [mul_comm]
  · obtain ⟨i₀, hi₀, hnotB⟩ : ∃ i < N a, (a, i) ∉ B := by
      simpa only [Set.mem_ofPred_eq, not_forall, exists_prop] using ha
    refine (Nat.mul_le_mul ((by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num)
      (le_trans (Nat.le_add_left _ _) (he_ge i₀)))) (card_le_card fun r hr =>
        mem_filter.mpr ⟨mem_univ _, (heq r).mp (by simpa only [mem_filter, mem_univ, true_and,
          not_forall, Bool.not_eq_false] using hr) i₀ hi₀⟩)).trans
      ((scaled_bad_card_le hV (hpe a hi₀ p)).2 hnotB)

/-! ### Encoded images of `coAM` problems -/

/-- **Images of problems in `coAM`.** The encodings of the members of a `coAM` problem form a
`coAM` language on words when the encoding has a polynomial-time decoder: malformed words are
accepted unconditionally by the `AM` verifier for the complement. -/
theorem mem_coAM_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ coAM encB) : encB '' B ∈ coAM encBits := by
  obtain ⟨p, q, V, hV, hVB⟩ := hB
  have hdec : ComputableInPolyTime (fun x : List Bool × List Bool => D.decode x.1)
      (encProd encBits encBits) encB := D.computableInPolyTime.comp (.fst _ _)
  have henc : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  refine ⟨p, q, fun x => !decide (encB (D.decode x.1) = x.1) || V (D.decode x.1, x.2),
    by fun_prop, fun w => ?_⟩
  by_cases hw : encB (D.decode w) = w
  · obtain ⟨b, rfl⟩ : ∃ b, encB b = w := ⟨D.decode w, hw⟩
    have hmem : encB b ∈ (encB '' B)ᶜ ↔ b ∈ Bᶜ := by
      simp [encB.injective.eq_iff]
    change (encB b ∈ (encB '' B)ᶜ → _) ∧ (encB b ∉ (encB '' B)ᶜ → _)
    simp only [D.decode_enc, decide_true, Bool.not_true, Bool.false_or, hmem]
    exact hVB b
  · have hnot : w ∈ (encB '' B)ᶜ := by
      rintro ⟨b, -, rfl⟩
      exact hw (congrArg encB (D.decode_enc b))
    refine ⟨fun _ => ?_, fun h => (h hnot).elim⟩
    have hfilt : (univ.filter fun r : Fin (p.eval (encBits w).length) → Bool =>
        ∃ y : Fin (q.eval (encBits w).length) → Bool,
          (!decide (encB (D.decode w) = w) || V (D.decode w, List.ofFn r ++ List.ofFn y)) = true) =
        univ := filter_true_of_mem fun _ _ => ⟨fun _ => false, by simp [hw]⟩
    rw [hfilt, card_univ, BitString.card]
    omega

end Cslib.Complexity
