/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Foundations.Data.BitString.List.RankCode
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import Mathlib.Computability.MyhillNerode

/-!
# Kolmogorov-complexity characterization of regular languages

This module formalizes the Kolmogorov-complexity characterization of regular languages and the
associated incompressibility criterion of Li and Vitányi [LiVitanyi1995] [LiVitanyi2019], also
surveyed in [CaludeHromkovic1997].

Binary words are enumerated bijectively in canonical length-lexicographic (shortlex) order via
`Cslib.BitString.rankEncode` / `Cslib.BitString.rankDecode` (`Cslib.BitString.rankEquiv :
ℕ ≃ List Bool`, where `0 ↦ []`, `1 ↦ [false]`, `2 ↦ [true]`, `3 ↦ [false, false]`,
`4 ↦ [false, true]`, …). For a language `L : Language Bool`, a prefix `x : List Bool`, and a
length `m : ℕ`, define the `m`-bit characteristic prefix of the left quotient `L.leftQuotient x`:

  `leftQuotientPrefix L x m = (List.range m).map (fun i => decide (x ++ rankEncode i ∈ L))`

using `Cslib.Kolmogorov.DescriptionMethod.condUniversal` for conditional plain Kolmogorov
complexity `C(· | m)`:

1. **Exact characterization (`isRegular_iff_exists_condComplexity_leftQuotientPrefix_le`):**
   `L` is regular (`L.IsRegular`) if and only if there is a constant `c : ℕ` such that for every
   prefix `x` and every `m`,
   `(condUniversal m).ecomplexity (encode (leftQuotientPrefix L x m)) ≤ c`.
   * Forward (`⇒`): a finite DFA `M` has finitely many states `q : Q`; for each fixed `q`, the
     characteristic prefix of `M.acceptsFrom q` is primitive recursive in `m`, giving a uniform
     constant bound `c = sup_q c_q` via conditional invariance.
   * Converse (`⇐`): by incompressibility (`encard_setOf_ecomplexity_le_lt`), fewer than
     `2 ^ (c + 1)` strings have conditional complexity `≤ c` given `m`. If `L` had infinitely many
     left quotients, taking `m` above the indices `rankDecode` of pairwise distinguishing suffixes
     of `2 ^ (c + 1)` distinct left quotients would produce `2 ^ (c + 1)` distinct prefixes, a
     contradiction; Myhill–Nerode (`Language.IsRegular.of_finite_range_leftQuotient`) then gives
     regularity.
2. **Incompressibility criterion (`IsRegular.exists_condComplexity_nth_leftQuotient_le`):**
   if `L` is regular, there exists a constant `c : ℕ` such that for every prefix `x` and every `n`,
   if `y` is the `n`-th word (0-indexed in `rankEncode` shortlex order) in `L.leftQuotient x`, then
   `(condUniversal n).ecomplexity (rankDecode y) ≤ c`.

## Main definitions

* `Cslib.Kolmogorov.leftQuotientPrefix`: the `m`-bit characteristic prefix of `L.leftQuotient x`
  along `Cslib.BitString.rankEncode`.

## Main results

* `Cslib.Kolmogorov.isRegular_iff_exists_condComplexity_leftQuotientPrefix_le`: Kolmogorov
  complexity characterization of regular binary languages.
* `Cslib.Kolmogorov.IsRegular.exists_condComplexity_nth_leftQuotient_le`: Li–Vitányi
  incompressibility criterion for regular binary languages.

## References

* [M. Li, P. Vitányi, *A New Approach to Formal Language Theory by Kolmogorov
  Complexity*][LiVitanyi1995]; text not inspected firsthand, so no theorem number or page is cited.
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]; text not inspected firsthand, so no section or theorem number is
  cited.
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of
  View*][CaludeHromkovic1997]; text not inspected firsthand, so no section or theorem number is
  cited.
-/

public section

namespace Cslib.Kolmogorov

open Cslib.BitString Encodable

private lemma primrec_rankEncode : Primrec rankEncode := by
  have hfold : ∀ w : List Bool, w.reverse.foldr Nat.bit 1 = rankDecode w + 1 := by
    intro w
    have hcons : ∀ u : List Bool, binaryValue (true :: u) = 2 ^ u.length + binaryValue u := by
      intro u
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u b ih =>
        rw [← List.cons_append, binaryValue_snoc, binaryValue_snoc, ih, List.length_append,
          List.length_singleton, pow_succ]
        omega
    have h1 : w.reverse.foldr Nat.bit 1 = binaryValue (true :: w) := by
      rw [binaryValue, ← List.foldr_reverse, List.reverse_cons, List.foldr_append]
      simp [← Nat.bit_val]
    have := Nat.one_le_two_pow (n := w.length)
    rw [h1, hcons, rankDecode]
    omega
  refine (Primrec.list_tail.comp (Primrec.list_reverse.comp
    (Turing.PartrecToTM2.primrec_bits.comp Primrec.succ))).of_eq fun r => ?_
  rw [Nat.succ_eq_add_one, ← rankDecode_rankEncode r, ← hfold, Nat.bits_foldr_bit_one]
  simp [rankDecode_rankEncode]

/-- The `m`-bit characteristic prefix of the left quotient `L.leftQuotient x`, listing membership
of `x ++ rankEncode i ∈ L` for `i = 0, …, m - 1`. -/
@[expose] noncomputable def leftQuotientPrefix (L : Language Bool) (x : List Bool) (m : ℕ) :
    List Bool :=
  open Classical in
  (List.range m).map fun i => decide (x ++ rankEncode i ∈ L)

@[simp]
theorem length_leftQuotientPrefix (L : Language Bool) (x : List Bool) (m : ℕ) :
    (leftQuotientPrefix L x m).length = m := by
  simp [leftQuotientPrefix]

theorem getElem_leftQuotientPrefix (L : Language Bool) (x : List Bool) {m i : ℕ} (hi : i < m) :
    (leftQuotientPrefix L x m)[i]'(by rw [length_leftQuotientPrefix]; exact hi) =
      @decide (x ++ rankEncode i ∈ L) (Classical.propDecidable _) := by
  simp [leftQuotientPrefix]

/-- For a finite DFA and fixed state `q`, membership of `rankEncode i` in `M.acceptsFrom q` is
primitive recursive in `i`. -/
private lemma primrec_dfa_rankEncode {N : ℕ} (M : DFA Bool (Fin N))
    [DecidablePred (· ∈ M.accept)] (q : Fin N) :
    Primrec fun i : ℕ => decide (M.evalFrom q (rankEncode i) ∈ M.accept) := by
  have hstep : Primrec₂ fun (_ : List Bool) (p : Fin N × Bool) => M.step p.1 p.2 :=
    Primrec₂.mk ((Primrec.dom_finite fun p : Fin N × Bool => M.step p.1 p.2).comp Primrec.snd)
  exact ((Primrec.dom_finite fun s : Fin N => decide (s ∈ M.accept)).comp
    ((Primrec.list_foldl Primrec.id (Primrec.const q) hstep).of_eq fun _ => rfl)).comp
    primrec_rankEncode

/-- Incompressibility contradiction: no injective map from a finset of size `≥ 2 ^ (c + 1)` can
land entirely in strings of conditional complexity `≤ c` given `m`. -/
private lemma not_injective_of_ecomplexity_le {α β : Type*} {m c : ℕ} {enc : β → ℕ}
    (henc : Function.Injective enc) {S : Finset α} (hcard : 2 ^ (c + 1) ≤ S.card)
    {f : α → β} (hinj : Set.InjOn f S)
    (hb : ∀ a ∈ S, (DescriptionMethod.condUniversal m).ecomplexity (enc (f a)) ≤ c) :
    False :=
  not_le_of_gt ((DescriptionMethod.condUniversal m).encard_setOf_ecomplexity_le_lt henc c) <|
    calc (2 ^ (c + 1) : ℕ∞)
        ≤ (S : Set α).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast hcard
      _ = (f '' (S : Set α)).encard := hinj.encard_image.symm
      _ ≤ _ := Set.encard_le_encard fun _ ⟨a, ha, hfa⟩ => hfa ▸ hb a ha

/-- **Kolmogorov-complexity characterization of regular languages** [LiVitanyi1995]
[LiVitanyi2019] [CaludeHromkovic1997].
A binary language `L` is regular if and only if there is a constant `c` bounding the conditional
Kolmogorov complexity `C(leftQuotientPrefix L x m | m)` uniformly over all prefixes `x` and
prefix lengths `m`. -/
theorem isRegular_iff_exists_condComplexity_leftQuotientPrefix_le (L : Language Bool) :
    L.IsRegular ↔
      ∃ c : ℕ, ∀ (x : List Bool) (m : ℕ),
        (DescriptionMethod.condUniversal m).ecomplexity
          (Encodable.encode (leftQuotientPrefix L x m)) ≤ c := by
  classical
  constructor
  · rintro ⟨Q, hQ, M, rfl⟩
    obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
    let M' : DFA Bool (Fin N) := M.reindex e
    have hq_bound : ∀ q : Fin N, ∃ c : ℕ, ∀ m : ℕ,
        (DescriptionMethod.condUniversal m).ecomplexity
          (Encodable.encode ((List.range m).map fun i =>
            decide (M'.evalFrom q (rankEncode i) ∈ M'.accept))) ≤ c := by
      intro q
      have hmap : Primrec fun m : ℕ => Encodable.encode ((List.range m).map fun i =>
          decide (M'.evalFrom q (rankEncode i) ∈ M'.accept)) :=
        Primrec.encode.comp (Primrec.list_map Primrec.list_range
          (Primrec₂.mk ((primrec_dfa_rankEncode M' q).comp Primrec.snd)))
      obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_condUniversal_le_of_partrec₂
        (f := fun (m : ℕ) (_ : List Bool) =>
          (Part.some (Encodable.encode ((List.range m).map fun i =>
            decide (M'.evalFrom q (rankEncode i) ∈ M'.accept))) : Part ℕ))
        (hmap.to_comp.comp Computable.fst).partrec
      exact ⟨c, fun m => by simpa using hc m [] _ (Part.mem_some _)⟩
    choose f hf using hq_bound
    refine ⟨Finset.univ.sup f, fun x m => ?_⟩
    have hpref : leftQuotientPrefix M.accepts x m = (List.range m).map fun i =>
        decide (M'.evalFrom (M'.eval x) (rankEncode i) ∈ M'.accept) := by
      rw [← M.accepts_reindex e, leftQuotientPrefix]
      exact List.map_congr_left fun i _ => by
        rw [decide_eq_decide, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    exact hpref ▸ (hf (M'.eval x) m).trans (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _)))
  · rintro ⟨c, hc⟩
    apply Language.IsRegular.of_finite_range_leftQuotient
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ (c + 1))
    choose rep hrep using fun s : S => hS_sub s.property
    have hdist : ∀ s₁ s₂ : S, s₁ ≠ s₂ →
        ∃ w : List Bool, ¬ (rep s₁ ++ w ∈ L ↔ rep s₂ ++ w ∈ L) := fun s₁ s₂ hne => by
      by_contra! hall
      exact hne (Subtype.ext ((hrep s₁).symm.trans ((Set.ext hall).trans (hrep s₂))))
    let wit (p : S × S) : List Bool := if h : p.1 ≠ p.2 then (hdist p.1 p.2 h).choose else []
    let m : ℕ := (Finset.univ.sup fun p : S × S => rankDecode (wit p)) + 1
    refine not_injective_of_ecomplexity_le Encodable.encode_injective
      (S := (Finset.univ : Finset S)) (by simp [hS_card])
      (f := fun s : S => leftQuotientPrefix L (rep s) m) (fun s₁ _ s₂ _ heq => ?_)
      (fun s _ => hc (rep s) m)
    by_contra hne
    have hk : rankDecode (wit (s₁, s₂)) < m := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p : S × S => rankDecode (wit p)) (Finset.mem_univ (s₁, s₂)))
    have hget : (leftQuotientPrefix L (rep s₁) m)[rankDecode (wit (s₁, s₂))]'(by simp [hk]) =
        (leftQuotientPrefix L (rep s₂) m)[rankDecode (wit (s₁, s₂))]'(by simp [hk]) := by congr 1
    rw [getElem_leftQuotientPrefix L (rep s₁) hk, getElem_leftQuotientPrefix L (rep s₂) hk,
      rankEncode_rankDecode] at hget
    have hw : ¬ (rep s₁ ++ wit (s₁, s₂) ∈ L ↔ rep s₂ ++ wit (s₁, s₂) ∈ L) := by
      simpa only [wit, dite_eq_left hne] using (hdist s₁ s₂ hne).choose_spec
    exact hw (by simpa only [decide_eq_decide] using hget)

/-- **Li–Vitányi Kolmogorov incompressibility criterion for regular languages** [LiVitanyi1995]
[LiVitanyi2019] [CaludeHromkovic1997].
If `L` is a regular binary language, there exists a constant `c : ℕ` such that for every prefix `x`
and every `n`, if `y` is the `n`-th word (0-indexed in `rankEncode` shortlex order) in the left
quotient `L.leftQuotient x`, then `(condUniversal n).ecomplexity (rankDecode y) ≤ c`. -/
theorem IsRegular.exists_condComplexity_nth_leftQuotient_le {L : Language Bool} (hL : L.IsRegular) :
    ∃ c : ℕ, ∀ (x y : List Bool) (n : ℕ),
      x ++ y ∈ L →
      (open Classical in
        ((Finset.range (rankDecode y)).filter fun j => x ++ rankEncode j ∈ L).card = n) →
      (DescriptionMethod.condUniversal n).ecomplexity (rankDecode y) ≤ c := by
  classical
  obtain ⟨Q, hQ, M, rfl⟩ := hL
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M' : DFA Bool (Fin N) := M.reindex e
  have hq_bound : ∀ q : Fin N, ∃ c : ℕ, ∀ (n k : ℕ),
      M'.evalFrom q (rankEncode k) ∈ M'.accept →
      ((Finset.range k).filter fun j => M'.evalFrom q (rankEncode j) ∈ M'.accept).card = n →
      (DescriptionMethod.condUniversal n).ecomplexity k ≤ c := by
    intro q
    let pred : ℕ → Bool := fun i => decide (M'.evalFrom q (rankEncode i) ∈ M'.accept)
    have hpred : Primrec pred := primrec_dfa_rankEncode M' q
    have hcount : Primrec fun i : ℕ => ((Finset.range i).filter fun j => pred j = true).card := by
      refine (Primrec.list_sum (Primrec.list_map Primrec.list_range
        (Primrec₂.mk (f := fun (_ j : ℕ) => bif pred j then 1 else 0)
          (Primrec.cond (hpred.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))))).of_eq
        fun i => ?_
      rw [Finset.card_filter, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      simp [Bool.cond_eq_ite]
    let test (n : ℕ) : ℕ →. Bool := fun i =>
      Part.some (pred i && decide (((Finset.range i).filter fun j => pred j = true).card = n))
    have hsearch : Partrec₂ fun (n : ℕ) (_ : List Bool) => Nat.rfind (test n) :=
      Partrec.rfind (Primrec.and.comp (hpred.comp Primrec.snd)
        (Primrec.eq.decide.comp (hcount.comp Primrec.snd)
          (Primrec.fst.comp Primrec.fst))).to_comp.partrec
    obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_condUniversal_le_of_partrec₂ hsearch
    refine ⟨c, fun n k hk hcnt => ?_⟩
    have hcnt' : ((Finset.range k).filter fun m => pred m = true).card = n := by
      simpa [pred] using hcnt
    have hmem : k ∈ Nat.rfind (test n) := Nat.mem_rfind.mpr
      ⟨by simp [test, pred, hk, hcnt], fun {j} hjk => by
      dsimp only [test]
      rw [Part.mem_some_iff, eq_comm, Bool.and_eq_false_iff]
      by_cases hj : pred j = true
      · right
        rw [decide_eq_false_iff_not]
        have hlt : ((Finset.range j).filter (fun m => pred m = true)).card <
            ((Finset.range k).filter (fun m => pred m = true)).card :=
          Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun m hm => by
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
            exact ⟨lt_trans hm.1 hjk, hm.2⟩).mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hj⟩, by simp⟩
        omega
      · exact Or.inl (Bool.eq_false_iff.mpr hj)⟩
    simpa using hc n [] k hmem
  choose f hf using hq_bound
  refine ⟨Finset.univ.sup f, fun x y n hxy hcnt => ?_⟩
  have hiff (w : List Bool) : x ++ w ∈ M.accepts ↔ M'.evalFrom (M'.eval x) w ∈ M'.accept := by
    rw [← M.accepts_reindex e, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  exact (hf (M'.eval x) n (rankDecode y) (by rwa [rankEncode_rankDecode, ← hiff])
    (by simpa only [hiff] using hcnt)).trans (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _)))

-- Concrete boundary witness: `{false^k ++ true^k | k : ℕ}` is not regular via
-- `IsRegular.exists_condComplexity_nth_leftQuotient_le` and incompressibility.
private example :
    let L : Language Bool := {w | ∃ k : ℕ, w = List.replicate k false ++ List.replicate k true}
    ¬ L.IsRegular := by
  classical
  intro L hreg
  obtain ⟨c, hc⟩ := IsRegular.exists_condComplexity_nth_leftQuotient_le hreg
  refine not_injective_of_ecomplexity_le rankEquiv.symm.injective (m := 0) (c := c)
    (S := Finset.range (2 ^ (c + 1))) (by simp)
    (f := fun m : ℕ => List.replicate m true)
    (fun a _ b _ h => by simpa using congrArg List.length h) fun m _ => ?_
  let x := List.replicate (m + 1) false ++ [true]
  let y := List.replicate m true
  have huniq : ∀ z : List Bool, x ++ z ∈ L → z = y := by
    rintro z ⟨k, hk⟩
    have hlen_f : k = m + 1 := by
      have htake := congrArg (List.takeWhile (· == false)) hk
      have h2 : (List.replicate k false ++ List.replicate k true).takeWhile (· == false) =
          List.replicate k false := by cases k <;> simp [List.replicate_succ]
      rw [show (x ++ z).takeWhile (· == false) = List.replicate (m + 1) false by simp [x],
        h2] at htake
      simpa using congrArg List.length htake.symm
    subst hlen_f
    simp only [x, y, List.append_assoc, List.replicate_succ, List.cons_append,
      List.nil_append] at hk ⊢
    exact (List.cons.inj (List.append_cancel_left (List.cons.inj hk).2)).2
  refine hc x y 0 ⟨m + 1, by simp [x, y, List.replicate_succ, List.append_assoc]⟩ ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj hmem
  exact (Finset.mem_range.mp hj).ne
    ((rankDecode_rankEncode j).symm.trans (congrArg rankDecode (huniq _ hmem)))

end Cslib.Kolmogorov
