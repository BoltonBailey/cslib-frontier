/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.HittingSet
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Foundations.LinearAlgebra.IsolatedBasis
public import Mathlib.Data.Finsupp.Weight
import CslibFrontier.Foundations.Data.Bracketing
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.WeightSubstitution
import CslibFrontier.Foundations.NumberTheory.ModularWeights
import Mathlib.NumberTheory.Bertrand

/-!
# Finite hitting sets for read-once oblivious branching programs

This module proves a finite hitting-set step toward black-box polynomial identity testing. Over a
field of characteristic zero, the set `roabpHittingSet F n w δ` of quasipolynomial cardinality
hits every nonzero polynomial computed by a width-`w` read-once oblivious branching program in some
order on `n` variables, with univariate layers of degree at most `δ`. The set is independent of the
variable order.

The construction proceeds in three stages following [AgrawalGurjarKorwarSaxena2015, §3]:

1. **Segment coefficients (`monomialsLE`, `segmentCoeff`):** for a list `L` of variables,
   `monomialsLE L δ` is the set of exponent vectors supported in `L` with entries at most `δ`, and
   `segmentCoeff M L m` is the product of the layer coefficient matrices along `L`
   (`monomialsLE_append`, `segmentCoeff_append_add`).
2. **Basis-isolating weights (`levelWeight`, `exists_isolating_weight`):** along a balanced
   bracketing of `l` of height at most `⌈lg n⌉` (`Cslib.Bracketing.exists_leaves_eq`), adding
   modular weights `Cslib.modWeight p a` one level at a time for a single prime `p > 2 n² w⁸ + δ`
   isolates at most `w²` monomials among `segmentCoeff M l` (`Cslib.Isolates`, adapting
   [AgrawalGurjarKorwarSaxena2015, Lemma 8]).
3. **Hitting set (`roabpPrime`, `roabpHittingSet`):** applying
   `Cslib.ForMathlib.MvPolynomial.aeval_X_pow_ne_zero_of_isolates`
   ([AgrawalGurjarKorwarSaxena2015, Lemma 6]) turns
   an isolating weight into a nonzero univariate polynomial in `τ`, evaluated on the first
   `n δ (B + p) ^ ⌈lg n⌉ + 1` points (`isHittingSet_roabpHittingSet`, `card_roabpHittingSet_le`,
   `roabpPrime_le`). This module defines the finite set noncomputably; the computable,
   quasipolynomial-time generator of [AgrawalGurjarKorwarSaxena2015, Theorem 1] is in
   `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABPGenerator.lean`.

## Main definitions

* `monomialsLE`, `segmentCoeff`: segment exponent vectors and coefficient matrix products.
* `levelWeight`: modular-weight composition along a list of parameters.
* `roabpPrime`, `roabpHittingSet`: the prime bound and the quasipolynomial hitting set.

## Main results

* `monomialsLE_append`, `segmentCoeff_append_add`, `weight_le_of_mem_monomialsLE`: product
  structure of segment monomials and coefficients.
* `exists_isolating_weight`, `levelWeight_le`: existence and bound for basis-isolating weights.
* `isHittingSet_roabpHittingSet`: correctness of the finite set for univariate layers in
  characteristic zero.
* `card_roabpHittingSet_le`, `roabpPrime_le`: the size of the set.

## References

* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], arXiv:1406.7535v1, Theorem 1
  (p. 2; restated p. 11), §2 (pp. 5-7), and §3 (pp. 7-11: Lemma 6 on pp. 7-8, Lemma 8 on pp. 9-11)
-/

/-! ## Segment monomials and coefficient matrices -/

public section

open scoped Polynomial Pointwise

namespace Cslib.Circuits.Arithmetic

open Finset

variable {F : Type*} [Field F] {n w : ℕ}

open scoped Classical in
/-- The exponent vectors with entries at most `δ` that vanish outside the list `L`. -/
noncomputable def monomialsLE (L : List (Fin n)) (δ : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun i : Fin n => if i ∈ L then range (δ + 1) else {0}).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_monomialsLE {L : List (Fin n)} {δ : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ monomialsLE L δ ↔ (∀ i, m i ≤ δ) ∧ ∀ i ∉ L, m i = 0 := by
  classical
  simp only [monomialsLE, mem_map_equiv, Fintype.mem_piFinset, Equiv.symm_symm,
    Finsupp.equivFunOnFinite_apply]
  refine ⟨fun h => ⟨fun i => ?_,
    fun i hi => by simpa only [hi, ↓reduceIte, mem_singleton] using h i⟩, fun h i => ?_⟩
  · have hi := h i
    split_ifs at hi
    · exact Nat.lt_succ_iff.1 (mem_range.1 hi)
    · rw [mem_singleton.1 hi]
      exact Nat.zero_le δ
  · split_ifs with hL
    · exact mem_range.2 (Nat.lt_succ_of_le (h.1 i))
    · exact mem_singleton.2 (h.2 i hL)

/-- The monomials of two disjoint lists: sums of a monomial of each. -/
theorem monomialsLE_append {L₁ L₂ : List (Fin n)} (hd : L₁.Disjoint L₂) (δ : ℕ) :
    monomialsLE (L₁ ++ L₂) δ = monomialsLE L₁ δ + monomialsLE L₂ δ := by
  classical
  ext m
  rw [mem_add]
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := mem_monomialsLE.1 hm
    refine ⟨m.filter (· ∈ L₁), mem_monomialsLE.2 ⟨fun i => ?_, fun i hi => ?_⟩,
      m.filter (· ∉ L₁), mem_monomialsLE.2 ⟨fun i => ?_, fun i hi => ?_⟩,
      Finsupp.filter_add_filter_not m _⟩
    · by_cases hL : i ∈ L₁ <;> simp [hL, h1 i]
    · exact Finsupp.filter_apply_neg _ m hi
    · by_cases hL : i ∈ L₁ <;> simp [hL, h1 i]
    · by_cases hi1 : i ∈ L₁
      · exact Finsupp.filter_apply_neg _ m (not_not.2 hi1)
      · rw [Finsupp.filter_apply_pos _ m hi1]
        exact h2 i fun h => (List.mem_append.1 h).elim hi1 hi
  · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    obtain ⟨h1, h1'⟩ := mem_monomialsLE.1 hm₁
    obtain ⟨h2, h2'⟩ := mem_monomialsLE.1 hm₂
    refine mem_monomialsLE.2 ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [add_apply]
      by_cases hi : i ∈ L₁
      · simpa only [h2' i (hd hi), add_zero] using h1 i
      · simpa only [h1' i hi, zero_add] using h2 i
    · rw [add_apply, h1' i fun h => hi (List.mem_append_left _ h),
        h2' i fun h => hi (List.mem_append_right _ h)]

/-- The product of the coefficient matrices of the layers of the list `L` at the exponents of
`m`: the coefficient of the monomial `m` in the product of the layers, as a matrix. -/
@[expose] def segmentCoeff (M : Fin n → Matrix (Fin w) (Fin w) F[X]) (L : List (Fin n))
    (m : Fin n →₀ ℕ) : Matrix (Fin w) (Fin w) F :=
  (L.map fun i => layerCoeff M i (m i)).prod

/-- The coefficient of a sum of monomials of two disjoint lists is the product of the
coefficients. -/
theorem segmentCoeff_append_add (M : Fin n → Matrix (Fin w) (Fin w) F[X]) {L₁ L₂ : List (Fin n)}
    (hd : L₁.Disjoint L₂) {δ : ℕ} {m₁ m₂ : Fin n →₀ ℕ} (hm₁ : m₁ ∈ monomialsLE L₁ δ)
    (hm₂ : m₂ ∈ monomialsLE L₂ δ) :
    segmentCoeff M (L₁ ++ L₂) (m₁ + m₂) = segmentCoeff M L₁ m₁ * segmentCoeff M L₂ m₂ := by
  rw [segmentCoeff, List.map_append, List.prod_append, segmentCoeff, segmentCoeff]
  congr 2
  · refine List.map_congr_left fun i hi => ?_
    rw [add_apply, (mem_monomialsLE.1 hm₂).2 i fun h => hd hi h, add_zero]
  · refine List.map_congr_left fun i hi => ?_
    rw [add_apply, (mem_monomialsLE.1 hm₁).2 i fun h => hd h hi, zero_add]

/-- The weight of a monomial of individual degree at most `δ`, for weights at most `N`. -/
theorem weight_le_of_mem_monomialsLE {L : List (Fin n)} {δ N : ℕ} {c : Fin n → ℕ}
    (hc : ∀ i, c i ≤ N) {m : Fin n →₀ ℕ} (hm : m ∈ monomialsLE L δ) :
    Finsupp.weight c m ≤ n * δ * N := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (c i)]
  calc ∑ i, m i • c i ≤ ∑ _i : Fin n, δ * N :=
        sum_le_sum fun i _ => Nat.mul_le_mul ((mem_monomialsLE.1 hm).1 i) (hc i)
    _ = n * δ * N := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- The weight for `B * c + c'` is `B` times the weight for `c` plus the weight for `c'`. -/
theorem weight_mul_add (B : ℕ) (c c' : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight (fun i => B * c i + c' i) m =
      B * Finsupp.weight c m + Finsupp.weight c' m := by
  simp only [Finsupp.weight_apply, Finsupp.sum, mul_sum, ← sum_add_distrib, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

end Cslib.Circuits.Arithmetic

end

/-! ## Basis-isolating weights along a bracketing -/

public section

open scoped Polynomial Pointwise

namespace Cslib.Circuits.Arithmetic

open Finset

variable {F : Type*} [Field F] {n w : ℕ}

/-- The weight of a list of parameters, the most recent level first: `1` for the empty list, and
`B` times the weight of the earlier levels plus the modular weight of the new parameter. -/
def levelWeight (p B : ℕ) : List ℕ → Fin n → ℕ
  | [] => fun _ => 1
  | a :: as => fun i => B * levelWeight p B as i + modWeight p a i

@[simp]
theorem levelWeight_nil (p B : ℕ) (i : Fin n) : levelWeight p B [] i = 1 := by rfl

@[simp]
theorem levelWeight_cons (p B a : ℕ) (as : List ℕ) (i : Fin n) :
    levelWeight p B (a :: as) i = B * levelWeight p B as i + a ^ (i.val + 1) % p := by rfl

theorem one_le_levelWeight {p B : ℕ} (hB : 0 < B) :
    ∀ (a : List ℕ) (i : Fin n), 1 ≤ levelWeight p B a i
  | [], _ => le_rfl
  | _ :: as, i => (Nat.mul_le_mul hB (one_le_levelWeight hB as i)).trans (Nat.le_add_right _ _)

/-- The weights of `h` levels are at most `(B + p) ^ h`. -/
theorem levelWeight_le {p B : ℕ} (hp : 0 < p) (hB : 0 < B) :
    ∀ (a : List ℕ) (i : Fin n), levelWeight p B a i ≤ (B + p) ^ a.length
  | [], _ => le_rfl
  | a :: as, i => by
    have h1 := one_le_levelWeight (p := p) hB as i
    have h2 := levelWeight_le hp hB as i
    have h3 := (modWeight_lt hp a i).le
    calc B * levelWeight p B as i + modWeight p a i
        ≤ B * levelWeight p B as i + p * levelWeight p B as i :=
          Nat.add_le_add_left (h3.trans (Nat.le_mul_of_pos_right _ h1)) _
      _ = (B + p) * levelWeight p B as i := (add_mul _ _ _).symm
      _ ≤ (B + p) * (B + p) ^ as.length := Nat.mul_le_mul_left _ h2
      _ = (B + p) ^ (a :: as).length := by rw [List.length_cons, pow_succ']

private theorem eq_of_mul_add_eq {B x y u v : ℕ} (hu : u < B) (hv : v < B)
    (h : B * x + u = B * y + v) : x = y ∧ u = v := by
  have hB : 0 < B := (Nat.zero_le u).trans_lt hu
  obtain rfl : x = y := by
    simpa [Nat.mul_add_div hB, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv] using congrArg (· / B) h
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem mul_add_lt_mul_add {B x x' u u' : ℕ} (hx : x' < x) (hu : u' < B) :
    B * x' + u' < B * x + u :=
  calc B * x' + u' < B * x' + B := Nat.add_lt_add_left hu _
    _ = B * (x' + 1) := (Nat.mul_succ _ _).symm
    _ ≤ B * x := Nat.mul_le_mul_left _ hx
    _ ≤ B * x + u := Nat.le_add_right _ _

variable {p δ : ℕ}

/-- The pairs of distinct monomials in `S l + S r` over the subtrees `node l r` of a bracketing
of height at most `h + 1`. -/
private noncomputable def levelPairs (S : Bracketing (Fin n) → Finset (Fin n →₀ ℕ))
    (h : ℕ) (t : Bracketing (Fin n)) : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) :=
  open scoped Classical in
  (t.subtrees.toFinset.filter fun s => s.height ≤ h + 1).biUnion fun s =>
    match s with
    | .node l r => (S l + S r).offDiag
    | .leaf _ => ∅

/-- The two halves of a subtree of a bracketing without repeated entries have disjoint
entries. -/
private theorem disjoint_leaves {t l r : Bracketing (Fin n)} (ht : t.leaves.Nodup)
    (hs : Bracketing.node l r ∈ t.subtrees) : l.leaves.Disjoint r.leaves :=
  List.disjoint_of_nodup_append
    ((Bracketing.sublist_leaves_of_mem_subtrees hs).nodup ht)

/-- Some weight of level `h` isolates at most `w ^ 2` monomials in the segment of every subtree
of height at most `h`. -/
private theorem exists_isolates_subtrees [Fact p.Prime] (hp : 2 * n * (w ^ 2) ^ 4 * n < p)
    (hδ : δ < p) (M : Fin n → Matrix (Fin w) (Fin w) F[X]) {t : Bracketing (Fin n)}
    (ht : t.leaves.Nodup) (h : ℕ) :
    ∃ a : List ℕ, a.length = h ∧ (∀ x ∈ a, x < p) ∧ ∀ s ∈ t.subtrees, s.height ≤ h →
      ∃ S : Finset (Fin n →₀ ℕ), S.card ≤ w ^ 2 ∧
        Isolates F (Finsupp.weight (levelWeight p (n * δ * p + 1) a))
          (segmentCoeff M s.leaves) (monomialsLE s.leaves δ) S := by
  classical
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hrank : Module.finrank F (Matrix (Fin w) (Fin w) F) = w ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  induction h with
  | zero =>
    refine ⟨[], rfl, fun x hx => absurd hx List.not_mem_nil, fun s _ hsh => ?_⟩
    cases s with
    | node l r => exact absurd hsh (Nat.succ_ne_zero _ ∘ Nat.le_zero.1)
    | leaf i =>
      have hwt : ∀ m ∈ monomialsLE [i] δ,
          Finsupp.weight (levelWeight p (n * δ * p + 1) []) m = m i := fun m hm => by
        rw [Finsupp.weight_apply, Finsupp.sum, sum_eq_single i (fun j _ hj => by
            rw [(mem_monomialsLE.1 hm).2 j (by simpa using hj), zero_smul])
          (fun hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul])]
        simp [levelWeight]
      have hinj : Set.InjOn (Finsupp.weight (levelWeight p (n * δ * p + 1) []))
          (↑(monomialsLE [i] δ) : Set (Fin n →₀ ℕ)) := fun m hm m' hm' hmm =>
        Finsupp.ext fun j => if hj : j = i then hj ▸ (hwt m hm).symm.trans (hmm.trans (hwt m' hm'))
          else ((mem_monomialsLE.1 hm).2 j (by simp [hj])).trans
            ((mem_monomialsLE.1 hm').2 j (by simp [hj])).symm
      obtain ⟨S, hS, hiso⟩ := exists_isolates_of_injOn (F := F) (D := segmentCoeff M [i]) hinj
      exact ⟨S, hS.trans_eq hrank, hiso⟩
  | succ h ih =>
    obtain ⟨a, hlen, hap, hS⟩ := ih
    choose! S hScard hSiso using hS
    set B := n * δ * p + 1 with hB
    set c := levelWeight (n := n) p B a with hc
    -- the pairs to separate
    set P := levelPairs S h t with hPdef
    have hTsub : ∀ {l r : Bracketing (Fin n)}, Bracketing.node l r ∈ t.subtrees →
        l.height ≤ h → r.height ≤ h →
        S l + S r ⊆ monomialsLE (l.leaves ++ r.leaves) δ := fun {l r} hs hl hr => by
      rw [monomialsLE_append (disjoint_leaves ht hs)]
      exact add_subset_add
        (hSiso l (Bracketing.mem_subtrees_of_node hs).1 hl).1
        (hSiso r (Bracketing.mem_subtrees_of_node hs).2 hr).1
    have hheight : ∀ {l r : Bracketing (Fin n)}, (Bracketing.node l r).height ≤ h + 1 →
        l.height ≤ h ∧ r.height ≤ h := fun hh => max_le_iff.1 (Nat.le_of_succ_le_succ hh)
    have hP : ∀ x ∈ P, x.1 ≠ x.2 ∧ (∀ i, x.1 i ≤ δ) ∧ ∀ i, x.2 i ≤ δ := fun x hx => by
      rcases mem_biUnion.1 hx with ⟨_ | ⟨l, r⟩, hs, hxs⟩
      · exact absurd hxs (notMem_empty x)
      · obtain ⟨hs₁, hs₂⟩ := mem_filter.1 hs
        obtain ⟨hx₁, hx₂, hne⟩ := mem_offDiag.1 hxs
        have hsub := hTsub (List.mem_toFinset.1 hs₁) (hheight hs₂).1 (hheight hs₂).2
        exact ⟨hne, (mem_monomialsLE.1 (hsub hx₁)).1, (mem_monomialsLE.1 (hsub hx₂)).1⟩
    have hPcard : P.card * n < p := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right n ?_) hp
      rw [hPdef, levelPairs]
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((w ^ 2) ^ 4) fun s hs => ?_).trans ?_)
      · rcases s with _ | ⟨l, r⟩
        · simp
        · obtain ⟨hs₁, hs₂⟩ := mem_filter.1 hs
          replace hs₁ := List.mem_toFinset.1 hs₁
          have hadd : (S l + S r).card ≤ w ^ 2 * w ^ 2 := card_add_le.trans (Nat.mul_le_mul
            (hScard l (Bracketing.mem_subtrees_of_node hs₁).1 (hheight hs₂).1)
            (hScard r (Bracketing.mem_subtrees_of_node hs₁).2 (hheight hs₂).2))
          exact (offDiag_card _).trans_le
            ((Nat.sub_le _ _).trans ((Nat.mul_le_mul hadd hadd).trans_eq (by ring)))
      · rw [smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
          ((List.toFinset_card_le _).trans ?_))
        have h1 := t.length_subtrees
        have h2 : t.leaves.length ≤ n := by simpa using ht.length_le_card
        omega
    obtain ⟨a', ha'p, hsep⟩ := exists_modWeight_separating hδ P hP hPcard
    set c' := levelWeight (n := n) p B (a' :: a) with hc'
    have hw' : ∀ m : Fin n →₀ ℕ, Finsupp.weight c' m =
        B * Finsupp.weight c m + Finsupp.weight (modWeight (n := n) p a') m :=
      fun m => weight_mul_add B c _ m
    have hsmall : ∀ {L : List (Fin n)} {m : Fin n →₀ ℕ}, m ∈ monomialsLE L δ →
        Finsupp.weight (modWeight (n := n) p a') m < B := fun hm =>
      Nat.lt_succ_of_le (weight_le_of_mem_monomialsLE (fun i => (modWeight_lt hpp a' i).le) hm)
    have htransfer : ∀ s ∈ t.subtrees, s.height ≤ h →
        Isolates F (Finsupp.weight c') (segmentCoeff M s.leaves) (monomialsLE s.leaves δ)
          (S s) := fun s hs hsh => by
      have hiso := hSiso s hs hsh
      exact hiso.mono_weight
        (fun m _ m' hm' hlt => by simpa only [hw'] using mul_add_lt_mul_add hlt (hsmall hm'))
        fun x hx y hy hxy => hiso.2.1 hx hy
          (eq_of_mul_add_eq (hsmall (hiso.1 hx)) (hsmall (hiso.1 hy)) (by rwa [hw', hw'] at hxy)).1
    refine ⟨a' :: a, by rw [List.length_cons, hlen], List.forall_mem_cons.2 ⟨ha'p, hap⟩,
      fun s hs hsh => ?_⟩
    rcases Nat.lt_or_ge s.height (h + 1) with hlt | hge
    · exact ⟨S s, hScard s hs (Nat.lt_succ_iff.1 hlt), htransfer s hs (Nat.lt_succ_iff.1 hlt)⟩
    · cases s with
      | leaf i => exact absurd hge (by simp [Bracketing.height])
      | node l r =>
        obtain ⟨hl, hr⟩ := hheight hsh
        have hd := disjoint_leaves ht hs
        have hinj : Set.InjOn (Finsupp.weight c')
            (↑(S l + S r) : Set (Fin n →₀ ℕ)) := fun x hx y hy hxy => by
          by_contra hne
          rw [hw', hw'] at hxy
          exact hsep (x, y) (mem_biUnion.2 ⟨.node l r,
            mem_filter.2 ⟨List.mem_toFinset.2 hs, hsh⟩, mem_offDiag.2 ⟨hx, hy, hne⟩⟩)
            (eq_of_mul_add_eq (hsmall (hTsub hs hl hr hx)) (hsmall (hTsub hs hl hr hy)) hxy).2
        obtain ⟨S', -, hcard, hiso⟩ := exists_isolates_add
          (htransfer l (Bracketing.mem_subtrees_of_node hs).1 hl)
          (htransfer r (Bracketing.mem_subtrees_of_node hs).2 hr)
          (D := segmentCoeff M (l.leaves ++ r.leaves))
          (fun m₁ hm₁ m₂ hm₂ => segmentCoeff_append_add M hd hm₁ hm₂) hinj
        exact ⟨S', hcard.trans_eq hrank, monomialsLE_append hd δ ▸ hiso⟩

/-- A finite univariate-layer adaptation of the weight construction in
[AgrawalGurjarKorwarSaxena2015, Lemma 8]. For a prime `p` above
`2 n² w⁸` and `δ`, some weight of at most `⌈lg n⌉` levels with parameters below `p` isolates a
set of monomials among the coefficient matrices of the layers `M`, of degree at most `δ`, read
in the order of a list without repetition. -/
theorem exists_isolating_weight [Fact p.Prime] (hp : 2 * n * (w ^ 2) ^ 4 * n < p) (hδ : δ < p)
    (M : Fin n → Matrix (Fin w) (Fin w) F[X]) {l : List (Fin n)} (hl : l.Nodup) :
    ∃ a : List ℕ, a.length ≤ Nat.clog 2 n ∧ (∀ x ∈ a, x < p) ∧ ∃ S : Finset (Fin n →₀ ℕ),
      Isolates F (Finsupp.weight (levelWeight p (n * δ * p + 1) a))
        (segmentCoeff M l) (monomialsLE l δ) S := by
  classical
  rcases eq_or_ne l [] with rfl | hne
  · refine ⟨[], Nat.zero_le _, fun x hx => absurd hx List.not_mem_nil, {0},
      singleton_subset_iff.2 (mem_monomialsLE.2 ⟨fun _ => Nat.zero_le _, fun _ _ => rfl⟩),
      by simp, fun m hm hm0 => (hm0 (mem_singleton.2
        (Finsupp.ext fun i => (mem_monomialsLE.1 hm).2 i List.not_mem_nil))).elim⟩
  · obtain ⟨t, rfl, hth⟩ := Bracketing.exists_leaves_eq l hne
    obtain ⟨a, hlen, hap, hS⟩ := exists_isolates_subtrees (F := F) hp hδ M hl t.height
    obtain ⟨S, -, hiso⟩ := hS t t.self_mem_subtrees le_rfl
    exact ⟨a, hlen.trans_le
      (hth.trans (Nat.clog_mono_right 2 (by simpa using hl.length_le_card))), hap, S, hiso⟩

end Cslib.Circuits.Arithmetic

end

/-! ## Quasipolynomial hitting sets for unknown-order ROABPs -/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (aeval_X_pow_ne_zero_of_isolates)

/-- The least prime above `2 n² w⁸ + δ`. -/
noncomputable def roabpPrime (n w δ : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 * n * (w ^ 2) ^ 4 * n + δ + 1))

theorem roabpPrime_prime (n w δ : ℕ) : (roabpPrime n w δ).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 * n * (w ^ 2) ^ 4 * n + δ + 1))).2

theorem lt_roabpPrime (n w δ : ℕ) : 2 * n * (w ^ 2) ^ 4 * n + δ < roabpPrime n w δ :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 * n * (w ^ 2) ^ 4 * n + δ + 1))).1

/-- `roabpPrime n w δ` is the least prime strictly above `2 n² w⁸ + δ`. -/
theorem roabpPrime_le_of_prime {n w δ q : ℕ} (hq : q.Prime)
    (hlt : 2 * n * (w ^ 2) ^ 4 * n + δ < q) : roabpPrime n w δ ≤ q :=
  Nat.find_min' _ ⟨hlt, hq⟩

/-- By Bertrand's postulate the prime is at most `2 (2 n² w⁸ + δ + 1)`. -/
theorem roabpPrime_le (n w δ : ℕ) :
    roabpPrime n w δ ≤ 2 * (2 * n * (w ^ 2) ^ 4 * n + δ + 1) := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul
    (2 * n * (w ^ 2) ^ 4 * n + δ + 1) (Nat.succ_ne_zero _)
  exact (Nat.find_min' _ ⟨hlt.le, hq⟩).trans hle

open scoped Classical in
/-- The lists of at most `L` parameters below `p`. -/
noncomputable def levelLists (p L : ℕ) : Finset (List ℕ) :=
  (range (L + 1)).biUnion fun k =>
    (Fintype.piFinset fun _ : Fin k => range p).image List.ofFn

theorem mem_levelLists {p L : ℕ} {a : List ℕ} :
    a ∈ levelLists p L ↔ a.length ≤ L ∧ ∀ x ∈ a, x < p := by
  classical
  refine ⟨fun h => ?_, fun ⟨hlen, ha⟩ => mem_biUnion.2 ⟨a.length,
    mem_range.2 (Nat.lt_succ_of_le hlen), mem_image.2 ⟨fun i => a.get i,
      Fintype.mem_piFinset.2 fun i => mem_range.2 (ha _ (a.get_mem i)),
      List.ofFn_get a⟩⟩⟩
  rcases mem_biUnion.1 h with ⟨k, hk, hmem⟩
  rcases mem_image.1 hmem with ⟨f, hf, rfl⟩
  refine ⟨by simpa only [List.length_ofFn] using Nat.lt_succ_iff.1 (mem_range.1 hk), fun x hx => ?_⟩
  rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
  exact mem_range.1 (Fintype.mem_piFinset.1 hf i)

theorem card_levelLists_le (p L : ℕ) (hp : 0 < p) : (levelLists p L).card ≤ (L + 1) * p ^ L := by
  classical
  have hcount := card_biUnion_le_card_mul (range (L + 1))
    (fun k => (Fintype.piFinset fun _ : Fin k => range p).image List.ofFn) (p ^ L) fun k hk => by
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right hp (Nat.lt_succ_iff.1 (mem_range.1 hk))
  simpa only [levelLists, card_range] using hcount

variable (F : Type*) [Field F] (n w δ : ℕ)

open scoped Classical in
/-- The hitting set for read-once oblivious branching programs of width `w` in `n` variables
with layers of degree at most `δ`: the points `(τ ^ c i)` for the weights `c` of at most
`⌈lg n⌉` levels with parameters below `p = roabpPrime n w δ` and base `B = n δ p + 1`, and
`τ = 0, …, n δ (B + p) ^ ⌈lg n⌉`. -/
noncomputable def roabpHittingSet : Finset (Fin n → F) :=
  (levelLists (roabpPrime n w δ) (Nat.clog 2 n) ×ˢ
    range (n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1)).image
    fun x i => (x.2 : F) ^ levelWeight (roabpPrime n w δ) (n * δ * roabpPrime n w δ + 1) x.1 i

variable {F n w δ}

/-- Exact membership characterization of `roabpHittingSet F n w δ`. -/
theorem mem_roabpHittingSet {v : Fin n → F} :
    v ∈ roabpHittingSet F n w δ ↔
      ∃ a : List ℕ, a.length ≤ Nat.clog 2 n ∧ (∀ x ∈ a, x < roabpPrime n w δ) ∧
        ∃ τ < n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1,
          v = fun i => (τ : F) ^ levelWeight (roabpPrime n w δ)
            (n * δ * roabpPrime n w δ + 1) a i := by
  classical
  simp only [roabpHittingSet, mem_image, mem_product, mem_levelLists, mem_range, Prod.exists]
  exact ⟨fun ⟨a, τ, ⟨⟨hlen, ha⟩, hτ⟩, hv⟩ => ⟨a, hlen, ha, τ, hτ, hv.symm⟩,
    fun ⟨a, hlen, ha, τ, hτ, hv⟩ => ⟨a, τ, ⟨⟨hlen, ha⟩, hτ⟩, hv.symm⟩⟩

/-- The monomials of a branching program with layers of degree at most `δ` have individual
degree at most `δ` and only variables of the program. -/
private theorem support_roabpProd_subset {M : Fin n → Matrix (Fin w) (Fin w) F[X]}
    (hM : ∀ i s t, (M i s t).natDegree ≤ δ) {l : List (Fin n)} (hl : l.Nodup) (s t : Fin w) :
    (roabpProd M l s t).support ⊆ monomialsLE l δ := fun m hm => by
  have hm0 (i) (hi : i ∉ l) : m i = 0 := by
    by_contra hne
    exact mem_support_iff.1 hm (coeff_roabpProd_eq_zero M l hi hne s t)
  refine mem_monomialsLE.2 ⟨fun i => ?_, hm0⟩
  by_contra! hlt
  have hil : i ∈ l := by
    by_contra hil
    exact absurd (hm0 i hil ▸ hlt) (Nat.not_lt_zero _)
  refine mem_support_iff.1 hm ?_
  rw [coeff_roabpProd M hl m hm0, List.prod_eq_zero (List.mem_map.2 ⟨i, hil, ?_⟩)]
  · rfl
  · ext s' t'
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hM i s' t').trans_lt hlt)

private theorem totalDegree_le_of_support_subset_monomialsLE {f : MvPolynomial (Fin n) F}
    {l : List (Fin n)} (hf : f.support ⊆ monomialsLE l δ) : f.totalDegree ≤ n * δ :=
  Finset.sup_le fun _ hm => by
    simpa [Finsupp.weight_apply] using
      weight_le_of_mem_monomialsLE (c := fun _ => 1) (N := 1) (fun _ => le_rfl) (hf hm)

/-- Correctness of the finite hitting set for ROABPs in an unknown order. Over a field of
characteristic zero, `roabpHittingSet F n w δ` hits every nonzero polynomial in `n` variables
computed by a read-once oblivious branching program of width `w` in some order of the variables,
with univariate layers of degree at most `δ`. -/
theorem isHittingSet_roabpHittingSet [CharZero F] :
    IsHittingSet (roabpHittingSet F n w δ) {f | IsROABP w δ f} := by
  classical
  rintro f ⟨l, M, s, t, hl, hM, rfl⟩ hf0
  set p := roabpPrime n w δ
  have : Fact p.Prime := ⟨roabpPrime_prime n w δ⟩
  have hpp : 0 < p := (roabpPrime_prime n w δ).pos
  set B := n * δ * p + 1
  obtain ⟨a, hlen, hap, S, hiso⟩ := exists_isolating_weight (F := F) (p := p) (δ := δ)
    ((Nat.le_add_right _ δ).trans_lt (lt_roabpPrime n w δ))
    ((Nat.le_add_left δ _).trans_lt (lt_roabpPrime n w δ)) M hl
  set c := levelWeight (n := n) p B a
  have hsupp := support_roabpProd_subset (F := F) hM hl s t
  have hne : aeval (fun i => (Polynomial.X : F[X]) ^ c i) (roabpProd M l s t) ≠ 0 :=
    aeval_X_pow_ne_zero_of_isolates hiso (Matrix.entryLinearMap F F s t) hsupp
      (fun m hm => coeff_roabpProd M hl m (mem_monomialsLE.1 hm).2 s t) hf0
  have hdeg : (aeval (fun i => (Polynomial.X : F[X]) ^ c i) (roabpProd M l s t)).natDegree <
      n * δ * (B + p) ^ Nat.clog 2 n + 1 :=
    Nat.lt_succ_of_le ((natDegree_aeval_le_mul (k := (B + p) ^ Nat.clog 2 n) (fun i => by
      rw [Polynomial.natDegree_X_pow]
      exact (levelWeight_le hpp (Nat.succ_pos _) a i).trans
        (Nat.pow_le_pow_right (Nat.succ_le_of_lt (Nat.add_pos_right _ hpp)) hlen)) _).trans
      (Nat.mul_le_mul_right _ (totalDegree_le_of_support_subset_monomialsLE hsupp)))
  by_contra hall
  refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((range (n * δ * (B + p) ^ Nat.clog 2 n + 1)).image fun k : ℕ => (k : F)) (fun x hx => ?_)
    (by rwa [card_image_of_injective _ Nat.cast_injective, card_range]))
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
  rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
  exact not_ne_iff.1 fun hne' => hall ⟨fun i => (k : F) ^ c i,
    mem_image.2 ⟨(a, k), mem_product.2 ⟨mem_levelLists.2 ⟨hlen, hap⟩, hk⟩, rfl⟩,
    by simpa using hne'⟩

variable (F n w δ) in
/-- The hitting set has at most `(⌈lg n⌉ + 1) p ^ ⌈lg n⌉ (n δ (B + p) ^ ⌈lg n⌉ + 1)` points,
with `p = roabpPrime n w δ ≤ 2 (2 n² w⁸ + δ + 1)` and `B = n δ p + 1`: quasipolynomial in `n`,
`w` and `δ`. -/
theorem card_roabpHittingSet_le :
    (roabpHittingSet F n w δ).card ≤
      (Nat.clog 2 n + 1) * roabpPrime n w δ ^ Nat.clog 2 n *
        (n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1) := by
  classical
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ (card_levelLists_le _ _ (roabpPrime_prime n w δ).pos)

end Cslib.Circuits.Arithmetic

end
