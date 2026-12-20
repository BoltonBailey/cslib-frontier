/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BondyChvatal
public import Mathlib.Data.Multiset.Sort

import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Tactic.Lemma

/-!
# Chvátal's Degree-Sequence Theorem and Extremal Non-Hamiltonian Graphs

Zero-`Real` formalization of Chvátal's (1972) exact degree-sequence criterion for Hamiltonicity
via the Bondy–Chvátal closure, paired with Chvátal's extremal non-Hamiltonian graphs
`(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` witnessing exact sharpness.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.sortedDegrees`: computable nondecreasing sorted degree
  sequence of a finite simple graph.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph`: Chvátal's extremal
  non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_degree_sequence_isHamiltonian`: Chvátal's
  exact degree-sequence theorem, showing `bondyChvatalClosure G = ⊤` and `G.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph_sharp`: exact sorted degree
  sequence and non-Hamiltonicity of `chvatalExtremalGraph n m` for `1 ≤ m` and `2 * m < n`.

## Implementation notes

The sorted degree sequence `sortedDegrees G` is defined computably via `Multiset.sort (· ≤ ·)`.
Its key interface lemma `sortedDegrees_le_iff` translates `sortedDegrees G i ≤ t` directly into a
threshold count `i.val < #{v | G.degree v ≤ t}`, which simultaneously yields graph monotonicity
(`sortedDegrees_mono_graph`), the extremal pair argument in Chvátal's theorem, and the exact degree
profile of `chvatalExtremalGraph`.

## References

* V. Chvátal, *On Hamilton's ideals*, J. Combin. Theory Ser. B **12** (1972), no. 2, 163–168.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

universe u

/-! ### Sorted degree sequence and Chvátal's theorem -/

section SortedDegrees

variable {V : Type u} [Fintype V]

/-- Computable nondecreasing sorted degree sequence of `G`. -/
@[expose] def sortedDegrees
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) : ℕ :=
  (((Finset.univ : Finset V).val.map fun v => G.degree v).sort (· ≤ ·)).get
    ⟨i.val, by
      rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
      exact i.isLt⟩

private lemma list_pairwise_le_get_le_iff_lt_countP {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (t : ℕ) (i : Fin L.length) :
    L.get i ≤ t ↔ i.val < L.countP (fun x => decide (x ≤ t)) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsort
    by_cases hat : a ≤ t
    · cases i using Fin.cases with
      | zero => simp [hat]
      | succ j => simpa [hat, List.get_eq_getElem] using ih hsort.2 j
    · have hall : ∀ x ∈ a :: tl, ¬ x ≤ t :=
        List.forall_mem_cons.mpr ⟨hat, fun x hx hxt => hat ((hsort.1 x hx).trans hxt)⟩
      rw [List.countP_eq_zero.mpr fun x hx => by simpa using hall x hx]
      exact iff_of_false (hall _ (List.get_mem _ i)) (Nat.not_lt_zero _)

private lemma sortedDegrees_le_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) (t : ℕ) :
    sortedDegrees G i ≤ t ↔ i.val < (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
  let m : Multiset ℕ := (Finset.univ : Finset V).val.map fun v => G.degree v
  have hcount : (m.sort (· ≤ ·)).countP (fun x => decide (x ≤ t)) =
      (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
    rw [List.countP_eq_length_filter, ← Multiset.coe_card, ← Multiset.filter_coe,
      Multiset.sort_eq]
    simp only [m, Multiset.filter_map, Multiset.card_map, Finset.filter_val, Finset.card_def]
    rfl
  simpa only [sortedDegrees, hcount] using
    list_pairwise_le_get_le_iff_lt_countP (Multiset.pairwise_sort m (· ≤ ·)) t
      ⟨i.val, by
        rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
        exact i.isLt⟩

private lemma sortedDegrees_mono_graph
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (i : Fin (Fintype.card V)) :
    sortedDegrees G i ≤ sortedDegrees H i := by
  rw [sortedDegrees_le_iff]
  refine ((sortedDegrees_le_iff H i _).mp le_rfl).trans_le (Finset.card_le_card fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact (G.degree_le_of_le hle).trans hv

/-- **Chvátal's degree-sequence theorem** (Chvátal 1972; exact locators not verified offline):
under Chvátal's implication on the sorted degree sequence, `bondyChvatalClosure G = ⊤` and `G` is
Hamiltonian. -/
theorem chvatal_degree_sequence_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hchv : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees G ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees G ⟨Fintype.card V - 1 - m, by omega⟩) :
    bondyChvatalClosure G = ⊤ ∧ G.IsHamiltonian := by
  set H := bondyChvatalClosure G with hHdef
  have hGH : G ≤ H := le_bondyChvatalClosure G
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  have hchvH : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees H ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees H ⟨Fintype.card V - 1 - m, by omega⟩ :=
    fun m hm1 hm2 hle =>
      (hchv m hm1 hm2 ((sortedDegrees_mono_graph hGH _).trans hle)).trans
        (sortedDegrees_mono_graph hGH _)
  have htop : H = ⊤ := by
    by_contra hne
    set n := Fintype.card V
    let nonAdj : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
    have hnonempty : nonAdj.Nonempty := by
      by_contra hempty
      apply hne
      ext x y
      simp only [SimpleGraph.top_adj]
      exact ⟨H.ne_of_adj, fun hxy => by_contra fun hnot =>
        hempty ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hnot⟩⟩⟩
    obtain ⟨⟨u0, v0⟩, hp, hmax⟩ :=
      Finset.exists_max_image nonAdj (fun p => H.degree p.1 + H.degree p.2) hnonempty
    simp only [nonAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmax0 (x y : V) (hxy : x ≠ y) (hnot : ¬ H.Adj x y) :
        H.degree x + H.degree y ≤ H.degree u0 + H.degree v0 :=
      hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hnot⟩)
    obtain ⟨u, v, huv, hnotuv, hduv, hmax'⟩ : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧
        H.degree u ≤ H.degree v ∧
        ∀ x y : V, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y ≤ H.degree u + H.degree v := by
      rcases le_total (H.degree u0) (H.degree v0) with h | h
      · exact ⟨u0, v0, hp.1, hp.2, h, hmax0⟩
      · refine ⟨v0, u0, hp.1.symm, fun ha => hp.2 ha.symm, h, fun x y hxy hn => ?_⟩
        have := hmax0 x y hxy hn
        omega
    have hsumlt : H.degree u + H.degree v < n := hfix u v huv hnotuv
    set m := H.degree u
    by_cases hm0 : m = 0
    · have hle1 : sortedDegrees H ⟨0, by omega⟩ ≤ 1 := by
        rw [sortedDegrees_le_iff]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩⟩
      have hge := hchvH 1 le_rfl (by omega) hle1
      have hno_u : ∀ w : V, u ∉ H.neighborFinset w := fun w hw => by
        have hpos : 0 < (H.neighborFinset u).card :=
          Finset.card_pos.mpr
            ⟨w, (H.mem_neighborFinset u w).mpr ((H.mem_neighborFinset w u).mp hw).symm⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
        omega
      have hall : Finset.univ.filter (fun w : V => H.degree w ≤ n - 2) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro w _
        by_cases hwu : w = u
        · subst hwu
          omega
        · have hsub : H.neighborFinset w ⊆ (Finset.univ.erase w).erase u := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hno_u w (h ▸ hx), Finset.mem_erase.mpr
              ⟨(H.ne_of_adj ((H.mem_neighborFinset w x).mp hx)).symm, Finset.mem_univ x⟩⟩
          simpa only [SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hwu, Finset.mem_univ u⟩),
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Nat.sub_sub] using
            Finset.card_le_card hsub
      have hsd := (sortedDegrees_le_iff H ⟨Fintype.card V - 1 - 1, by omega⟩ (n - 2)).mpr (by
        rw [hall, Finset.card_univ]
        omega)
      omega
    · have hsub1 : (Finset.univ.erase v \ H.neighborFinset v) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ m) := fun w hw => by
        rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have := hmax' w v hw.1.1 (fun h => hw.2 h.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      have hnbsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr
          ⟨(H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard1 : m ≤ (Finset.univ.filter fun w : V => H.degree w ≤ m).card := by
        have hsdiff := Finset.card_sdiff_add_card_eq_card hnbsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
        have := Finset.card_le_card hsub1
        omega
      have hsd2 := hchvH m (by omega) (by omega)
        ((sortedDegrees_le_iff ..).mpr (show m - 1 < _ by omega))
      have hsub2 : (Finset.univ \ H.neighborFinset u) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ n - 1 - m) := fun w hw => by
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        by_cases hwu : w = u
        · subst hwu
          omega
        · have := hmax' u w (Ne.symm hwu) hw.2
          omega
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.neighborFinset u))
      rw [Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
      have hle2 := Finset.card_le_card hsub2
      have hsd_le := (sortedDegrees_le_iff H ⟨Fintype.card V - 1 - m, by omega⟩ (n - 1 - m)).mpr
        (show Fintype.card V - 1 - m < _ by omega)
      omega
  refine ⟨htop, ?_⟩
  rw [hiff, ← hHdef, htop]
  exact SimpleGraph.isHamiltonian_top hcard

end SortedDegrees

/-! ### Chvátal's extremal non-Hamiltonian graphs -/

section ChvatalExtremal

/-- Chvátal's extremal non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`. -/
@[expose] def chvatalExtremalGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((m ≤ u.val ∧ m ≤ v.val) ∨ (u.val < m ∧ n - m ≤ v.val) ∨ (v.val < m ∧ n - m ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

instance instDecidableRelChvatalExtremalGraphAdj (n m : ℕ) :
    DecidableRel (chvatalExtremalGraph n m).Adj :=
  fun _ _ => by
    unfold chvatalExtremalGraph
    dsimp only
    infer_instance

private lemma chvatalExtremalGraph_degree {n m : ℕ} (hm2 : 2 * m < n) (v : Fin n) :
    (chvatalExtremalGraph n m).degree v =
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hvlt := v.isLt
  split_ifs with h1 h2
  · have hnb : (chvatalExtremalGraph n m).neighborFinset v =
        Finset.univ.filter fun w : Fin n => n - m ≤ w.val := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chvatalExtremalGraph, ne_eq,
        Fin.ext_iff]
      omega
    rw [hnb, Cslib.ForMathlib.Fin.card_filter_le_val]
    omega
  · have hnb : (chvatalExtremalGraph n m).neighborFinset v =
        (Finset.univ.filter fun w : Fin n => m ≤ w.val).erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        chvatalExtremalGraph, ne_eq, Fin.ext_iff]
      omega
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩),
      Cslib.ForMathlib.Fin.card_filter_le_val]
  · have hnb : (chvatalExtremalGraph n m).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, chvatalExtremalGraph, ne_eq,
        Fin.ext_iff]
      omega
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- **Sharpness of Chvátal's theorem** (Chvátal 1972; exact locators not verified offline):
for `1 ≤ m` and `2 * m < n`, `chvatalExtremalGraph n m` has sorted degrees
`(m^m, (n - m - 1)^{n - 2m}, (n - 1)^m)` and is not Hamiltonian. -/
theorem chvatalExtremalGraph_sharp {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m < n) :
    (∀ i : Fin n, sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) =
      if i.val < m then m else if i.val < n - m then n - m - 1 else n - 1) ∧
    ¬ (chvatalExtremalGraph n m).IsHamiltonian := by
  constructor
  · intro i
    set d : Fin n → ℕ := fun v =>
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1
    have hsort : (((Finset.univ : Finset (Fin n)).val.map
        fun v => (chvatalExtremalGraph n m).degree v).sort (· ≤ ·)) = List.ofFn d := by
      have hperm : (((Finset.univ : Finset (Fin n)).val.map
          fun v => (chvatalExtremalGraph n m).degree v).sort (· ≤ ·)).Perm (List.ofFn d) := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, List.ofFn_eq_map, ← Multiset.map_coe]
        congr 1
        exact funext (chvatalExtremalGraph_degree hm2)
      have hpair : (List.ofFn d).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun a b hab => by
        dsimp only [d]
        split_ifs <;> omega
      exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _) hpair
    simp only [sortedDegrees, hsort, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, d]
  · intro hHam
    have : NeZero n := ⟨by omega⟩
    have hcard : 3 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨f0, hf0⟩ := (isHamiltonian_iff_exists_cycEquiv _ hcard).mp hHam
    let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    let f : Fin n ≃ Fin n := eFin.trans f0
    have hf : ∀ i : Fin n, (chvatalExtremalGraph n m).Adj (f i) (f (i + 1)) := by
      intro i
      change (chvatalExtremalGraph n m).Adj (f0 (eFin i)) (f0 (eFin (i + 1)))
      have heq : eFin (i + 1) =
          ⟨((eFin i).val + 1) % Fintype.card (Fin n), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only [eFin, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_add, Fintype.card_fin,
          Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [heq]
      exact hf0 (eFin i)
    let I : Finset (Fin n) := Finset.univ.filter fun i => (f i).val < m
    let J : Finset (Fin n) := Finset.univ.filter fun i => n - m ≤ (f i).val
    let K : Finset (Fin n) := Finset.univ.filter fun i => m ≤ (f i).val ∧ (f i).val < n - m
    have hIcard : I.card = m := by
      rw [Finset.card_filter, Fintype.sum_equiv f _ (fun v => if v.val < m then 1 else 0)
        (fun _ => rfl), ← Finset.card_filter, Fin.card_filter_val_lt_of_le (by omega)]
    have hJcard : J.card = m := by
      rw [Finset.card_filter, Fintype.sum_equiv f _ (fun v => if n - m ≤ v.val then 1 else 0)
        (fun _ => rfl), ← Finset.card_filter, Cslib.ForMathlib.Fin.card_filter_le_val]
      omega
    have hKnonempty : K.Nonempty := ⟨f.symm ⟨m, by omega⟩, by
      simp only [K, Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, true_and]
      omega⟩
    have hJnonempty : J.Nonempty := Finset.card_pos.mp (by omega)
    have hI_to_J : ∀ i ∈ I, i + 1 ∈ J := by
      intro i hi
      simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases (hf i).2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hexK : ∃ i0 ∈ K, i0 + 1 ∉ K := by
      by_contra hall
      push Not at hall
      obtain ⟨k0, hk0⟩ := hKnonempty
      have hstep : ∀ t : ℕ, k0 + Fin.ofNat n t ∈ K := by
        intro t
        induction t with
        | zero => simpa using hk0
        | succ t ih =>
          have h1 : k0 + Fin.ofNat n (t + 1) = k0 + Fin.ofNat n t + 1 := by
            apply Fin.ext
            simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
              Nat.add_assoc]
          rw [h1]
          exact hall _ ih
      obtain ⟨j0, hj0⟩ := hJnonempty
      have hj0K : j0 ∈ K := by
        simpa only [Fin.ofNat_val_eq_self, add_sub_cancel] using hstep (j0 - k0).val
      simp only [K, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hj0K
      omega
    obtain ⟨i0, hi0K, hnexti0⟩ := hexK
    have hi0_to_J : i0 + 1 ∈ J := by
      simp only [K, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi0K hnexti0 ⊢
      rcases (hf i0).2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hi0_not_I : i0 ∉ I := by
      simp only [I, K, Finset.mem_filter, Finset.mem_univ, true_and] at hi0K ⊢
      omega
    have hsub : (insert i0 I).image (· + (1 : Fin n)) ⊆ J :=
      Finset.image_subset_iff.mpr fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ hi0_to_J) (hI_to_J x)
    have hcard_le :=
      (Finset.card_image_of_injective (insert i0 I) (add_left_injective 1)).symm.trans_le
        (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem hi0_not_I, hIcard, hJcard] at hcard_le
    omega

end ChvatalExtremal

end Cslib.Combinatorics.HamiltonianAndGallai
