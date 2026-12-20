/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi

/-!
# Kernel-Perfect Orientations and Kőnig's Bipartite Edge-Coloring Theorem

Purely combinatorial formalization (zero `Real` dependency) of digraph kernels, the
Bondy–Boppana–Siegel kernel-perfect list-coloring lemma `[Galvin1995]`, and Kőnig's line-coloring
theorem `[Konig1916]` on finite bipartite edge sets via Kempe-chain color swaps.

## Main definitions

* `Cslib.Combinatorics.Choosability.GraphOrientation.IsKernel`, `IsKernelPerfect`: digraph kernels
  and kernel-perfect orientations.
* `Cslib.Combinatorics.Choosability.bipMaxDegree`: maximum degree of a finite bipartite edge set.

## Main results

* `Cslib.Combinatorics.Choosability.isSizeChoosable_of_isKernelPerfect`: Bondy–Boppana–Siegel
  kernel-perfect list-coloring lemma.
* `Cslib.Combinatorics.Choosability.konig_bipartite_edgeColoring`: Kőnig's line-coloring theorem.

## References

* [Galvin1995]
* [Konig1916]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

/-- A kernel `K ⊆ S` of the induced subdigraph `D[S]`: independent and out-absorbing. -/
@[expose] def GraphOrientation.IsKernel {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, D.arc u v = false) ∧
    ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.arc u v = true

/-- Every induced subdigraph `D[S]` admits a kernel. -/
@[expose] def GraphOrientation.IsKernelPerfect {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, D.IsKernel S K

/-- Bondy–Boppana–Siegel kernel-perfect list-coloring lemma (`[Galvin1995]`): every
kernel-perfect orientation `D` of `G` witnesses `(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  suffices ∀ S : Finset V, ∀ L : V → Finset ℕ,
      (∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v from
    fun L hL => by
      simpa [IsProperListColoring, GraphOrientation.arcOutdeg] using
        this Finset.univ L (by simpa [GraphOrientation.arcOutdeg] using hL)
  refine Finset.strongInduction fun S ih L hL => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) (hL v₀ hv₀))
    obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp (S.filter fun v => a ∈ L v)
    have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ _)
    have hKne : K.Nonempty := if h : v₀ ∈ K then ⟨v₀, h⟩ else
      (hKabs v₀ (Finset.mem_filter.2 ⟨hv₀, ha⟩) h).imp fun _ => And.left
    obtain ⟨c', hc'm, hc'a⟩ := ih (S \ K) (Finset.sdiff_ssubset hKS hKne)
      (fun v => (L v).erase a) fun v hv => by
        have ⟨hvS, hvK⟩ := Finset.mem_sdiff.1 hv
        have hsub := Finset.filter_subset_filter (D.arc v · = true)
          (Finset.sdiff_subset (s := S) (t := K))
        have := hL v hvS
        by_cases hav : a ∈ L v
        · obtain ⟨w, hwK, hvw⟩ := hKabs v (Finset.mem_filter.2 ⟨hvS, hav⟩) hvK
          have := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2
            ⟨w, Finset.mem_filter.2 ⟨hKS hwK, hvw⟩, by simp [hwK]⟩)
          have := Finset.card_erase_of_mem hav
          omega
        · rw [Finset.erase_eq_of_notMem hav]
          have := Finset.card_le_card hsub
          omega
    refine ⟨fun v => if v ∈ K then a else c' v,
      fun v hv => if hvK : v ∈ K then by simpa [hvK] using (Finset.mem_filter.1 (hKSa hvK)).2
        else by simpa [hvK] using Finset.mem_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)),
      fun u hu v hv huv => ?_⟩
    dsimp only
    split_ifs with huK hvK hvK
    · rcases (D.adj_iff_arc u v).1 huv with h | h <;> grind
    · exact Ne.symm (Finset.ne_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)))
    · exact Finset.ne_of_mem_erase (hc'm u (Finset.mem_sdiff.2 ⟨hu, huK⟩))
    · exact hc'a u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

private def IsBipEdgeColoring {A B : Type u} (E : Finset (A × B)) (Δ : ℕ)
    (col : A × B → ℕ) : Prop :=
  (∀ e ∈ E, col e < Δ) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂

private lemma exists_missing_color_of_insert_sup_le {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] {E : Finset α} {e₀ : α} (he₀ : e₀ ∉ E)
    (col : α → ℕ) (f : α → β) {Δ : ℕ}
    (hsup : ((Finset.univ : Finset β).sup fun y =>
      ((insert e₀ E).filter fun e => f e = y).card) ≤ Δ) :
    ∃ c < Δ, ∀ e ∈ E, f e = f e₀ → col e ≠ c := by
  have hle : ((insert e₀ E).filter fun e => f e = f e₀).card ≤ Δ :=
    Finset.sup_le_iff.1 hsup (f e₀) (Finset.mem_univ _)
  rw [Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem fun h => he₀ (Finset.mem_filter.1 h).1] at hle
  obtain ⟨c, hc, hnc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_image_le.trans_lt hle).trans_eq (Finset.card_range Δ).symm)
  exact ⟨c, Finset.mem_range.1 hc, fun e he hfx hEq =>
    hnc (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hfx⟩, hEq⟩)⟩

private lemma bipEdgeColoring_insert {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} (he₀ : (a₀, b₀) ∉ E) {Δ c : ℕ}
    {col : A × B → ℕ} (hcol : IsBipEdgeColoring E Δ col) (hc_lt : c < Δ)
    (hcA : ∀ e ∈ E, e.fst = a₀ → col e ≠ c) (hcB : ∀ e ∈ E, e.snd = b₀ → col e ≠ c) :
    ∃ col' : A × B → ℕ, IsBipEdgeColoring (insert (a₀, b₀) E) Δ col' :=
  ⟨fun e => if e = (a₀, b₀) then c else col e,
    fun e he => (Finset.mem_insert.1 he).elim (by grind) (fun h => by grind [hcol.1 e h]),
    fun e₁ h1 e₂ h2 hne hsh => by
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;>
        rcases Finset.mem_insert.1 h2 with rfl | h2 <;> grind [hcol.2]⟩

private inductive Kempe {A B : Type u} (E : Finset (A × B)) (col : A × B → ℕ)
    (cA cB : ℕ) (a₀ : A) : A ⊕ B → Prop
  | base : Kempe E col cA cB a₀ (.inl a₀)
  | stepB {a b} : Kempe E col cA cB a₀ (.inl a) → (a, b) ∈ E → col (a, b) = cB →
      Kempe E col cA cB a₀ (.inr b)
  | stepA {a b} : Kempe E col cA cB a₀ (.inr b) → (a, b) ∈ E → col (a, b) = cA →
      Kempe E col cA cB a₀ (.inl a)

/-- Kőnig's line-coloring theorem (`[Konig1916]`) on a finite bipartite edge set `E`. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  suffices ∀ E : Finset (A × B), ∀ Δ : ℕ, bipMaxDegree E ≤ Δ →
      ∃ col : A × B → ℕ, IsBipEdgeColoring E Δ col from this E (bipMaxDegree E) le_rfl
  refine fun E => Finset.induction_on E (fun _ _ => ⟨0, by simp [IsBipEdgeColoring]⟩)
    fun ⟨a₀, b₀⟩ E he₀ ih Δ hΔ => ?_
  obtain ⟨col, hcol⟩ := ih Δ (le_trans (max_le_max
    (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))
    (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))) hΔ)
  obtain ⟨cA, hcA_lt, hcA_miss⟩ :=
    exists_missing_color_of_insert_sup_le he₀ col Prod.fst ((le_max_left _ _).trans hΔ)
  obtain ⟨cB, hcB_lt, hcB_miss⟩ :=
    exists_missing_color_of_insert_sup_le he₀ col Prod.snd ((le_max_right _ _).trans hΔ)
  by_cases hceq : cA = cB
  · exact bipEdgeColoring_insert he₀ hcol hcA_lt hcA_miss (hceq.symm ▸ hcB_miss)
  · classical
    let K := Kempe E col cA cB a₀
    have hno_b₀ : ¬ K (.inr b₀) := fun | .stepB _ hab hc => hcB_miss _ hab rfl hc
    have hK_iff {a b} (hab : (a, b) ∈ E) : col (a, b) = cA ∨ col (a, b) = cB →
        (K (.inl a) ↔ K (.inr b))
      | Or.inl hc => ⟨fun
          | .base => absurd hc (hcA_miss _ hab rfl)
          | .stepA (b := b') hb hab' hc' => (by_contra fun hne => hcol.2 _ hab' _ hab
              (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) (hc'.trans hc.symm) : b' = b) ▸ hb,
          fun h => .stepA h hab hc⟩
      | Or.inr hc => ⟨fun h => .stepB h hab hc, fun
          | .stepB (a := a') ha hab' hc' => (by_contra fun hne => hcol.2 _ hab' _ hab
              (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) (hc'.trans hc.symm) : a' = a) ▸ ha⟩
    let col1 : A × B → ℕ := fun e =>
      if K (.inl e.1) then Equiv.swap cA cB (col e) else col e
    have hcol1 : IsBipEdgeColoring E Δ col1 := ⟨fun e he => by
        simp only [col1, Equiv.swap_apply_def]
        split_ifs <;> first | exact hcB_lt | exact hcA_lt | exact hcol.1 e he,
      fun e₁ h1 e₂ h2 hne hsh => by
        have := hcol.2 e₁ h1 e₂ h2 hne hsh
        have := hK_iff h1
        have := hK_iff h2
        simp only [col1, Equiv.swap_apply_def]
        split_ifs <;> grind⟩
    refine bipEdgeColoring_insert he₀ hcol1 hcB_lt (fun e he hf => ?_) (fun e he hs => ?_)
    · have hK : K (.inl e.1) := hf ▸ .base
      simp only [col1, hK, ↓reduceIte, Equiv.swap_apply_def]
      split_ifs <;> grind
    · have := hK_iff he
      simp only [col1, Equiv.swap_apply_def]
      split_ifs <;> grind

end Cslib.Combinatorics.Choosability
