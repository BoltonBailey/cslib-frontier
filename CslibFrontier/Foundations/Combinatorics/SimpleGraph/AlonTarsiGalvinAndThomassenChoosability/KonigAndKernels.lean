/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp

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

private lemma kernelPerfect_sdiff_list_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {D : GraphOrientation G} {S K : Finset V} {L : V → Finset ℕ} {a : ℕ}
    (hL : ∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card)
    (hKS : K ⊆ S) (hKabs : ∀ u ∈ S.filter (fun v => a ∈ L v), u ∉ K → ∃ v ∈ K, D.arc u v = true) :
    ∀ v ∈ S \ K,
      ((S \ K).filter fun w => D.arc v w = true).card + 1 ≤ ((L v).erase a).card := by
  intro v hv
  have ⟨hvS, hvK⟩ := Finset.mem_sdiff.1 hv
  have hsub : ((S \ K).filter fun w => D.arc v w = true) ⊆
      (S.filter fun w => D.arc v w = true) :=
    Finset.filter_subset_filter _ Finset.sdiff_subset
  by_cases hav : a ∈ L v
  · obtain ⟨w, hwK, hvw⟩ := hKabs v (Finset.mem_filter.2 ⟨hvS, hav⟩) hvK
    have hw1 : w ∈ S.filter fun w => D.arc v w = true := Finset.mem_filter.2 ⟨hKS hwK, hvw⟩
    have hw2 : w ∉ (S \ K).filter fun w => D.arc v w = true := fun h =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).left).right hwK
    have hL_v := hL v hvS
    finset_card
  · rw [Finset.erase_eq_of_notMem hav]
    exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans (hL v hvS)

/-- Bondy–Boppana–Siegel kernel-perfect list-coloring lemma (`[Galvin1995]`): every
kernel-perfect orientation `D` of `G` witnesses `(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ S : Finset V, S.card = n → ∀ L : V → Finset ℕ,
      (∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hScard L hL
      rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
      · exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (L v₀).card by
          have := hL v₀ hv₀
          omega)
        let Sa : Finset V := S.filter fun v => a ∈ L v
        obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp Sa
        have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ S)
        have hKne : K.Nonempty := by
          by_cases hv₀K : v₀ ∈ K
          · exact ⟨v₀, hv₀K⟩
          · obtain ⟨w, hwK, _⟩ := hKabs v₀ (Finset.mem_filter.2 ⟨hv₀, ha⟩) hv₀K
            exact ⟨w, hwK⟩
        have hlt : (S \ K).card < n := by
          rw [← hScard]
          finset_card
        obtain ⟨c', hc'mem, hc'adj⟩ := ih (S \ K).card hlt (S \ K) rfl (fun v => (L v).erase a)
          (kernelPerfect_sdiff_list_bound hL hKS hKabs)
        let c : V → ℕ := fun v => if v ∈ K then a else c' v
        refine ⟨c, fun v hv => ?_, fun u hu v hv huv => ?_⟩
        · dsimp only [c]
          split_ifs with hvK
          · exact (Finset.mem_filter.1 (hKSa hvK)).right
          · exact Finset.mem_of_mem_erase (hc'mem v (Finset.mem_sdiff.2 ⟨hv, hvK⟩))
        · dsimp only [c]
          by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K <;> simp only [huK, hvK, ↓reduceIte]
          · rcases (D.adj_iff_arc u v).1 huv with h | h <;>
              simp [hKind _ huK _ hvK, hKind _ hvK _ huK] at h
          · exact fun hEq =>
              (Finset.mem_erase.1 (hc'mem v (Finset.mem_sdiff.2 ⟨hv, hvK⟩))).left hEq.symm
          · exact fun hEq =>
              (Finset.mem_erase.1 (hc'mem u (Finset.mem_sdiff.2 ⟨hu, huK⟩))).left hEq
          · exact hc'adj u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv
  intro L hL
  obtain ⟨c, hcmem, hcadj⟩ := hmain (Finset.univ : Finset V).card Finset.univ rfl L fun v _ => hL v
  exact ⟨c, fun v => hcmem v (Finset.mem_univ v),
    fun u v huv => hcadj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

private def IsBipEdgeColoring {A B : Type u} (E : Finset (A × B)) (Δ : ℕ)
    (col : A × B → ℕ) : Prop :=
  (∀ e ∈ E, col e < Δ) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂

private lemma IsBipEdgeColoring.inj_fst {A B : Type u} {E : Finset (A × B)} {Δ : ℕ}
    {col : A × B → ℕ} (h : IsBipEdgeColoring E Δ col) {a₁ a₂ : A} {b : B}
    (h1 : (a₁, b) ∈ E) (h2 : (a₂, b) ∈ E) (hc : col (a₁, b) = col (a₂, b)) : a₁ = a₂ :=
  by_contra fun hne => h.right (a₁, b) h1 (a₂, b) h2 (fun he => hne (congrArg Prod.fst he))
    (Or.inr rfl) hc

private lemma IsBipEdgeColoring.inj_snd {A B : Type u} {E : Finset (A × B)} {Δ : ℕ}
    {col : A × B → ℕ} (h : IsBipEdgeColoring E Δ col) {a : A} {b₁ b₂ : B}
    (h1 : (a, b₁) ∈ E) (h2 : (a, b₂) ∈ E) (hc : col (a, b₁) = col (a, b₂)) : b₁ = b₂ :=
  by_contra fun hne => h.right (a, b₁) h1 (a, b₂) h2 (fun he => hne (congrArg Prod.snd he))
    (Or.inl rfl) hc

private lemma exists_missing_color_of_insert_sup_le {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] {E : Finset α} {e₀ : α} (he₀ : e₀ ∉ E)
    (col : α → ℕ) (f : α → β) {Δ : ℕ}
    (hsup : ((Finset.univ : Finset β).sup fun y =>
      ((insert e₀ E).filter fun e => f e = y).card) ≤ Δ) :
    ∃ c < Δ, ∀ e ∈ E, f e = f e₀ → col e ≠ c := by
  have hle : ((insert e₀ E).filter fun e => f e = f e₀).card ≤ Δ :=
    Finset.sup_le_iff.1 hsup (f e₀) (Finset.mem_univ (f e₀))
  rw [Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem (fun h => he₀ (Finset.mem_filter.1 h).left)] at hle
  have hcard : ((E.filter fun e => f e = f e₀).image col).card < (Finset.range Δ).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 <
      (Finset.range Δ \ (E.filter fun e => f e = f e₀).image col).card by finset_card)
  exact ⟨c, Finset.mem_range.1 (Finset.mem_sdiff.1 hc).left, fun e he hfx hEq =>
    (Finset.mem_sdiff.1 hc).right (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hfx⟩, hEq⟩)⟩

private lemma bipEdgeColoring_insert {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} (he₀ : (a₀, b₀) ∉ E) {Δ c : ℕ}
    {col : A × B → ℕ} (hcol : IsBipEdgeColoring E Δ col) (hc_lt : c < Δ)
    (hcA : ∀ e ∈ E, e.fst = a₀ → col e ≠ c) (hcB : ∀ e ∈ E, e.snd = b₀ → col e ≠ c) :
    ∃ col' : A × B → ℕ, IsBipEdgeColoring (insert (a₀, b₀) E) Δ col' := by
  have hne_of {e} (he : e ∈ E) : e ≠ (a₀, b₀) := fun h => he₀ (h ▸ he)
  refine ⟨Function.update col (a₀, b₀) c, fun e he => ?_, fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | heE
    · simpa using hc_lt
    · simpa [hne_of heE] using hcol.left e heE
  · rcases Finset.mem_insert.1 he₁ with rfl | he₁E <;>
      rcases Finset.mem_insert.1 he₂ with rfl | he₂E
    · exact absurd rfl hne
    · have := hne_of he₂E
      update_simp
      exact hsh.elim (fun hf => (hcA e₂ he₂E hf.symm).symm) (fun hs => (hcB e₂ he₂E hs.symm).symm)
    · have := hne_of he₁E
      update_simp
      exact hsh.elim (fun hf => hcA e₁ he₁E hf) (fun hs => hcB e₁ he₁E hs)
    · have := hne_of he₁E
      have := hne_of he₂E
      update_simp
      exact hcol.right e₁ he₁E e₂ he₂E hne hsh

private lemma option_choose_eq_some_iff {X Y : Type*} (R : X → Y → Prop)
    [DecidablePred fun x => ∃ y, R x y]
    (huniq : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) (x : X) (y : Y) :
    (if h : ∃ y', R x y' then some h.choose else none) = some y ↔ R x y := by
  refine ⟨fun h => ?_, fun hxy => ?_⟩
  · split_ifs at h with hex
    cases h
    exact hex.choose_spec
  · have hex : ∃ y', R x y' := ⟨y, hxy⟩
    rw [dite_eq_left hex]
    exact congrArg some (huniq x hex.choose y hex.choose_spec hxy)

private lemma kempe_chain_equiv {A B : Type u}
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} {Δ cA cB : ℕ} {col : A × B → ℕ}
    (hcA_miss : ∀ e ∈ E, e.fst = a₀ → col e ≠ cA)
    (hcB_miss : ∀ e ∈ E, e.snd = b₀ → col e ≠ cB)
    (hcol : IsBipEdgeColoring E Δ col)
    {nextB : A → Option B} {nextA : B → Option A}
    (hnextB_iff : ∀ a b, nextB a = some b ↔ (a, b) ∈ E ∧ col (a, b) = cB)
    (hnextA_iff : ∀ b a, nextA b = some a ↔ (a, b) ∈ E ∧ col (a, b) = cA) :
    let seqA : ℕ → Option A := fun k =>
      Nat.rec (some a₀) (fun _ prev => (prev.bind nextB).bind nextA) k
    let seqB : ℕ → Option B := fun k => (seqA k).bind nextB
    (∀ k : ℕ, seqB k ≠ some b₀) ∧
      ∀ a b, (a, b) ∈ E → (col (a, b) = cA ∨ col (a, b) = cB) →
        ((∃ k, seqA k = some a) ↔ (∃ k, seqB k = some b)) := by
  intro seqA seqB
  refine ⟨fun k hEq => ?_, fun a b hab hce => ?_⟩
  · cases hA : seqA k with
    | none => simp [seqB, hA] at hEq
    | some a =>
      simp only [seqB, hA, Option.bind_some] at hEq
      have ⟨hab, hc⟩ := (hnextB_iff a b₀).1 hEq
      exact hcB_miss (a, b₀) hab rfl hc
  · rcases hce with hc1 | hc2
    · refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k + 1, by
        change (seqB k).bind nextA = some a
        rw [hk, Option.bind_some, (hnextA_iff b a).2 ⟨hab, hc1⟩]⟩⟩
      rcases k with _ | k
      · exact absurd hc1 (hcA_miss (a, b) hab (Option.some.inj hk).symm)
      · change (seqB k).bind nextA = some a at hk
        cases hB : seqB k with
        | none => simp [hB] at hk
        | some b' =>
          rw [hB, Option.bind_some] at hk
          have ⟨hE1, h1⟩ := (hnextA_iff b' a).1 hk
          exact ⟨k, hB.trans (congrArg some (hcol.inj_snd hE1 hab (h1.trans hc1.symm)))⟩
    · refine ⟨fun ⟨k, hk⟩ => ⟨k, by simp [seqB, hk, (hnextB_iff a b).2 ⟨hab, hc2⟩]⟩,
        fun ⟨k, hk⟩ => ?_⟩
      cases hA : seqA k with
      | none => simp [seqB, hA] at hk
      | some a' =>
        simp only [seqB, hA, Option.bind_some] at hk
        have ⟨hE1, h1⟩ := (hnextB_iff a' b).1 hk
        exact ⟨k, hA.trans (congrArg some (hcol.inj_fst hE1 hab (h1.trans hc2.symm)))⟩

private lemma kempe_swap_coloring_valid {A B : Type u}
    {E : Finset (A × B)} {Δ cA cB : ℕ} {col : A × B → ℕ}
    (hcA_lt : cA < Δ) (hcB_lt : cB < Δ) (hcol : IsBipEdgeColoring E Δ col)
    {inKA : A → Prop} {inKB : B → Prop}
    (hKA_iff_KB : ∀ a b, (a, b) ∈ E → (col (a, b) = cA ∨ col (a, b) = cB) → (inKA a ↔ inKB b)) :
    IsBipEdgeColoring E Δ fun e =>
      @ite ℕ (inKA e.fst) (Classical.propDecidable _) (Equiv.swap cA cB (col e)) (col e) := by
  let col1 : A × B → ℕ := fun e =>
    @ite ℕ (inKA e.fst) (Classical.propDecidable _) (Equiv.swap cA cB (col e)) (col e)
  change IsBipEdgeColoring E Δ col1
  have heq_of_ne (e) (h1 : col e ≠ cA) (h2 : col e ≠ cB) : col1 e = col e := by
    by_cases hK : inKA e.fst <;> simp [col1, hK, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hmem (e) (h : col e = cA ∨ col e = cB) : col1 e = cA ∨ col1 e = cB := by
    by_cases hK : inKA e.fst <;> rcases h with h | h <;> simp [col1, hK, h]
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  · by_cases hK : inKA e.fst
    · simp only [col1, hK, ↓reduceIte, Equiv.swap_apply_def]
      split_ifs <;> first | exact hcB_lt | exact hcA_lt | exact hcol.left e he
    · simpa [col1, hK] using hcol.left e he
  · have hne_old : col e₁ ≠ col e₂ := hcol.right e₁ he₁ e₂ he₂ hne hsh
    rcases hsh with hfst | hsnd
    · by_cases hK : inKA e₁.fst <;> simp [col1, ← hfst, hK, hne_old]
    · by_cases h1 : col e₁ = cA ∨ col e₁ = cB <;> by_cases h2 : col e₂ = cA ∨ col e₂ = cB
      · have hequiv : inKA e₁.fst ↔ inKA e₂.fst := by
          rw [hKA_iff_KB e₁.fst e₁.snd he₁ h1, hsnd, ← hKA_iff_KB e₂.fst e₂.snd he₂ h2]
        by_cases hK : inKA e₁.fst
        · simp [col1, hK, hequiv.1 hK, hne_old]
        · simp [col1, hK, mt hequiv.2 hK, hne_old]
      · push Not at h2
        rw [heq_of_ne e₂ h2.left h2.right]
        exact (hmem e₁ h1).elim (· ▸ h2.left.symm) (· ▸ h2.right.symm)
      · push Not at h1
        rw [heq_of_ne e₁ h1.left h1.right]
        exact (hmem e₂ h2).elim (· ▸ h1.left) (· ▸ h1.right)
      · push Not at h1 h2
        rw [heq_of_ne e₁ h1.left h1.right, heq_of_ne e₂ h2.left h2.right]
        exact hne_old

private lemma konig_insert_kempe_step {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} (he₀ : (a₀, b₀) ∉ E) {Δ cA cB : ℕ}
    (hceq : cA ≠ cB) (hcA_lt : cA < Δ) (hcB_lt : cB < Δ) {col : A × B → ℕ}
    (hcol : IsBipEdgeColoring E Δ col)
    (hcA_miss : ∀ e ∈ E, e.fst = a₀ → col e ≠ cA)
    (hcB_miss : ∀ e ∈ E, e.snd = b₀ → col e ≠ cB) :
    ∃ col' : A × B → ℕ, IsBipEdgeColoring (insert (a₀, b₀) E) Δ col' := by
  classical
  let nextB : A → Option B := fun a =>
    if h : ∃ b : B, (a, b) ∈ E ∧ col (a, b) = cB then some h.choose else none
  let nextA : B → Option A := fun b =>
    if h : ∃ a : A, (a, b) ∈ E ∧ col (a, b) = cA then some h.choose else none
  have hnextB_iff (a : A) (b : B) : nextB a = some b ↔ (a, b) ∈ E ∧ col (a, b) = cB :=
    option_choose_eq_some_iff (fun a b => (a, b) ∈ E ∧ col (a, b) = cB) (fun _ _ _ h1 h2 =>
      hcol.inj_snd h1.left h2.left (h1.right.trans h2.right.symm)) a b
  have hnextA_iff (b : B) (a : A) : nextA b = some a ↔ (a, b) ∈ E ∧ col (a, b) = cA :=
    option_choose_eq_some_iff (fun b a => (a, b) ∈ E ∧ col (a, b) = cA) (fun _ _ _ h1 h2 =>
      hcol.inj_fst h1.left h2.left (h1.right.trans h2.right.symm)) b a
  have ⟨hseqB_ne_b₀, hKA_iff_KB⟩ :=
    kempe_chain_equiv hcA_miss hcB_miss hcol hnextB_iff hnextA_iff
  let seqA : ℕ → Option A := fun k =>
    Nat.rec (some a₀) (fun _ prev => (prev.bind nextB).bind nextA) k
  let col1 : A × B → ℕ := fun e =>
    @ite ℕ (∃ k : ℕ, seqA k = some e.fst) (Classical.propDecidable _)
      (Equiv.swap cA cB (col e)) (col e)
  have hcol1 : IsBipEdgeColoring E Δ col1 := kempe_swap_coloring_valid hcA_lt hcB_lt hcol hKA_iff_KB
  refine bipEdgeColoring_insert he₀ hcol1 hcB_lt (fun e he hfst => ?_) (fun e he hsnd => ?_)
  · have hK : ∃ k : ℕ, seqA k = some e.fst := ⟨0, congrArg some hfst.symm⟩
    simp only [col1, hK, ↓reduceIte, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact absurd h1 (hcA_miss e he hfst)
    · exact hceq
    · exact h2
  · rcases Classical.em (∃ k : ℕ, seqA k = some e.fst) with hK | hK
    · simp only [col1, hK, ↓reduceIte, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · obtain ⟨k, hk⟩ := (hKA_iff_KB e.fst e.snd he (Or.inl h1)).1 hK
        exact absurd (hsnd ▸ hk) (hseqB_ne_b₀ k)
      · exact hceq
      · exact h2
    · simp only [col1, hK, ↓reduceIte]
      exact hcB_miss e he hsnd

/-- Kőnig's line-coloring theorem (`[Konig1916]`) on a finite bipartite edge set `E`. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  have hmain : ∀ E : Finset (A × B), ∀ Δ : ℕ, bipMaxDegree E ≤ Δ →
      ∃ col : A × B → ℕ, IsBipEdgeColoring E Δ col := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro Δ _
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert e₀ E he₀ ih =>
      intro Δ hΔ
      rcases e₀ with ⟨a₀, b₀⟩
      have hΔ_E : bipMaxDegree E ≤ Δ := le_trans
        (max_le_max (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))
          (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))) hΔ
      obtain ⟨col, hcol⟩ := ih Δ hΔ_E
      obtain ⟨cA, hcA_lt, hcA_miss⟩ :=
        exists_missing_color_of_insert_sup_le he₀ col Prod.fst ((le_max_left _ _).trans hΔ)
      obtain ⟨cB, hcB_lt, hcB_miss⟩ :=
        exists_missing_color_of_insert_sup_le he₀ col Prod.snd ((le_max_right _ _).trans hΔ)
      by_cases hceq : cA = cB
      · subst hceq
        exact bipEdgeColoring_insert he₀ hcol hcA_lt hcA_miss hcB_miss
      · exact konig_insert_kempe_step he₀ hceq hcA_lt hcB_lt hcol hcA_miss hcB_miss
  exact hmain E (bipMaxDegree E) le_rfl

end Cslib.Combinatorics.Choosability
