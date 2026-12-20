/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikePigeonholeTight
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.SpaceWidth
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import CslibFrontier.Tactic.FinsetCard

/-!
# Width, clause space, and tree-like resolution lower bounds for `EGT_n`

This module formalizes the Bonet–Galesi (2001) width lower bound for the `3`-CNF extended ordering
principle `EGT_n` (`Cslib.Logic.PL.CNF.orderingExt`) via an Atserias–Dalmau existential pebble
strategy, and derives the resulting clause-space lower bound, exponential tree-like resolution size
lower bound, asymptotic optimality of the Ben-Sasson–Wigderson size–width tradeoff, and exponential
separation between general (DAG-like) and tree-like resolution [BonetGalesi2001] [Stalmarck1996]
[AtseriasDalmau2008] [EstebanToran2001]:

1. **Bonet–Galesi `⌊n / 2⌋`-pebble Duplicator strategy**
   (`Cslib.Logic.PL.CNF.orderingExtStrategy`): a position `(σ, d)` with `#d ≤ n / 2` agrees on `d`
   with `ordExtAssign r pred` for some rank function `r : Fin n → ℕ` and predecessor pointer
   `pred : Fin n → Fin n` satisfying `r (pred j) < r j` whenever some extension variable
   `inr (j, k)` is pebbled in `d`. When Spoiler pebbles a new extension variable `inr (j, k)` for an
   element `j` with no extension variable yet in `d`, at most `2 * #d + 1 < n` elements of `Fin n`
   are mentioned by `d` (either directly or as `pred a` for some `inr (a, _) ∈ d`) or equal to `j`.
   Duplicator picks an unused element `u`, inserts it as a fresh global minimum (`r' u = 0`,
   `r' x = r x + 1` for `x ≠ u`), and sets `pred' j = u`, preserving all pebbled values and strict
   ordering inequalities.
2. **Resolution width, clause space, and tree-like size lower bounds**:
   * **Width** (`Cslib.Logic.PL.CNF.le_of_refutableInWidth_orderingExt`): every resolution
     refutation of `orderingExt n` has width at least `n / 2` (from
     `DuplicatorStrategy.not_refutableInWidth`).
   * **Clause space** (`Cslib.Logic.PL.CNF.le_of_refutableInSpace_orderingExt`): every resolution
     refutation of `orderingExt n` needs clause space at least `n / 2` (from
     `DuplicatorStrategy.add_three_le` for `3`-CNFs).
   * **Tree-like size** (`Cslib.Logic.PL.CNF.two_pow_le_size_add_one_orderingExt`,
     `Cslib.Logic.PL.CNF.two_pow_le_minTreeSize_add_one_orderingExt`): every tree-like resolution
     refutation of `orderingExt n` has size at least `2 ^ (n / 2 - 1) - 1` (from Esteban–Torán's
     `Derivation.two_pow_le_size_add_one`).
3. **Landmark synthesis results**:
   * `Cslib.Logic.PL.CNF.bonet_galesi_size_width_optimality`: `orderingExt n` is a `3`-CNF on at
     most `2 * n ^ 2` variables with an `O(n³)` DAG resolution refutation (`≤ 5 * n ^ 3` lines)
     yet requiring resolution width `≥ n / 2 = Ω(√N)`, matching the Ben-Sasson–Wigderson
     `O(√(N log S))` upper bound (`exists_refutableInWidth_le_of_refutableInSize`) up to the
     logarithmic factor.
   * `Cslib.Logic.PL.CNF.dag_vs_treelike_resolution_separation`: exponential separation between
     general (DAG-like) resolution (`≤ 5 * n ^ 3` lines) and tree-like resolution
     (`≥ 2 ^ (n / 2 - 1) - 1` nodes) on the `3`-CNF family `orderingExt n`.

## Main definitions

* `Cslib.Logic.PL.CNF.orderingExtStrategy`: Duplicator's `⌊n / 2⌋`-pebble winning strategy on
  `orderingExt n`.

## Main results

* `Cslib.Logic.PL.CNF.le_of_refutableInWidth_orderingExt`: every resolution refutation of
  `orderingExt n` has width at least `n / 2`.
* `Cslib.Logic.PL.CNF.le_of_refutableInSpace_orderingExt`: every resolution refutation of
  `orderingExt n` needs clause space at least `n / 2`.
* `Cslib.Logic.PL.CNF.two_pow_le_size_add_one_orderingExt`,
  `Cslib.Logic.PL.CNF.two_pow_le_minTreeSize_add_one_orderingExt`: every tree-like resolution
  refutation of `orderingExt n` has at least `2 ^ (n / 2 - 1) - 1` nodes.
* `Cslib.Logic.PL.CNF.bonet_galesi_size_width_optimality`: asymptotic optimality of the
  Ben-Sasson–Wigderson size–width tradeoff.
* `Cslib.Logic.PL.CNF.dag_vs_treelike_resolution_separation`: `O(n³)` DAG vs. `2 ^ Ω(n)` tree-like
  resolution separation on `3`-CNFs.

## References

* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
* [Y. Filmus, M. Lauria, M. Mikša, J. Nordström, M. Vinyals, *From small space to small width in
  resolution*][FilmusLauriaMiksaNordstromVinyals2014]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
-/

public section

namespace Cslib.Logic.PL

open scoped Finset

namespace CNF

/-! ### Bonet–Galesi `⌊n / 2⌋`-pebble Duplicator strategy on `EGT_n` -/

/-- Elements of `Fin n` referenced by a variable of `EGT_n` under predecessor map `pred`: at most
`2` elements per variable. -/
private def protectedElements {n : ℕ} (pred : Fin n → Fin n) : OrdExtVar n → Finset (Fin n)
  | .inl (i, j) => {i, j}
  | .inr (j, _) => {j, pred j}

private theorem card_biUnion_protectedElements_le {n : ℕ} (pred : Fin n → Fin n)
    (d : Finset (OrdExtVar n)) :
    #(d.biUnion (protectedElements pred)) ≤ 2 * #d :=
  Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ => 2) fun x _ => by
      cases x <;> exact Finset.card_le_two).trans_eq (by simp [Nat.mul_comm])

/-- A rank-and-predecessor assignment `ordExtAssign r pred` with `r (pred j) < r j` on every
element `j` having a pebbled extension variable in `d` falsifies no clause of `orderingExt n` on
`d`. -/
private theorem not_falsifies_ordExtAssign {n : ℕ} {r : Fin n → ℕ} {pred : Fin n → Fin n}
    {d : Finset (OrdExtVar n)} (hr : ∀ j k, .inr (j, k) ∈ d → r (pred j) < r j)
    {c : Clause (OrdExtVar n)} (hc : c ∈ orderingExt n) :
    ¬ Falsifies (ordExtAssign r pred) d c := by
  intro h
  rcases mem_orderingExt.1 hc with
    ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, k, -, -, -, rfl⟩
  · have := (h _ List.mem_cons_self).2
    simp [ordExtAssign] at this
  · have h₁ := (h _ List.mem_cons_self).2
    have := (pred j).isLt
    grind [ordExtAssign]
  · unfold ordExtStepClause at h
    split_ifs at h with hkj
    · have h₁ := h (.inr (j, k.castSucc), false) (by simp)
      have h₂ := (h (.inr (j, k.succ), true) (by simp)).2
      have := hr j k.castSucc h₁.1
      have := h₁.2
      grind [ordExtAssign, Fin.ext_iff]
    · have h₁ := h (.inr (j, k.castSucc), false) (by simp)
      have h₂ := (h (.inl (k, j), true) (by simp)).2
      have h₃ := (h (.inr (j, k.succ), true) (by simp)).2
      have := hr j k.castSucc h₁.1
      have := h₁.2
      grind [ordExtAssign, Fin.ext_iff]
  · have := (h (.inl (i, j), false) (by simp [ordExtAsymClause])).2
    have := (h (.inl (j, i), false) (by simp [ordExtAsymClause])).2
    grind [ordExtAssign]
  · have := (h (.inl (i, j), false) (by simp [ordExtTransClause])).2
    have := (h (.inl (j, k), false) (by simp [ordExtTransClause])).2
    have := (h (.inl (i, k), true) (by simp [ordExtTransClause])).2
    grind [ordExtAssign]

/-- Positions of Duplicator's `⌊n / 2⌋`-pebble strategy on `orderingExt n`. -/
private def OrdExtPos (n : ℕ) (σ : OrdExtVar n → Bool) (d : Finset (OrdExtVar n)) : Prop :=
  #d ≤ n / 2 ∧
    ∃ (r : Fin n → ℕ) (pred : Fin n → Fin n),
      (∀ j k, .inr (j, k) ∈ d → r (pred j) < r j) ∧
      ∀ x ∈ d, σ x = ordExtAssign r pred x

private theorem orderingExtStrategy_extend (n : ℕ) {σ : OrdExtVar n → Bool}
    {d : Finset (OrdExtVar n)} (h : OrdExtPos n σ d) (hd : #d < n / 2) (v : OrdExtVar n) :
    ∃ τ : OrdExtVar n → Bool, (∀ x ∈ d, τ x = σ x) ∧ OrdExtPos n τ (insert v d) := by
  obtain ⟨-, r, pred, hr, hσ⟩ := h
  have hcard' : #(insert v d) ≤ n / 2 := (Finset.card_insert_le v d).trans hd
  by_cases hreuse : ∀ j k, v = .inr (j, k) → ∃ k', .inr (j, k') ∈ d
  · refine ⟨ordExtAssign r pred, fun x hx => (hσ x hx).symm, hcard', r, pred, ?_, fun _ _ => rfl⟩
    intro j' k' hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · obtain ⟨k'', hk''⟩ := hreuse j' k' h.symm
      exact hr j' k'' hk''
    · exact hr j' k' h
  · push Not at hreuse
    obtain ⟨j, k, rfl, hj⟩ := hreuse
    let P : Finset (Fin n) := d.biUnion (protectedElements pred)
    have hPcard : #P ≤ 2 * #d := card_biUnion_protectedElements_le pred d
    obtain ⟨u, hu⟩ : ∃ u : Fin n, u ∉ insert j P := by finset_card
    have hnotu {x : Fin n} (hx : x ∈ P) : x ≠ u := fun h =>
      hu (Finset.mem_insert_of_mem (h ▸ hx))
    have hmemP {x : OrdExtVar n} {a : Fin n} (hx : x ∈ d) (ha : a ∈ protectedElements pred x) :
        a ≠ u := hnotu (Finset.mem_biUnion.2 ⟨x, hx, ha⟩)
    let r' : Fin n → ℕ := fun x => if x = u then 0 else r x + 1
    let pred' : Fin n → Fin n := Function.update pred j u
    refine ⟨ordExtAssign r' pred', fun x hx => ?_, hcard', r', pred', ?_, fun _ _ => rfl⟩
    · rw [hσ x hx]
      rcases x with ⟨a, b⟩ | ⟨a, b⟩
      · have ha : a ≠ u := hmemP hx (by simp [protectedElements])
        have hb : b ≠ u := hmemP hx (by simp [protectedElements])
        simp [ordExtAssign, r', ha, hb]
      · have ha : a ≠ j := fun h => hj b (h ▸ hx)
        simp [ordExtAssign, pred', Function.update_of_ne ha]
    · intro j' k' hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · rcases Sum.inr.inj h with ⟨rfl, rfl⟩
        have hju : j ≠ u := fun h => hu (h ▸ Finset.mem_insert_self j P)
        simp [r', pred', hju]
      · have hj'_j : j' ≠ j := fun heq => hj k' (heq ▸ h)
        have hj'_u : j' ≠ u := hmemP h (by simp [protectedElements])
        have hp_u : pred j' ≠ u := hmemP h (by simp [protectedElements])
        simpa [r', pred', Function.update_of_ne hj'_j, hj'_u, hp_u] using hr j' k' h

/-- **Bonet–Galesi `⌊n / 2⌋`-pebble Duplicator strategy on `EGT_n`** [BonetGalesi2001]
[AtseriasDalmau2008]: partial assignments on at most `n / 2` variables agreeing with some rank
function `r` and predecessor pointer `pred` with `r (pred j) < r j` on every pebbled extension
coordinate `j`. -/
def orderingExtStrategy (n : ℕ) : DuplicatorStrategy (orderingExt n) (n / 2) where
  Mem := OrdExtPos n
  nonempty := ⟨fun _ => false, ∅, Nat.zero_le _, fun _ => 0, id, by simp, by simp⟩
  card_le h := h.1
  restrict := fun ⟨hcard, r, pred, hr, hσ⟩ hed =>
    ⟨(Finset.card_le_card hed).trans hcard, r, pred,
      fun j k hjk => hr j k (hed hjk), fun x hx => hσ x (hed hx)⟩
  extend := orderingExtStrategy_extend n
  not_falsifies := fun ⟨_, _, _, hr, hσ⟩ _ hc hf =>
    not_falsifies_ordExtAssign hr hc (hf.congr fun x hx => (hσ x hx).symm)

/-! ### Resolution width, clause space, and tree-like size lower bounds for `EGT_n` -/

/-- **Bonet–Galesi width lower bound** [BonetGalesi2001]: every resolution refutation of the
`3`-CNF extended ordering principle `orderingExt n` has width at least `n / 2`. -/
theorem le_of_refutableInWidth_orderingExt {n w : ℕ}
    (h : (orderingExt n).RefutableInWidth w) : n / 2 ≤ w := by
  by_contra hlt
  have hS : DuplicatorStrategy (orderingExt n) ((n / 2 - 1) + 1) :=
    Nat.sub_add_cancel (by omega : 1 ≤ n / 2) ▸ orderingExtStrategy n
  exact hS.not_refutableInWidth (h.mono (by omega))

/-- **Clause-space lower bound for `EGT_n`** [BonetGalesi2001] [AtseriasDalmau2008]
[FilmusLauriaMiksaNordstromVinyals2014]: every resolution refutation of `orderingExt n` needs
clause space at least `n / 2`. -/
theorem le_of_refutableInSpace_orderingExt {n s : ℕ}
    (h : (orderingExt n).RefutableInSpace s) : n / 2 ≤ s := by
  have hbound :=
    (orderingExtStrategy n).add_three_le (fun _ hc => width_le_three_of_mem_orderingExt hc) h
  omega

/-- **Exponential tree-like resolution size lower bound for `EGT_n`** [BonetGalesi2001]
[EstebanToran2001]: every tree-like resolution refutation of `orderingExt n` has at least
`2 ^ (n / 2 - 1) - 1` nodes. -/
theorem two_pow_le_size_add_one_orderingExt {n : ℕ} (d : (orderingExt n).Derivation []) :
    2 ^ (n / 2 - 1) ≤ d.size + 1 := by
  by_cases h0 : n / 2 = 0
  · simp [h0]
  · exact d.two_pow_le_size_add_one fun hs => by
      have := le_of_refutableInSpace_orderingExt hs
      omega

/-- **Minimum tree-like resolution size lower bound for `EGT_n`**: for every `n : ℕ`,
`2 ^ (n / 2 - 1) ≤ minTreeSize (orderingExt n) + 1` in `ℕ∞` (with `minTreeSize (orderingExt 0) = ⊤`
since `orderingExt 0` is satisfiable). -/
theorem two_pow_le_minTreeSize_add_one_orderingExt {n : ℕ} :
    (2 : ℕ∞) ^ (n / 2 - 1) ≤ minTreeSize (orderingExt n) + 1 := by
  have hmin : ((2 ^ (n / 2 - 1) - 1 : ℕ) : ℕ∞) ≤ minTreeSize (orderingExt n) :=
    le_minTreeSize_of_forall fun d => ENat.natCast_le_natCast.2 <| by
      have := two_pow_le_size_add_one_orderingExt d
      omega
  have heq : (2 : ℕ∞) ^ (n / 2 - 1) = ((2 ^ (n / 2 - 1) - 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  exact heq ▸ add_le_add_left hmin 1

/-! ### Optimality of the size–width tradeoff and DAG-vs-tree-like separation -/

/-- **Bonet–Galesi (2001) asymptotic optimality of the Ben-Sasson–Wigderson size–width tradeoff**
[BonetGalesi2001] [Stalmarck1996] [BenSassonWigderson2001]: for every `n ≥ 1`, `orderingExt n` is a
`3`-CNF on at most `2 * n ^ 2` variables having a polynomial-size general (DAG-like) resolution
refutation of at most `5 * n ^ 3` lines while every resolution refutation requires width at least
`n / 2 = Ω(√N)`. -/
theorem bonet_galesi_size_width_optimality {n : ℕ} (hn : 1 ≤ n) :
    (∀ c ∈ orderingExt n, c.width ≤ 3) ∧
      (orderingExt n).vars.toFinset.card ≤ 2 * n ^ 2 ∧
      (orderingExt n).RefutableInSize (5 * n ^ 3) ∧
      ∀ w, (orderingExt n).RefutableInWidth w → n / 2 ≤ w :=
  ⟨fun _ hc => width_le_three_of_mem_orderingExt hc,
    card_vars_orderingExt_le n,
    refutableInSize_orderingExt hn,
    fun _ hw => le_of_refutableInWidth_orderingExt hw⟩

/-- **Exponential separation between general (DAG-like) and tree-like resolution**
[BonetGalesi2001] [Stalmarck1996] [EstebanToran2001]: for every `n ≥ 1`, the `3`-CNF `orderingExt n`
has an `O(n³)` DAG resolution refutation (`≤ 5 * n ^ 3` lines), yet requires clause space at least
`n / 2` and tree-like resolution size at least `2 ^ (n / 2 - 1) - 1`. -/
theorem dag_vs_treelike_resolution_separation {n : ℕ} (hn : 1 ≤ n) :
    (∀ c ∈ orderingExt n, c.width ≤ 3) ∧
      (orderingExt n).RefutableInSize (5 * n ^ 3) ∧
      (∀ s, (orderingExt n).RefutableInSpace s → n / 2 ≤ s) ∧
      (∀ d : (orderingExt n).Derivation [], 2 ^ (n / 2 - 1) ≤ d.size + 1) ∧
      (2 : ℕ∞) ^ (n / 2 - 1) ≤ minTreeSize (orderingExt n) + 1 :=
  ⟨fun _ hc => width_le_three_of_mem_orderingExt hc,
    refutableInSize_orderingExt hn,
    fun _ hs => le_of_refutableInSpace_orderingExt hs,
    fun d => two_pow_le_size_add_one_orderingExt d,
    two_pow_le_minTreeSize_add_one_orderingExt⟩

end CNF

end Cslib.Logic.PL
