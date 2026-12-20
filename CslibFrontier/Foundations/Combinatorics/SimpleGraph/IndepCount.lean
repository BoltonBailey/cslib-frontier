/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Clique.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card

/-!
# Bounding 2-SAT solutions by the number of independent sets

Every edge of a 2-SAT instance on a simple graph `G = (V, E)` forbids at least one of the four
Boolean value pairs `(b_u, b_v) ∈ Bool × Bool` across its endpoints. Aligning polarities one vertex
at a time (`Finset.card_union_add_card_inter`) shows that the number of satisfying truth
assignments never exceeds `G.indepSetCount`, the number of independent sets of `G` (realized when
every edge forbids `(true, true)`).

## Main definitions

* `SimpleGraph.indepSetCount`: the number `i(G)` of independent sets of a finite simple graph.

## Main results

* `SimpleGraph.ncard_indepIndicator_eq_indepSetCount`: Boolean indicator assignments with no
  adjacent `true` pair are counted by `G.indepSetCount`.
* `SimpleGraph.ncard_le_indepSetCount_of_forall_adj`: any set of Boolean assignments forbidding at
  least one pair of values on every edge of `G` has cardinality at most `G.indepSetCount`.
* `SimpleGraph.indepSetCount_bot`: the edgeless graph on `V` has `2 ^ |V|` independent sets.
* `SimpleGraph.indepSetCount_star`: a star with `d` leaves has `2 ^ d + 1` independent sets.
* `SimpleGraph.indepSetCount_pathGraph`: the `n`-vertex path `P_n` has `F_{n + 2}` independent
  sets.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*}

/-- The number `i(G)` of independent sets of a finite simple graph `G`. The finite vertex type
ensures that `Set.ncard` counts independent sets rather than returning `0` on an infinite family
(such as `∅` and all singletons). -/
-- Finiteness restricts the public domain; `ncard` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def indepSetCount [Finite V] (G : SimpleGraph V) : ℕ :=
  {s : Set V | G.IsIndepSet s}.ncard

/-- Every finite simple graph has at least one independent set (`∅`), so `0 < G.indepSetCount`. -/
theorem indepSetCount_pos [Finite V] (G : SimpleGraph V) : 0 < G.indepSetCount :=
  (ncard_pos (toFinite _)).mpr ⟨∅, by simp⟩

/-- Counting Boolean indicator assignments with no adjacent `true` pair equals `G.indepSetCount`. -/
theorem ncard_indepIndicator_eq_indepSetCount [Finite V] (G : SimpleGraph V) :
    {x : V → Bool | ∀ u w, G.Adj u w → ¬(x u = true ∧ x w = true)}.ncard = G.indepSetCount := by
  classical
  refine ncard_congr (fun x _ => {v | x v = true})
    (fun x hx u hu w hw _ hadj => hx u w hadj ⟨hu, hw⟩)
    (fun x y _ _ h => funext fun v => Bool.eq_iff_iff.mpr (Set.ext_iff.mp h v))
    (fun s hs => ⟨fun v => decide (v ∈ s), fun u w hadj ⟨hu, hw⟩ =>
      hs (of_decide_eq_true hu) (of_decide_eq_true hw) (G.ne_of_adj hadj) hadj,
      Set.ext fun _ => decide_eq_true_iff⟩)

/-- Boolean indicators of independent sets: assignments with no adjacent `true` pair. -/
private def IsIndepVec (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∀ u w, G.Adj u w → ¬(x u = true ∧ x w = true)

private theorem ncard_isIndepVec [Finite V] (G : SimpleGraph V) :
    {x : V → Bool | IsIndepVec G x}.ncard = G.indepSetCount :=
  G.ncard_indepIndicator_eq_indepSetCount

section PolarityHelpers

variable [DecidableEq V]

/-- Flip every forbidden polarity at vertex `v₀` to `true`. -/
private def flipAt (v₀ : V) (p : V → V → Bool × Bool) (u w : V) : Bool × Bool :=
  (if u = v₀ then true else (p u w).1, if w = v₀ then true else (p u w).2)

private theorem flipAt_symm (G : SimpleGraph V) {v₀ : V} {p : V → V → Bool × Bool}
    (hp : ∀ u w, G.Adj u w → p w u = (p u w).swap) :
    ∀ u w, G.Adj u w → flipAt v₀ p w u = (flipAt v₀ p u w).swap := fun u w hadj => by
  ext <;> simp [flipAt, hp u w hadj]

end PolarityHelpers

section PolarityCompression

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Assignments avoiding the forbidden pair `p u w` on every edge `G.Adj u w`. -/
private def twoSatFinset (p : V → V → Bool × Bool) : Finset (V → Bool) :=
  Finset.univ.filter fun x => ∀ u w, G.Adj u w → ¬(x u = (p u w).1 ∧ x w = (p u w).2)

/-- One step of vertex polarity compression: replacing `p` by `flipAt v₀ p` never decreases the
number of satisfying assignments. -/
private theorem card_twoSatFinset_le_flipAt (v₀ : V) {p : V → V → Bool × Bool}
    (hp : ∀ u w, G.Adj u w → p w u = (p u w).swap) :
    (twoSatFinset G p).card ≤ (twoSatFinset G (flipAt v₀ p)).card := by
  set R : Finset (V → Bool) := Finset.univ.filter fun x =>
    x v₀ = false ∧ ∀ u w, u ≠ v₀ → w ≠ v₀ → G.Adj u w → ¬(x u = (p u w).1 ∧ x w = (p u w).2)
  have split_card (q : V → V → Bool × Bool)
      (hq : ∀ u w, G.Adj u w → q w u = (q u w).swap)
      (hrest : ∀ u w, u ≠ v₀ → w ≠ v₀ → q u w = p u w) :
      (twoSatFinset G q).card =
        (R.filter fun x => ∀ w, G.Adj v₀ w → (q v₀ w).1 = false → x w ≠ (q v₀ w).2).card +
        (R.filter fun x => ∀ w, G.Adj v₀ w → (q v₀ w).1 = true → x w ≠ (q v₀ w).2).card := by
    have slice_card (b : Bool) :
        ((twoSatFinset G q).filter fun x => x v₀ = b).card =
          (R.filter fun x => ∀ w, G.Adj v₀ w → (q v₀ w).1 = b → x w ≠ (q v₀ w).2).card := by
      refine Finset.card_bij' (fun x _ => Function.update x v₀ false)
        (fun x _ => Function.update x v₀ b) (fun x hx => ?_) (fun x hx => ?_) ?_ ?_
      · simp only [twoSatFinset, R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨⟨Function.update_self .., fun u w hu hw hadj => ?_⟩, fun w hadj hqb hxw => ?_⟩
        · simpa [hu, hw, hrest u w hu hw] using hx.1 u w hadj
        · rw [Function.update_of_ne (G.ne_of_adj hadj).symm] at hxw
          exact hx.1 v₀ w hadj ⟨hx.2.trans hqb.symm, hxw⟩
      · simp only [twoSatFinset, R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨fun u w hadj ⟨hyu, hyw⟩ => ?_, Function.update_self ..⟩
        by_cases hu : u = v₀
        · subst u
          rw [Function.update_self] at hyu
          rw [Function.update_of_ne (G.ne_of_adj hadj).symm] at hyw
          exact hx.2 w hadj hyu.symm hyw
        by_cases hw : w = v₀
        · subst w
          rw [Function.update_self] at hyw
          rw [Function.update_of_ne (G.ne_of_adj hadj)] at hyu
          have hsym := hq v₀ u hadj.symm
          exact hx.2 u hadj.symm (by rw [hyw, hsym, Prod.snd_swap])
            (by rw [hyu, hsym, Prod.fst_swap])
        · rw [Function.update_of_ne hu] at hyu
          rw [Function.update_of_ne hw] at hyw
          rw [hrest u w hu hw] at hyu hyw
          exact hx.1.2 u w hu hw hadj ⟨hyu, hyw⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [Function.update_idem, ← hx.2, Function.update_eq_self]
      · intro x hx
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Function.update_idem, ← hx.1.1, Function.update_eq_self]
    rw [← Finset.card_filter_add_card_filter_not (s := twoSatFinset G q)
      (p := fun x => x v₀ = false)]
    simpa only [Bool.not_eq_false] using congrArg₂ (· + ·) (slice_card false) (slice_card true)
  have hp_card := split_card p hp (fun _ _ _ _ => rfl)
  have hflip_card := split_card (flipAt v₀ p) (flipAt_symm G hp)
    (fun u w hu hw => by simp [flipAt, hu, hw])
  set A := R.filter fun x => ∀ w, G.Adj v₀ w → (p v₀ w).1 = false → x w ≠ (p v₀ w).2
  set B := R.filter fun x => ∀ w, G.Adj v₀ w → (p v₀ w).1 = true → x w ≠ (p v₀ w).2
  have hA' : (R.filter fun x =>
      ∀ w, G.Adj v₀ w → (flipAt v₀ p v₀ w).1 = false → x w ≠ (flipAt v₀ p v₀ w).2) = R := by
    ext x
    simp [flipAt]
  have hB' : (R.filter fun x =>
      ∀ w, G.Adj v₀ w → (flipAt v₀ p v₀ w).1 = true → x w ≠ (flipAt v₀ p v₀ w).2) = A ∩ B := by
    ext x
    simp only [Finset.mem_inter, A, B, Finset.mem_filter, flipAt, ↓reduceIte, true_imp_iff]
    refine ⟨fun ⟨hxR, hall⟩ => ⟨⟨hxR, fun w hadj _ => by
      simpa [(G.ne_of_adj hadj).symm] using hall w hadj⟩,
      ⟨hxR, fun w hadj _ => by simpa [(G.ne_of_adj hadj).symm] using hall w hadj⟩⟩,
      fun ⟨⟨hxR, hA0⟩, ⟨_, hB1⟩⟩ => ⟨hxR, fun w hadj => ?_⟩⟩
    have hw : w ≠ v₀ := (G.ne_of_adj hadj).symm
    simp only [hw, ↓reduceIte]
    cases h01 : (p v₀ w).1
    exacts [hA0 w hadj h01, hB1 w hadj h01]
  rw [hp_card, hflip_card, hA', hB', ← Finset.card_union_add_card_inter A B]
  exact Nat.add_le_add_right
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ R)
      (Finset.filter_subset _ R))) _

private theorem card_twoSatFinset_le_allTrue {p : V → V → Bool × Bool}
    (hp : ∀ u w, G.Adj u w → p w u = (p u w).swap) :
    (twoSatFinset G p).card ≤ (twoSatFinset G fun _ _ => (true, true)).card := by
  suffices ∀ s : Finset V, ∀ q : V → V → Bool × Bool,
      (∀ u w, G.Adj u w → q w u = (q u w).swap) →
      (∀ v ∉ s, ∀ w, (q v w).1 = true ∧ (q w v).2 = true) →
      (twoSatFinset G q).card ≤ (twoSatFinset G fun _ _ => (true, true)).card from
    this Finset.univ p hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro q _ hq
    have heq : q = fun _ _ => (true, true) := by
      funext u w
      exact Prod.ext (hq u (Finset.notMem_empty _) w).1 (hq w (Finset.notMem_empty _) u).2
    rw [heq]
  | @insert v₀ s _ ih =>
    intro q hq hqs
    refine (card_twoSatFinset_le_flipAt G v₀ hq).trans (ih (flipAt v₀ q) (flipAt_symm G hq) ?_)
    intro v hv w
    by_cases hvv₀ : v = v₀
    · simp [flipAt, hvv₀]
    · have h := hqs v (by simp [Finset.mem_insert, hvv₀, hv]) w
      simp [flipAt, h.1, h.2]

end PolarityCompression

/-- **2-SAT solutions are at most `i(G)`.** If for every adjacent pair `G.Adj u w` in a finite
simple graph `G`, at least one pair of Boolean values `(bu, bw)` is forbidden across `S`, then
`S.ncard ≤ G.indepSetCount`. -/
theorem ncard_le_indepSetCount_of_forall_adj [Finite V] (G : SimpleGraph V)
    {S : Set (V → Bool)}
    (hS : ∀ ⦃u w⦄, G.Adj u w → ∃ bu bw : Bool, ∀ x ∈ S, ¬(x u = bu ∧ x w = bw)) :
    S.ncard ≤ G.indepSetCount := by
  classical
  cases nonempty_fintype V
  set e := Fintype.equivFin V
  let raw : V → V → Bool × Bool := fun u w =>
    if h : G.Adj u w then ((hS h).choose, (hS h).choose_spec.choose) else (true, true)
  let p : V → V → Bool × Bool := fun u w =>
    if e u < e w then raw u w else (raw w u).swap
  have hp : ∀ u w, G.Adj u w → p w u = (p u w).swap := by
    intro u w hadj
    have hne : e u ≠ e w := e.injective.ne (G.ne_of_adj hadj)
    rcases lt_or_gt_of_ne hne with h | h <;> simp [p, h, asymm h]
  have hsub : S ⊆ (twoSatFinset G p : Set (V → Bool)) := by
    intro x hx
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun u w hadj => ?_⟩)
    have hne : e u ≠ e w := e.injective.ne (G.ne_of_adj hadj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [p, hlt, ↓reduceIte, raw, hadj, ↓reduceDIte]
      exact (hS hadj).choose_spec.choose_spec x hx
    · have hnlt : ¬e u < e w := asymm hgt
      simp only [p, hnlt, ↓reduceIte, raw, hadj.symm, ↓reduceDIte, Prod.swap_prod_mk]
      rintro ⟨hxu, hxw⟩
      exact (hS hadj.symm).choose_spec.choose_spec x hx ⟨hxw, hxu⟩
  have hindep : (twoSatFinset G fun _ _ => (true, true)).card = G.indepSetCount := by
    rw [← ncard_coe_finset, ← ncard_isIndepVec G]
    refine congrArg Set.ncard (Set.ext fun x => ?_)
    simp [twoSatFinset, IsIndepVec]
  calc S.ncard ≤ (twoSatFinset G p : Set (V → Bool)).ncard := ncard_le_ncard hsub (toFinite _)
    _ = (twoSatFinset G p).card := ncard_coe_finset _
    _ ≤ (twoSatFinset G fun _ _ => (true, true)).card := card_twoSatFinset_le_allTrue G hp
    _ = G.indepSetCount := hindep

/-! ### Exact independent-set counts on basic families -/

/-- The edgeless graph on a finite vertex type `V` has `2 ^ |V|` independent sets. -/
@[simp] theorem indepSetCount_bot [Finite V] :
    (⊥ : SimpleGraph V).indepSetCount = 2 ^ Nat.card V := by
  have huniv : {s : Set V | (⊥ : SimpleGraph V).IsIndepSet s} = 𝒫 univ := by
    ext s
    simp [IsIndepSet, Set.Pairwise]
  rw [indepSetCount, huniv, ncard_powerset, ncard_univ]

/-- **Independent sets of a star (`K_{1, d}`).** If every edge of `G` meets `v₀` and `v₀` is
adjacent to every other vertex, then `G.indepSetCount = 2 ^ (|V| - 1) + 1`. -/
theorem indepSetCount_star [Finite V] (G : SimpleGraph V) (v₀ : V)
    (hstar : ∀ ⦃u w⦄, G.Adj u w → u = v₀ ∨ w = v₀)
    (hfull : ∀ w, w ≠ v₀ → G.Adj v₀ w) :
    G.indepSetCount = 2 ^ (Nat.card V - 1) + 1 := by
  have heq : {s : Set V | G.IsIndepSet s} = insert {v₀} (𝒫 ({v₀}ᶜ)) := by
    ext s
    simp only [mem_ofPred_eq, mem_insert_iff, mem_powerset_iff, subset_compl_singleton_iff]
    constructor
    · intro hs
      by_cases hv : v₀ ∈ s
      · exact Or.inl (Subset.antisymm
          (fun w hw => by_contra fun hne => hs hv hw (Ne.symm hne) (hfull w hne))
          (singleton_subset_iff.mpr hv))
      · exact Or.inr hv
    · rintro (rfl | hv) u hu w hw hne hadj
      · exact hne (hu.trans hw.symm)
      · exact (hstar hadj).elim (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hw))
  rw [indepSetCount, heq, ncard_insert_of_notMem (by simp), ncard_powerset, ncard_compl,
    ncard_singleton]

/-- Appending `b` to an assignment `y` on `P_n` gives an independent indicator on `P_{n + 1}` iff
`y` is independent and `b` is not `true` next to a `true` last vertex of `y`. -/
private theorem isIndepVec_snoc_pathGraph {n : ℕ} (y : Fin n → Bool) (b : Bool) :
    IsIndepVec (pathGraph (n + 1)) (Fin.snoc y b) ↔
      IsIndepVec (pathGraph n) y ∧ ∀ i : Fin n, i.val + 1 = n → b = true → y i = false := by
  have hlast (i : Fin n) : (pathGraph (n + 1)).Adj i.castSucc (Fin.last n) ↔ i.val + 1 = n := by
    simp only [pathGraph_adj, Fin.val_castSucc, Fin.val_last]
    omega
  refine ⟨fun h => ⟨fun i j hadj hij =>
      h i.castSucc j.castSucc (by simpa [pathGraph_adj] using hadj) (by simpa using hij),
    fun i hi hb => Bool.eq_false_iff.mpr fun hyi => h _ _ ((hlast i).mpr hi) (by simp [hyi, hb])⟩,
    fun ⟨hy, hend⟩ i j => ?_⟩
  have hlc (i : Fin n) (hadj : (pathGraph (n + 1)).Adj i.castSucc (Fin.last n))
      (hi : y i = true) (hb : b = true) : False :=
    Bool.false_ne_true ((hend i ((hlast i).mp hadj) hb).symm.trans hi)
  refine Fin.lastCases (Fin.lastCases (fun hadj _ => (pathGraph _).irrefl hadj)
    (fun j hadj ⟨hi, hj⟩ => hlc j hadj.symm (by simpa using hj) (by simpa using hi)) j)
    (fun i => Fin.lastCases
      (fun hadj ⟨hi, hj⟩ => hlc i hadj (by simpa using hi) (by simpa using hj))
      (fun j hadj ⟨hi, hj⟩ => hy i j (by simpa [pathGraph_adj] using hadj)
        ⟨by simpa using hi, by simpa using hj⟩) j) i

/-- **Independent sets of a path (`i(P_n) = F_{n + 2}`).** The `n`-vertex path `pathGraph n` has
`Nat.fib (n + 2)` independent sets (`1, 2, 3, 5, 8, ...` for `n = 0, 1, 2, 3, 4, ...`). -/
theorem indepSetCount_pathGraph : ∀ n : ℕ, (pathGraph n).indepSetCount = Nat.fib (n + 2)
  | 0 => by
    have hbot : pathGraph 0 = ⊥ := by
      ext i
      exact i.elim0
    rw [hbot, indepSetCount_bot]
    simp
  | 1 => by
    have hbot : pathGraph 1 = ⊥ := by
      ext i j
      simp only [pathGraph_adj, bot_adj, iff_false]
      omega
    rw [hbot, indepSetCount_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  | n + 2 => by
    rw [← ncard_isIndepVec]
    set S := {x : Fin (n + 2) → Bool | IsIndepVec (pathGraph (n + 2)) x}
    set S0 := {x ∈ S | x (Fin.last (n + 1)) = false}
    set S1 := {x ∈ S | x (Fin.last (n + 1)) = true}
    have hunion : S = S0 ∪ S1 := by
      ext x
      cases hx : x (Fin.last (n + 1)) <;> simp [S0, S1, hx]
    have hdisj : Disjoint S0 S1 :=
      Set.disjoint_left.mpr fun _ hx0 hx1 => Bool.false_ne_true (hx0.2.symm.trans hx1.2)
    have hcard0 : S0.ncard = (pathGraph (n + 1)).indepSetCount := by
      rw [← ncard_isIndepVec]
      symm
      refine ncard_congr (fun y _ => Fin.snoc y false)
        (fun y hy => ⟨(isIndepVec_snoc_pathGraph y false).mpr ⟨hy, by simp⟩, by simp⟩)
        (fun x y _ _ h => funext fun i => by simpa using congrFun h i.castSucc)
        (fun x ⟨hx, hxlast⟩ => ⟨Fin.init x, ?_, by rw [← hxlast, Fin.snoc_init_self]⟩)
      rw [← Fin.snoc_init_self x, hxlast] at hx
      exact ((isIndepVec_snoc_pathGraph _ false).mp hx).1
    have hcard1 : S1.ncard = (pathGraph n).indepSetCount := by
      rw [← ncard_isIndepVec]
      symm
      refine ncard_congr (fun z _ => Fin.snoc (Fin.snoc z false) true)
        (fun z hz => ⟨(isIndepVec_snoc_pathGraph _ true).mpr
          ⟨(isIndepVec_snoc_pathGraph z false).mpr ⟨hz, by simp⟩,
            fun i hi _ => by rw [show i = Fin.last n from Fin.ext (by simpa using hi),
              Fin.snoc_last]⟩, by simp⟩)
        (fun x y _ _ h => funext fun i => by simpa using congrFun h i.castSucc.castSucc)
        (fun x ⟨hx, hxlast⟩ => ?_)
      rw [← Fin.snoc_init_self x, hxlast] at hx
      obtain ⟨hx', hend⟩ := (isIndepVec_snoc_pathGraph _ true).mp hx
      have hpen : Fin.init x (Fin.last n) = false := hend (Fin.last n) (by simp) rfl
      rw [← Fin.snoc_init_self (Fin.init x), hpen] at hx'
      exact ⟨Fin.init (Fin.init x), ((isIndepVec_snoc_pathGraph _ false).mp hx').1,
        by rw [← hpen, Fin.snoc_init_self, ← hxlast, Fin.snoc_init_self]⟩
    rw [hunion, ncard_union_eq hdisj (toFinite _) (toFinite _), hcard0, hcard1,
      indepSetCount_pathGraph (n + 1), indepSetCount_pathGraph n, add_comm, ← Nat.fib_add_two]

end SimpleGraph
