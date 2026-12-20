/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Tactic.FinsetCard

/-!
# Bondy–Chvátal Hamiltonian Closure, Ore's Theorem, and Dirac's Theorem

Zero-`Real` formalization of the Ore–Bondy–Chvátal 2-opt edge-addition invariance, the synchronous
iterated Bondy–Chvátal closure, and the classical degree-sum theorems of Ore (1960) and Dirac
(1952).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.addSingleEdge`: adding a single edge between two
  vertices of a `SimpleGraph`.
* `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalStep`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosureAux`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosure`: synchronous Bondy–Chvátal
  closure step and iterated canonical closure.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_addSingleEdge`: Ore–Bondy–Chvátal
  2-opt edge-addition invariance.
* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_bondyChvatalClosure`: Bondy–Chvátal
  Hamiltonian closure fixed-point and equivalence theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.ore_isHamiltonian`,
  `Cslib.Combinatorics.HamiltonianAndGallai.dirac_isHamiltonian`: Ore's and Dirac's theorems.

## Implementation notes

Hamiltonian cycles on `n = Fintype.card V ≥ 3` vertices are manipulated via cyclic bijections
`f : Fin n ≃ V` with consecutive wrap-around adjacency (`isHamiltonian_iff_exists_cycEquiv`),
which avoids `SimpleGraph.Walk` path-surgery boilerplate during 2-opt suffix reversals. The
Bondy–Chvátal closure is defined computably by iterating `bondyChvatalStep` `n * n` times while
carrying its `DecidableRel` witness in a `PSigma`, ensuring stabilization because a simple graph on
`n` vertices has strictly fewer than `n * n` edges.

## References

* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. (3) **2** (1952),
  69–81.
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), no. 1, 55.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Cyclic Hamiltonian bijections -/

/-- A finite simple graph on at least `3` vertices is Hamiltonian iff its vertices admit a cyclic
bijection `f : Fin (Fintype.card V) ≃ V` with consecutive wrap-around edges. -/
lemma isHamiltonian_iff_exists_cycEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  set n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  have hstep (x y : Fin n) :
      (x - y).val = 1 ↔ x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    rw [show (⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = y + ⟨1, by omega⟩ from
      Fin.ext (Fin.val_add y ⟨1, by omega⟩).symm, ← sub_eq_iff_eq_add', Fin.ext_iff]
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard,
    SimpleGraph.isContained_iff_exists_le_comap]
  refine ⟨fun ⟨f, hle⟩ => ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, Fintype.card_fin n⟩), fun i =>
      hle (SimpleGraph.cycleGraph_adj'.mpr (.inr ((hstep _ i).mpr rfl)))⟩,
    fun ⟨f, hadj⟩ => ⟨f.toEmbedding, fun a b hab =>
      (SimpleGraph.cycleGraph_adj'.mp hab).elim (fun h => (hstep a b).mp h ▸ (hadj b).symm)
        fun h => (hstep b a).mp h ▸ hadj a⟩⟩

/-! ### Single-edge addition and Ore–Bondy–Chvátal 2-opt invariance -/

/-- Adding a single edge between vertices `u` and `v` in `G`. -/
@[expose] def addSingleEdge {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelAddSingleEdgeAdj {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (addSingleEdge G u v).Adj :=
  fun _ _ => by
    unfold addSingleEdge
    dsimp only
    infer_instance

/-- Break a cyclic bijection of `addSingleEdge G u v` at an index `k` whose step is not in `G` to
obtain a spanning path in `G` from `u` to `v`. -/
private lemma spanningPath_of_cycEquiv_addSingleEdge {V : Type u} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hcard : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V)
    (hf : ∀ i : Fin (Fintype.card V),
      (addSingleEdge G u v).Adj (f i)
        (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩))
    {k : Fin (Fintype.card V)}
    (hk : ¬ G.Adj (f k) (f ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)) :
    ∃ g : Fin (Fintype.card V) ≃ V,
      g ⟨0, by omega⟩ = u ∧ g ⟨Fintype.card V - 1, by omega⟩ = v ∧
      ∀ i : Fin (Fintype.card V - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := by
  let n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have hnext (i : Fin n) (h) : (⟨(i.val + 1) % n, h⟩ : Fin n) = i + e1 :=
    Fin.ext (Fin.val_add i e1).symm
  have hf' (i : Fin n) : (addSingleEdge G u v).Adj (f i) (f (i + e1)) :=
    hnext i _ ▸ hf i
  have hk' : ¬ G.Adj (f k) (f (k + e1)) := hnext k _ ▸ hk
  have hs (i : Fin n) (h : ¬ G.Adj (f i) (f (i + e1))) : s(f i, f (i + e1)) = s(u, v) :=
    ((hf' i).resolve_left h).2.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl)
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ Sym2.eq_swap
  have hother (j : Fin n) (hjk : j ≠ k) : G.Adj (f j) (f (j + e1)) := by
    by_contra hj
    rcases Sym2.eq_iff.mp ((hs j hj).trans (hs k hk').symm) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hjk (f.injective h1)
    · have hv : (e1 + e1).val = 0 := congrArg Fin.val
        (add_left_cancel (a := k) (b := e1 + e1) (c := 0)
          (by rw [← add_assoc, ← f.injective h1, f.injective h2, add_zero]))
      simp only [Fin.val_add, e1, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
      omega
  let rot : Equiv.Perm (Fin n) := Equiv.addRight (k + e1)
  let g0 : Fin n ≃ V := rot.trans f
  have hg0_step : ∀ i : Fin (n - 1), G.Adj (g0 ⟨i.val, by omega⟩) (g0 ⟨i.val + 1, by omega⟩) := by
    intro i
    have hne : rot ⟨i.val, by omega⟩ ≠ k := fun heq => by
      have hv : ((⟨i.val, by omega⟩ : Fin n) + e1).val = 0 := congrArg Fin.val
        (add_right_cancel (a := (⟨i.val, by omega⟩ : Fin n) + e1) (b := k) (c := 0)
          (by rwa [zero_add, add_right_comm, add_assoc]))
      simp only [Fin.val_add, e1, Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hv
      omega
    have hrot : rot ⟨i.val + 1, by omega⟩ = rot ⟨i.val, by omega⟩ + e1 :=
      (congrArg rot (Fin.ext ((Fin.val_add ⟨i.val, by omega⟩ e1).trans
        (Nat.mod_eq_of_lt (by omega : i.val + 1 < n))).symm)).trans
        (add_right_comm (⟨i.val, by omega⟩ : Fin n) e1 (k + e1))
    exact (hrot.symm ▸ hother _ hne :
      G.Adj (f (rot ⟨i.val, by omega⟩)) (f (rot ⟨i.val + 1, by omega⟩)))
  have hg0_zero : g0 ⟨0, by omega⟩ = f (k + e1) := congrArg f (zero_add (k + e1))
  have hg0_last : g0 ⟨n - 1, by omega⟩ = f k := by
    have hsum : (⟨n - 1, by omega⟩ : Fin n) + e1 = 0 := Fin.ext
      (by simp only [Fin.val_add, e1, show n - 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero])
    exact congrArg f
      ((add_left_comm (⟨n - 1, by omega⟩ : Fin n) k e1).trans (by rw [hsum, add_zero]))
  have hrev (a b : ℕ) (ha : a < n) (hb : b < n) (h : a + b + 1 = n) : Fin.rev ⟨a, ha⟩ = ⟨b, hb⟩ :=
    Fin.ext (Nat.sub_eq_of_eq_add (by omega : n = b + (a + 1)))
  rcases ((hf' k).resolve_left hk').2 with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
  · exact ⟨Fin.revPerm.trans g0,
      (congrArg g0 (hrev _ _ _ _ (by omega))).trans (hg0_last.trans hku),
      (congrArg g0 (hrev _ _ _ _ (by omega))).trans (hg0_zero.trans hkv),
      fun i => ((hrev (i.val + 1) (n - 2 - i.val) (by omega) (by omega) (by omega)).symm ▸
        (hrev i.val (n - 2 - i.val + 1) (by omega) (by omega) (by omega)).symm ▸
        hg0_step ⟨n - 2 - i.val, by omega⟩).symm⟩
  · exact ⟨g0, hg0_zero.trans hku, hg0_last.trans hkv, hg0_step⟩

/-- **Ore's 2-opt path-closing lemma**: a spanning path `g` from `u` to `v` whose endpoints satisfy
`Fintype.card V ≤ G.degree u + G.degree v` closes into a cyclic Hamiltonian bijection via a suffix
reversal at a crossover index. -/
private lemma exists_cycEquiv_of_spanningPath {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    {u v : V} (hdeg : Fintype.card V ≤ G.degree u + G.degree v)
    (g : Fin (Fintype.card V) ≃ V)
    (hgu : g ⟨0, by omega⟩ = u) (hgv : g ⟨Fintype.card V - 1, by omega⟩ = v)
    (hg_step : ∀ i : Fin (Fintype.card V - 1),
      G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) :
    ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  let n := Fintype.card V
  let A : Finset (Fin (n - 1)) := Finset.univ.filter fun i => G.Adj u (g ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) := Finset.univ.filter fun i => G.Adj v (g ⟨i.val, by omega⟩)
  have hdeg_card (x : V) (idx₀ : Fin n) (φ : Fin (n - 1) → Fin n)
      (hgx : g idx₀ = x) (hφ_inj : Function.Injective φ)
      (hφ_surj : ∀ j : Fin n, j ≠ idx₀ → ∃ i : Fin (n - 1), φ i = j) :
      (Finset.univ.filter fun i : Fin (n - 1) => G.Adj x (g (φ i))).card = G.degree x :=
    (G.card_neighborFinset_eq_degree x).symm ▸ Finset.card_bij (fun i _ => g (φ i))
      (fun _ hi => (G.mem_neighborFinset x _).mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => hφ_inj (g.injective h)) fun w hw =>
        let ⟨i, hi⟩ := hφ_surj (g.symm w) fun h0 => G.loopless.irrefl x
          (((g.apply_symm_apply w).symm.trans ((congrArg g h0).trans hgx)) ▸
            (G.mem_neighborFinset x w).mp hw)
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [hi, g.apply_symm_apply] using (G.mem_neighborFinset x w).mp hw⟩,
          by rw [hi, g.apply_symm_apply]⟩
  have hAcard : A.card = G.degree u := hdeg_card u ⟨0, by omega⟩
    (fun i => ⟨i.val + 1, by omega⟩) hgu
    (fun _ _ h => Fin.ext (Nat.succ_injective (congrArg Fin.val h)))
    fun j hj => ⟨⟨j.val - 1, by omega⟩, by grind⟩
  have hBcard : B.card = G.degree v := hdeg_card v ⟨n - 1, by omega⟩
    (fun i => ⟨i.val, by omega⟩) hgv
    (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)) fun j hj => ⟨⟨j.val, by grind⟩, rfl⟩
  have hinter : (A ∩ B).Nonempty := by finset_card [A, B]
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  let σFun : Fin n → Fin n := fun j =>
    if h : j.val ≤ i.val then j else ⟨n + i.val - j.val, by omega⟩
  have hσ_invol : Function.Involutive σFun := fun j => by grind
  refine ⟨hσ_invol.toPerm.trans g, fun j => ?_⟩
  change G.Adj (g (σFun j)) (g (σFun ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
  by_cases hlast : j.val = n - 1
  · have hmod : (j.val + 1) % n = 0 := (show j.val + 1 = n by omega) ▸ Nat.mod_self n
    simpa only [show σFun j = ⟨i.val + 1, by omega⟩ by grind,
      show σFun ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ by grind, hgu]
      using hi.1.2.symm
  · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hlt : j.val < i.val
    · simpa only [show σFun j = ⟨j.val, by omega⟩ by grind,
        show σFun ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = ⟨j.val + 1, by omega⟩ by grind]
        using hg_step ⟨j.val, by omega⟩
    · by_cases heqi : j.val = i.val
      · simpa only [show σFun j = ⟨i.val, by omega⟩ by grind,
          show σFun ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
            ⟨Fintype.card V - 1, by omega⟩ by grind,
          hgv] using hi.2.2.symm
      · simpa only [show σFun j = ⟨n + i.val - j.val - 1 + 1, by omega⟩ by grind,
          show σFun ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
            ⟨n + i.val - j.val - 1, by omega⟩ by grind]
          using (hg_step ⟨n + i.val - j.val - 1, by omega⟩).symm

/-- **Ore–Bondy–Chvátal edge-addition invariance** (Ore 1960; Bondy–Chvátal 1976; exact locators not
verified offline): for `3 ≤ Fintype.card V` and distinct `u, v` with
`Fintype.card V ≤ G.degree u + G.degree v`, `G` is Hamiltonian iff `addSingleEdge G u v` is
Hamiltonian. -/
theorem isHamiltonian_iff_addSingleEdge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian ↔ (addSingleEdge G u v).IsHamiltonian := by
  have _ := huv
  refine ⟨SimpleGraph.IsHamiltonian.mono fun _ _ => Or.inl, fun hH => ?_⟩
  by_cases hadjuv : G.Adj u v
  · have hEq : addSingleEdge G u v = G := by
      ext x y
      simp only [addSingleEdge]
      grind [hadjuv.symm]
    rwa [hEq] at hH
  · rw [isHamiltonian_iff_exists_cycEquiv _ hcard] at hH ⊢
    obtain ⟨f, hf⟩ := hH
    exact (em (∀ i : Fin (Fintype.card V),
        G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩))).elim
      (fun hall => ⟨f, hall⟩) fun hnot =>
      let ⟨_, hk⟩ := not_forall.mp hnot
      let ⟨g, hgu, hgv, hg_step⟩ := spanningPath_of_cycEquiv_addSingleEdge hcard f hf hk
      exists_cycEquiv_of_spanningPath hcard hdeg g hgu hgv hg_step

/-! ### Bondy–Chvátal closure, Ore's theorem, and Dirac's theorem -/

section BondyChvatalClosure

variable {V : Type u} [Fintype V]

/-- One synchronous step of the Bondy–Chvátal closure, adjoining all pairs with degree sum at
least `Fintype.card V`. -/
@[expose] def bondyChvatalStep (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v)
  symm := ⟨fun _ _ h =>
    h.elim (fun a => Or.inl a.symm) (fun ⟨hne, hd⟩ => Or.inr ⟨hne.symm, by omega⟩)⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelBondyChvatalStepAdj [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalStep G).Adj :=
  fun _ _ => by
    unfold bondyChvatalStep
    dsimp only
    infer_instance

/-- Iterated Bondy–Chvátal step carrying its computable `DecidableRel` instance. -/
@[expose] def bondyChvatalClosureAux [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Σ' H : SimpleGraph V, DecidableRel H.Adj
  | 0 => ⟨G, inferInstance⟩
  | k + 1 =>
    let s := bondyChvatalClosureAux G k
    letI := s.snd
    ⟨bondyChvatalStep s.fst, inferInstance⟩

/-- The canonical Bondy–Chvátal closure of `G`, iterated `(Fintype.card V) ^ 2` steps. -/
@[expose] def bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).fst

instance instDecidableRelBondyChvatalClosureAdj [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalClosure G).Adj :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).snd

/-- Every graph is a subgraph of its Bondy–Chvátal closure. -/
lemma le_bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G ≤ bondyChvatalClosure G :=
  Nat.rec (motive := fun k => G ≤ (bondyChvatalClosureAux G k).fst)
    le_rfl (fun _ ih => ih.trans fun _ _ => Or.inl) _

private lemma isHamiltonian_iff_bondyChvatalStep [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ (bondyChvatalStep G).IsHamiltonian := by
  have haux : ∀ E : Finset (Sym2 V),
      (∀ e ∈ E, ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v) →
      (G.IsHamiltonian ↔
        (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian) := fun E => by
    induction E using Finset.induction_on with
    | empty =>
      exact fun _ => by simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, sup_bot_eq]
    | @insert e E _ ih =>
      intro hE
      obtain ⟨u, v, rfl, huv, hdeg⟩ := hE e (Finset.mem_insert_self e E)
      classical
      have hEq : G ⊔ SimpleGraph.fromEdgeSet ((insert s(u, v) E : Finset (Sym2 V)) : Set (Sym2 V)) =
          addSingleEdge (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) u v := by
        ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, addSingleEdge,
          Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Sym2.eq_iff]
        tauto
      rw [hEq, ih fun e' he' => hE e' (Finset.mem_insert_of_mem he')]
      exact isHamiltonian_iff_addSingleEdge _ hcard huv
        (hdeg.trans (Nat.add_le_add
          (G.degree_le_of_le le_sup_left) (G.degree_le_of_le le_sup_left)))
  let E := (bondyChvatalStep G).edgeFinset \ G.edgeFinset
  have hEq : G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) = bondyChvatalStep G := by
    ext x y
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, E,
      Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => h.elim Or.inl (·.1.1), fun h =>
      (em (G.Adj x y)).elim Or.inl fun hG => Or.inr ⟨⟨h, hG⟩, (bondyChvatalStep G).ne_of_adj h⟩⟩
  exact hEq ▸ haux E fun e he => Sym2.ind (fun x y h => ⟨x, y, rfl,
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp h).1).resolve_left
      (SimpleGraph.mem_edgeFinset.not.mp (Finset.mem_sdiff.mp h).2)⟩) e he

private lemma bondyChvatalClosure_isFixedPoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    ∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V := by
  classical
  set n := Fintype.card V
  obtain ⟨k, hklt, hstat⟩ : ∃ k < n * n,
      (bondyChvatalClosureAux G (k + 1)).fst = (bondyChvatalClosureAux G k).fst := by
    by_contra! hnone
    have hgrow : ∀ k ≤ n * n, k ≤ (bondyChvatalClosureAux G k).fst.edgeFinset.card := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih => exact fun hk => Nat.succ_le_of_lt ((ih (by omega)).trans_lt
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨SimpleGraph.edgeFinset_mono (fun _ _ => Or.inl),
              fun heq => hnone k (by omega) (SimpleGraph.edgeFinset_inj.mp heq).symm⟩)))
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact ((Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun e _ => Sym2.ind (fun x y => Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩) e,
        fun heq => (bondyChvatalClosureAux G (n * n)).fst.loopless.irrefl v₀
          (SimpleGraph.mem_edgeFinset.mp (heq ▸ Finset.mem_image.mpr
            ⟨(v₀, v₀), Finset.mem_univ _, rfl⟩))⟩)).trans_le
      (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod]))).not_ge
      (hgrow (n * n) le_rfl)
  have hcongr : ∀ {H₁ H₂ : SimpleGraph V} [d1 : DecidableRel H₁.Adj] [d2 : DecidableRel H₂.Adj],
      H₁ = H₂ → @bondyChvatalStep V _ H₁ d1 = @bondyChvatalStep V _ H₂ d2
    | _, _, d1, d2, rfl => Subsingleton.elim d1 d2 ▸ rfl
  have hstat_ge : ∀ m, k ≤ m →
      (bondyChvatalClosureAux G m).fst = (bondyChvatalClosureAux G k).fst := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact (hcongr (d1 := (bondyChvatalClosureAux G m).2)
        (d2 := (bondyChvatalClosureAux G k).2) ih).trans hstat
  exact fun u v huv hnot => by_contra fun hge =>
    hnot ((((hstat_ge (n * n + 1) (by omega)).trans (hstat_ge (n * n) (by omega)).symm :
      _ = bondyChvatalClosure G)) ▸
      (Or.inr ⟨huv, Nat.not_lt.mp hge⟩ : (bondyChvatalClosureAux G (n * n + 1)).fst.Adj u v))

/-- **Bondy–Chvátal closure theorem** (Bondy–Chvátal 1976; exact locators not verified offline):
`bondyChvatalClosure G` has no non-adjacent pair of degree sum at least `Fintype.card V`, and for
`3 ≤ Fintype.card V`, `G` is Hamiltonian iff `bondyChvatalClosure G` is Hamiltonian. -/
theorem isHamiltonian_iff_bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    (∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V) ∧
    (G.IsHamiltonian ↔ (bondyChvatalClosure G).IsHamiltonian) :=
  ⟨bondyChvatalClosure_isFixedPoint G hcard,
    Nat.rec (motive := fun k => G.IsHamiltonian ↔ (bondyChvatalClosureAux G k).fst.IsHamiltonian)
      Iff.rfl (fun k ih => ih.trans (@isHamiltonian_iff_bondyChvatalStep V _ _
        (bondyChvatalClosureAux G k).fst (bondyChvatalClosureAux G k).snd hcard)) _⟩

/-- **Ore's theorem** (Ore 1960; exact locators not verified offline): a finite simple graph on
at least `3` vertices whose non-adjacent pairs have degree sum at least `Fintype.card V` is
Hamiltonian. -/
theorem ore_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  have htop : bondyChvatalClosure G = ⊤ := by
    ext u v
    exact Iff.trans ⟨(bondyChvatalClosure G).ne_of_adj, fun huv => by_contra fun hnot =>
      (hfix u v huv hnot).not_ge ((hore u v huv fun h => hnot (le_bondyChvatalClosure G h)).trans
        (Nat.add_le_add (G.degree_le_of_le (le_bondyChvatalClosure G))
          (G.degree_le_of_le (le_bondyChvatalClosure G))))⟩ (SimpleGraph.top_adj u v).symm
  exact hiff.mpr (htop ▸ SimpleGraph.isHamiltonian_top hcard)

/-- **Dirac's theorem** (Dirac 1952; exact locators not verified offline): a finite simple graph
on at least `3` vertices satisfying `Fintype.card V ≤ 2 * G.degree v` for every vertex `v` (i.e.
minimum degree at least `⌈|V| / 2⌉`) is Hamiltonian. -/
theorem dirac_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hdir : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian :=
  ore_isHamiltonian G hcard fun u v _ _ => by grind

end BondyChvatalClosure

end Cslib.Combinatorics.HamiltonianAndGallai
