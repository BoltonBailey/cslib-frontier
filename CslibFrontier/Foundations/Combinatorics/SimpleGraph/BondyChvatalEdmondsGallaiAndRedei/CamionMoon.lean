/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei

/-!
# Camion's Theorem and Moon's Vertex-Pancyclicity Theorem for Tournaments

Zero-`Real` formalization of Camion's (1959) characterization of strongly connected finite
tournaments by directed Hamiltonian cycles and Moon's (1966) theorem that every strongly connected
tournament on `n ≥ 3` vertices is vertex-pancyclic (every vertex lies on a simple directed cycle
of every length `3 ≤ ℓ ≤ n`).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsStronglyConnDigraph`: mutual reachability under
  `Relation.ReflTransGen`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleOfLength`: existence of a nonempty simple
  directed cycle of length `ℓ`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleThrough`: existence of a simple directed
  cycle of length `ℓ` containing a designated vertex `v`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.camion_and_moon_tournament_iff`: combined statement of
  Camion's strong-connectivity characterization and Moon's vertex-pancyclicity theorem.

## Implementation notes

Moon's vertex-pancyclicity induction keeps the target vertex `v0` pinned at index `0` of a simple
directed `m`-cycle `C` (`m = d + 3`). Starting from a `3`-cycle built via two applications of
`exists_arc_out_of_subset`, each inductive step either inserts a mixed external vertex `x` between
an in-neighbor and out-neighbor along `C`, or (when every external vertex uniformly dominates or is
dominated by `C`) uses strong connectivity to find an arc `b → a` from the dominated class `B` to
the dominating class `A` and replaces `C[1]` by `[b, a]` while keeping `C[0] = v0`.

## References

* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris
  **249** (1959), 2151–2152.
* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. **9** (1966), no. 3,
  297–301.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

universe u

/-- Strong connectivity of a directed relation `T`: every vertex reaches every vertex. -/
@[expose] def IsStronglyConnDigraph {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen T u v

/-- Existence of a nonempty simple directed cycle of length `ℓ` in `T`. -/
@[expose] def HasDirCycleOfLength {V : Type u} (T : V → V → Prop) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), l ≠ [] ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- Existence of a simple directed cycle of length `ℓ` passing through vertex `v` in `T`. -/
@[expose] def HasDirCycleThrough {V : Type u} (T : V → V → Prop) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), v ∈ l ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

private theorem IsTournament.asym {V : Type u} {T : V → V → Prop} (hT : IsTournament T)
    {u v : V} (h : T u v) : ¬ T v u :=
  (hT.complete u v fun heq => hT.irrefl u (heq ▸ h)).mp h

private theorem exists_arc_out_of_subset {V : Type u} (T : V → V → Prop)
    (hconn : IsStronglyConnDigraph T) {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ T u v := by
  classical
  induction hconn a b with
  | refl => exact absurd ha hb
  | @tail y z _ hyz ih => exact if hy : y ∈ S then ⟨y, hy, z, hb, hyz⟩ else ih hy

private theorem fin_cyclic_induction {m : ℕ} {P : Fin m → Prop} {i : Fin m} (hi : P i)
    (hstep : ∀ a : Fin m, P a → P ⟨(a.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩)
    (j : Fin m) : P j := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have h : ∀ t : ℕ, P ⟨(i.val + t) % m, Nat.mod_lt _ hm⟩ := fun t => by
    induction t with
    | zero => simpa only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using hi
    | succ t ih =>
      have hmod : (i.val + (t + 1)) % m = ((i.val + t) % m + 1) % m := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa only [hmod] using hstep _ ih
  exact (Fin.ext (by simp only [show i.val + (m - i.val + j.val) = m + j.val by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]) :
    (⟨(i.val + (m - i.val + j.val)) % m, Nat.mod_lt _ hm⟩ : Fin m) = j) ▸ h (m - i.val + j.val)

/-- Simple directed cycle of length `m` pinned at vertex `v0` at index `0`. -/
private def IsPinnedDirCycle {V : Type u} (T : V → V → Prop) (v0 : V) (m : ℕ) (C : List V) : Prop :=
  ∃ hlen : C.length = m, (∃ hpos : 0 < C.length, C[0]'hpos = v0) ∧ C.Nodup ∧
    ∀ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (C[(i.val + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- A spanning directed cycle makes any finite digraph strongly connected. -/
private theorem isStronglyConn_of_hasDirCycleOfLength {V : Type u} [Fintype V]
    {T : V → V → Prop} (hham : HasDirCycleOfLength T (Fintype.card V)) :
    IsStronglyConnDigraph T := by
  classical
  obtain ⟨l, hlen, _, hnd, hadj⟩ := hham
  have hmem (v : V) : v ∈ l := List.mem_toFinset.mp
    ((Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)) ▸
      Finset.mem_univ v)
  exact fun u v =>
    let ⟨i, hilt, hu⟩ := List.mem_iff_getElem.mp (hmem u)
    let ⟨j, hjlt, hv⟩ := List.mem_iff_getElem.mp (hmem v)
    hu ▸ hv ▸ fin_cyclic_induction
      (P := fun b : Fin (Fintype.card V) =>
        Relation.ReflTransGen T (l[i]'hilt) (l[b.val]'(Nat.lt_of_lt_of_eq b.isLt hlen.symm)))
      (i := ⟨i, hlen ▸ hilt⟩) .refl (fun a ih => ih.tail (hadj a)) ⟨j, hlen ▸ hjlt⟩

/-- Shared constructor for `(m + 1)`-cycles built via `List.ofFn f` that preserve index `0` and
shift indices `t ≥ t0` by `f t = C[t - 1]`. -/
private theorem isPinnedDirCycle_ofFn_shift {V : Type u} {T : V → V → Prop} {v0 : V} {m t0 : ℕ}
    (h3m : 3 ≤ m) (ht0 : 1 ≤ t0) {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    (f : Fin (m + 1) → V) (hinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = C[0]'(by have := hC.choose; omega))
    (hshift : ∀ t (ht1 : t0 ≤ t) (ht2 : t < m + 1),
      f ⟨t, ht2⟩ = C[t - 1]'(by have := hC.choose; omega))
    (hhead : ∀ i : Fin (m + 1), i.val < t0 →
      T (f i) (f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩)) :
    IsPinnedDirCycle T v0 (m + 1) (List.ofFn f) := by
  obtain ⟨hClen, ⟨_, hC0v⟩, _, hCadj⟩ := hC
  refine ⟨List.length_ofFn, ⟨List.length_ofFn.symm ▸ Nat.zero_lt_succ m,
      by rw [List.getElem_ofFn, hf0, hC0v]⟩, List.nodup_ofFn.mpr hinj, fun i => ?_⟩
  rw [List.getElem_ofFn, List.getElem_ofFn]
  by_cases hlt : i.val < t0
  · exact hhead i hlt
  · have h2 : f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
        C[(i.val - 1 + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hClen.symm) := by
      by_cases hlast : i.val = m
      · simpa only [show (i.val + 1) % (m + 1) = 0 by rw [hlast, Nat.mod_self],
          show (i.val - 1 + 1) % m = 0 by rw [show i.val - 1 + 1 = m by omega, Nat.mod_self]]
          using hf0
      · simpa only [Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1), Nat.add_sub_cancel,
          show (i.val - 1 + 1) % m = i.val by
            rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]] using
          hshift (i.val + 1) (by omega) (by omega)
    exact (hshift i.val (by omega) i.isLt).symm ▸ h2.symm ▸ hCadj ⟨i.val - 1, by omega⟩

/-- Base case of Moon's vertex-pancyclicity theorem: in a strongly connected tournament on at least
`3` vertices, every vertex lies on a directed `3`-cycle. -/
private theorem exists_dirTriangle_through {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V)
    (hconn : IsStronglyConnDigraph T) (v0 : V) :
    ∃ C : List V, IsPinnedDirCycle T v0 3 C := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w0, hw0⟩ := exists_ne v0
  obtain ⟨_, hu1, x0, _, hux0⟩ := exists_arc_out_of_subset T hconn (S := {v0}) rfl hw0
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_arc_out_of_subset T hconn (S := {z : V | T v0 z})
    (Set.mem_singleton_iff.mp hu1 ▸ hux0) (hT.irrefl v0)
  have hyv0 : y ≠ v0 := fun h => hT.asym hx (h ▸ hxy)
  refine ⟨[v0, x, y], rfl, ⟨Nat.zero_lt_succ 2, rfl⟩,
    by simp [show v0 ≠ x from fun h => hT.irrefl v0 (h ▸ hx), hyv0.symm,
      show x ≠ y from fun h => hT.irrefl x (h ▸ hxy)], fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => exact hx
  | ⟨1, _⟩ => exact hxy
  | ⟨2, _⟩ => simpa using (hT.complete y v0 hyv0).mpr hy

/-- Case 1 of Moon's cycle-extension step: if an external vertex `x ∉ C` has both an in-neighbor
and an out-neighbor on a pinned `m`-cycle `C`, splice `x` between consecutive vertices of `C`. -/
private theorem extend_dirCycle_mixed {V : Type u} {T : V → V → Prop} (hT : IsTournament T)
    {v0 : V} {m : ℕ} (h3m : 3 ≤ m) {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    {x : V} (hxC : x ∉ C)
    (hin : ∃ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x)
    (hout : ∃ j : Fin m, T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm))) :
    ∃ C' : List V, IsPinnedDirCycle T v0 (m + 1) C' := by
  obtain ⟨hClen, ⟨_, hC0v⟩, hCnd, hCadj⟩ := hC
  obtain ⟨i0, hi0⟩ := hin
  obtain ⟨j0, hj0⟩ := hout
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin m, T (C[k.val]'(by omega)) x ∧
      T x (C[(k.val + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hClen.symm)) := by
    by_contra! hnone
    exact hT.asym (fin_cyclic_induction (P := fun b : Fin m => T (C[b.val]'(by omega)) x) hi0
      (fun a ih => (hT.complete _ x fun h => hxC (h ▸ List.getElem_mem _)).mpr (hnone a ih)) j0) hj0
  let f : Fin (m + 1) → V := fun i =>
    if h1 : i.val ≤ k.val then C[i.val]'(by omega)
    else if i.val = k.val + 1 then x
    else C[i.val - 1]'(by omega)
  have hfinj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    split_ifs at hab
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hxC (hab ▸ List.getElem_mem _))
      | exact Fin.ext (by grind [hCnd.getElem_inj_iff])
  have hf_le {a} (hlt : a < m + 1) (ha : a ≤ k.val) : f ⟨a, hlt⟩ = C[a]'(by omega) := by
    simp only [f, ha, ↓reduceDIte]
  have hf_eq {a} (hlt : a < m + 1) (ha : a = k.val + 1) : f ⟨a, hlt⟩ = x := by
    simp only [f, ha, show ¬ k.val + 1 ≤ k.val by omega, ↓reduceDIte, ↓reduceIte]
  have hf_gt {a} (hlt : a < m + 1) (ha : k.val + 2 ≤ a) : f ⟨a, hlt⟩ = C[a - 1]'(by omega) := by
    simp only [f, show ¬ a ≤ k.val by omega, show a ≠ k.val + 1 by omega, ↓reduceDIte, ↓reduceIte]
  refine ⟨List.ofFn f, isPinnedDirCycle_ofFn_shift h3m (t0 := k.val + 2) (by omega)
    ⟨hClen, ⟨by omega, hC0v⟩, hCnd, hCadj⟩ f hfinj (hf_le _ (Nat.zero_le _))
    (fun _ ht1 ht2 => hf_gt ht2 ht1) fun i hi => ?_⟩
  have hklt := k.isLt
  by_cases h1 : i.val < k.val
  · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hf_le i.isLt (by omega), hf_le _ (by omega)]
    simpa only [hmod, Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] using hCadj ⟨i.val, by omega⟩
  · by_cases h2 : i.val = k.val
    · rw [hf_le i.isLt (by omega), hf_eq _ (by rw [h2, Nat.mod_eq_of_lt (by omega)])]
      simpa only [h2] using hk1
    · rw [hf_eq i.isLt (by omega)]
      by_cases hlast : k.val + 1 = m
      · have hmod : (i.val + 1) % (m + 1) = 0 := by
          rw [show i.val + 1 = m + 1 by omega, Nat.mod_self]
        rw [hf_le _ (by omega)]
        simpa only [hmod, hlast, Nat.mod_self] using hk2
      · have hmod : (i.val + 1) % (m + 1) = k.val + 2 := by
          rw [show i.val + 1 = k.val + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hf_gt _ (by omega)]
        simpa only [hmod, show k.val + 2 - 1 = k.val + 1 by omega,
          Nat.mod_eq_of_lt (by omega : k.val + 1 < m)] using hk2

/-- Case 2 of Moon's cycle-extension step: when every external vertex either dominates or is
dominated by the pinned `m`-cycle `C`, strong connectivity yields an arc `b → a` from the dominated
class `B` to the dominating class `A`, and replacing `C[1]` by `[b, a]` yields an `(m + 1)`-cycle
still pinned at `v0 = C[0]`. -/
private theorem extend_dirCycle_uniform {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hconn : IsStronglyConnDigraph T)
    {v0 : V} {m : ℕ} (h3m : 3 ≤ m) (hmlt : m < Fintype.card V)
    {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    (hnomix : ¬ ∃ x : V, x ∉ C ∧
      (∃ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x) ∧
      (∃ j : Fin m, T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm)))) :
    ∃ C' : List V, IsPinnedDirCycle T v0 (m + 1) C' := by
  classical
  obtain ⟨hClen, ⟨_, hC0v⟩, hCnd, hCadj⟩ := hC
  have ⟨x0, hx0⟩ : ∃ x : V, x ∉ C := by_contra fun hall =>
    have hle := Finset.card_le_card
      (fun x _ => List.mem_toFinset.mpr (not_exists.mp hall x |> not_not.mp) :
        (Finset.univ : Finset V) ⊆ C.toFinset)
    hmlt.not_ge ((Finset.card_univ (α := V)).symm.trans_le
      (hle.trans ((List.toFinset_card_of_nodup hCnd).trans hClen).le))
  have hpart (x : V) (hxC : x ∉ C) : (∀ c ∈ C, T x c) ∨ (∀ c ∈ C, T c x) := by
    by_contra! h
    obtain ⟨⟨_, hc₁, h1⟩, ⟨_, hc₂, h2⟩⟩ := h
    obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp hc₁
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hc₂
    exact hnomix ⟨x, hxC, ⟨⟨i, by omega⟩, (hT.complete _ x fun h => hxC (h ▸ hc₁)).mpr h1⟩,
      ⟨⟨j, by omega⟩, (hT.complete x _ fun h => hxC (h.symm ▸ hc₂)).mpr h2⟩⟩
  have hC0 : C[0]'(by omega) ∈ C := List.getElem_mem (by omega)
  obtain ⟨c1, hc1, b0, hb0C, hc1b0⟩ :=
    exists_arc_out_of_subset T hconn (S := {v : V | v ∈ C}) hC0 hx0
  obtain ⟨b, hbB, a, haNotB, hba⟩ := exists_arc_out_of_subset T hconn
    (S := {x : V | x ∉ C ∧ ∀ c ∈ C, T c x})
    ⟨hb0C, (hpart b0 hb0C).resolve_left fun hA => hT.asym (hA c1 hc1) hc1b0⟩ fun h => h.1 hC0
  have haNotC : a ∉ C := fun haC => hT.asym (hbB.2 a haC) hba
  have haA : ∀ c ∈ C, T a c := (hpart a haNotC).resolve_right fun h => haNotB ⟨haNotC, h⟩
  let f : Fin (m + 1) → V := fun i =>
    if i.val = 0 then C[0]'(by omega)
    else if i.val = 1 then b
    else if i.val = 2 then a
    else C[i.val - 1]'(by omega)
  have hfinj : Function.Injective f := fun i j hij => by
    dsimp only [f] at hij
    split_ifs at hij
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hT.irrefl b (hij ▸ hba))
      | exact False.elim (hbB.1 (hij ▸ List.getElem_mem _))
      | exact False.elim (haNotC (hij ▸ List.getElem_mem _))
      | exact Fin.ext (by grind [hCnd.getElem_inj_iff])
  refine ⟨List.ofFn f, isPinnedDirCycle_ofFn_shift h3m (t0 := 3) (by omega)
    ⟨hClen, ⟨by omega, hC0v⟩, hCnd, hCadj⟩ f hfinj rfl
    (fun t ht1 _ => by
      simp only [f, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, ↓reduceIte])
    fun i hi => ?_⟩
  have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  match i with
  | ⟨0, _⟩ => simpa only [f, hmod, Nat.zero_add, ↓reduceIte, Nat.one_ne_zero] using hbB.2 _ hC0
  | ⟨1, _⟩ =>
    simpa only [f, hmod, Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      using hba
  | ⟨2, _⟩ => simpa only [f, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      using haA _ (List.getElem_mem (by omega))
  | ⟨_ + 3, _⟩ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

/-- **Moon's vertex-pancyclicity theorem** (Moon 1966, Theorem 1): every vertex of a strongly
connected finite tournament on `n ≥ 3` vertices belongs to a simple directed cycle of every length
`3 ≤ ℓ ≤ n`. -/
private theorem moon_vertex_pancyclic {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V)
    (hconn : IsStronglyConnDigraph T) (v0 : V) (ℓ : ℕ) (h3 : 3 ≤ ℓ) (hle : ℓ ≤ Fintype.card V) :
    HasDirCycleThrough T v0 ℓ := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 3 := ⟨ℓ - 3, by omega⟩
  have hind : ∀ d : ℕ, d + 3 ≤ Fintype.card V →
      ∃ C : List V, IsPinnedDirCycle T v0 (d + 3) C := fun d => by
    induction d with
    | zero => exact fun _ => exists_dirTriangle_through hT hcard hconn v0
    | succ d ih => exact fun hd =>
        let ⟨C, hC⟩ := ih (by omega)
        if hmixed : ∃ x : V, x ∉ C ∧
            (∃ i : Fin (d + 3), T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x) ∧
            (∃ j : Fin (d + 3), T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm))) then
          let ⟨_, hxC, hin, hout⟩ := hmixed
          extend_dirCycle_mixed hT (by omega) hC hxC hin hout
        else extend_dirCycle_uniform hT hconn (by omega) (by omega) hC hmixed
  let ⟨C, hlen, ⟨hpos, hC0⟩, hnd, hadj⟩ := hind d hle
  exact ⟨C, hlen, hC0 ▸ List.getElem_mem hpos, hnd, hadj⟩

/-- **Camion's theorem and Moon's vertex-pancyclicity theorem** (Camion 1959; Moon 1966,
Theorem 1; exact locators not verified offline): a finite tournament on at least `3` vertices is
strongly connected iff it has a directed Hamiltonian cycle, and in that case every vertex `v`
belongs to a simple directed cycle of every length `3 ≤ ℓ ≤ Fintype.card V`. -/
theorem camion_and_moon_tournament_iff {V : Type u} [Fintype V]
    (T : V → V → Prop) (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V) :
    (IsStronglyConnDigraph T ↔ HasDirCycleOfLength T (Fintype.card V)) ∧
      (IsStronglyConnDigraph T →
        ∀ (v : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v ℓ) :=
  ⟨⟨fun hconn =>
      let ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let ⟨l, hlen, hv0, hnd, hadj⟩ := moon_vertex_pancyclic hT hcard hconn v0 _ hcard le_rfl
      ⟨l, hlen, List.ne_nil_of_mem hv0, hnd, hadj⟩,
    isStronglyConn_of_hasDirCycleOfLength⟩, moon_vertex_pancyclic hT hcard⟩

end Cslib.Combinatorics.HamiltonianAndGallai
