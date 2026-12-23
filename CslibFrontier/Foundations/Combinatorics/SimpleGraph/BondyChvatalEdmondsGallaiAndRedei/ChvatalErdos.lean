/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BondyChvatal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Lemma

/-!
# Chvátal–Erdős Hamiltonian Cycle and Path Theorems

Zero-`Real` formalization of the Chvátal–Erdős (1972) connectivity–independence criteria for
Hamiltonian cycles and Hamiltonian paths on `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`,
together with the bridge between list-based `HasHamiltonianPath` and Mathlib's
`SimpleGraph.Walk.IsHamiltonian`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.HasHamiltonianPath`: existence of a nonempty spanning
  simple path in a finite simple graph.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.hasHamiltonianPath_iff_exists_walk_isHamiltonian`:
  equivalence between `HasHamiltonianPath G` and existence of a `SimpleGraph.Walk.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_isHamiltonian`: every
  `k`-vertex-connected finite simple graph on at least `3` vertices with independence number at
  most `k` is Hamiltonian.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_hasHamiltonianPath`: every
  `k`-vertex-connected finite simple graph with independence number at most `k + 1` has a
  Hamiltonian path.

## Implementation notes

For `chvatal_erdos_isHamiltonian`, cycles are represented as `Nodup` vertex lists `C` with
wrap-around adjacency, rotated cleanly via `List.rotate` so splicing a path `Q` through an
external component `H` reduces to list concatenation (`List.isChain_append`) and reversal
(`List.isChain_reverse`). The Hamiltonian-path theorem follows by applying
`chvatal_erdos_isHamiltonian` to the apex-cone graph `coneGraph G` on `Option V` and deleting the
apex `none` from the resulting Hamiltonian cycle.

## References

* V. Chvátal and P. Erdős, *A note on Hamiltonian circuits*, Discrete Math. **2** (1972), no. 2,
  111–113.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

universe u

/-! ### Hamiltonian paths and list-chain helpers -/

/-- Existence of a spanning simple path (Hamiltonian path) in a finite simple graph `G`
(requiring `l ≠ []` so empty graphs do not satisfy it vacuously). -/
@[expose] def HasHamiltonianPath {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain G.Adj

/-- Bridge between `HasHamiltonianPath G` and Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem hasHamiltonianPath_iff_exists_walk_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    HasHamiltonianPath G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨l, hne, hnd, hlen, hch⟩
    refine ⟨l.head hne, l.getLast hne, SimpleGraph.Walk.ofSupport l hne hch, fun a => ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport hne hch]
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnd).trans hlen)
    exact List.count_eq_one_of_mem hnd (List.mem_toFinset.mp (htoF ▸ Finset.mem_univ a))
  · rintro ⟨_, _, p, hp⟩
    exact ⟨p.support, p.support_ne_nil, hp.isPath.support_nodup, hp.length_support,
      p.isChain_adj_support⟩

private lemma isVertexConnected_iff_finset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    IsVertexConnected G k ↔
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card < k →
          (G.induce ((Finset.univ \ S : Finset V) : Set V)).Connected := by
  have hcoe (S : Finset V) : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
    simp [Finset.coe_sdiff, Set.compl_eq_univ_sdiff]
  constructor
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard, fun S hS => ?_⟩
    rw [hcoe]
    exact hsep (S : Set V) (by simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] using hS)
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard, fun X hX => ?_⟩
    let S : Finset V := (Set.toFinite X).toFinset
    have hSX : (S : Set V) = X := Set.Finite.coe_toFinset _
    rw [← hSX, ← hcoe]
    exact hsep S (Nat.cast_lt.mp (by rwa [← Set.encard_coe_eq_coe_finsetCard, hSX]))

private lemma exists_simple_path_in_induce {V : Type u}
    (G : SimpleGraph V) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ Q : List V, ∃ hne : Q ≠ [], Q.Nodup ∧ (∀ x ∈ Q, x ∈ S) ∧
      Q.IsChain G.Adj ∧ Q.head hne = u ∧ Q.getLast hne = v := by
  classical
  obtain ⟨w⟩ := hreach
  refine ⟨w.toPath.val.support.map Subtype.val,
    by simp only [ne_eq, List.map_eq_nil_iff, SimpleGraph.Walk.support_ne_nil, not_false_eq_true],
    w.toPath.property.support_nodup.map Subtype.val_injective, fun x hx => ?_,
    (List.isChain_map Subtype.val).mpr w.toPath.val.isChain_adj_support,
    by simp only [List.head_map, SimpleGraph.Walk.head_support],
    by simp only [List.getLast_map, SimpleGraph.Walk.getLast_support]⟩
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

private lemma isChain_append_of_adj {V : Type u} {G : SimpleGraph V} {A B : List V}
    (hA : A ≠ []) (hB : B ≠ []) (hAch : A.IsChain G.Adj) (hBch : B.IsChain G.Adj)
    (hadj : G.Adj (A.getLast hA) (B.head hB)) : (A ++ B).IsChain G.Adj := by
  refine List.isChain_append.mpr ⟨hAch, hBch, ?_⟩
  simp only [List.getLast?_eq_some_getLast hA, List.head?_eq_some_head hB, Option.mem_some_iff]
  rintro _ rfl _ rfl
  exact hadj

private lemma exists_max_length_nodup {V : Type u} [Finite V] {P : List V → Prop}
    (hnd : ∀ l, P l → l.Nodup) (hex : ∃ l, P l) :
    ∃ l, P l ∧ ∀ l', P l' → l'.length ≤ l.length := by
  classical
  have := Fintype.ofFinite V
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k => ∃ l, P l ∧ l.length = k
  have hmem {l} (hl : P l) : l.length ∈ S := by
    have hlen : l.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup (hnd l hl)).symm.trans_le (Finset.card_le_univ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, hl, rfl⟩
  obtain ⟨l₀, hl₀⟩ := hex
  obtain ⟨l, hl, hle⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, hmem hl₀⟩)).2
  exact ⟨l, hl, fun l' hl' => hle ▸ Finset.le_max' S l'.length (hmem hl')⟩

private lemma cyc_of_isChain_and_wrap {V : Type u} {G : SimpleGraph V} {L : List V}
    (hpos : 0 < L.length) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (List.ne_nil_of_length_pos hpos))
      (L.head (List.ne_nil_of_length_pos hpos))) :
    ∀ j : Fin L.length,
      G.Adj (L[j.val]'j.isLt) (L[(finRotate L.length j).val]'(finRotate L.length j).isLt) := by
  intro j
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L.length
  · have hne := List.ne_nil_of_length_pos hpos
    have hmod : (finRotate L.length j).val = 0 := by simp [finRotate_apply, Fin.val_add, hlast]
    have h1 : L[j.val]'hj = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1
      omega
    simpa only [hmod, ← List.head_eq_getElem_zero hne, h1] using hwrap
  · have hmod : (finRotate L.length j).val = j.val + 1 := by
      simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L.length)]
    simpa only [hmod] using hch.getElem j.val (by omega)

/-! ### Chvátal–Erdős Hamiltonian cycle and path theorems -/

section ChvatalErdos

variable {V : Type u}

/-- A simple cycle of length at least `3` represented as a `Nodup` list with wrap-around edges. -/
private def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  C.Nodup ∧ 3 ≤ C.length ∧
    ∀ i : Fin C.length,
      G.Adj (C[i.val]'i.isLt) (C[(finRotate C.length i).val]'(finRotate C.length i).isLt)

private lemma exists_cycle_of_minDegree_ge_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ C : List V, IsSimpleCycle G C := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨P, ⟨hPnd, hPch⟩, hPmax⟩ :=
    exists_max_length_nodup (P := fun l => l.Nodup ∧ l.IsChain G.Adj)
      (fun _ h => h.1) ⟨[v0], List.nodup_singleton v0, List.isChain_singleton v0⟩
  have hPpos : 0 < P.length := lt_of_lt_of_le Nat.zero_lt_one
    (hPmax [v0] ⟨List.nodup_singleton v0, List.isChain_singleton v0⟩)
  have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
  let p0 := P[0]'hPpos
  have hnb_mem : ∀ w : V, G.Adj p0 w → w ∈ P := fun w hadj => by_contra fun hw =>
    Nat.not_succ_le_self P.length (hPmax (w :: P) ⟨List.nodup_cons.mpr ⟨hw, hPnd⟩,
      isChain_append_of_adj (List.cons_ne_nil w []) hPne (List.isChain_singleton w) hPch
        (by simpa [p0, List.head_eq_getElem_zero hPne] using hadj.symm)⟩)
  have hdeg0 : 2 ≤ (G.neighborFinset p0).card := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdeg p0
  have hP3 : 3 ≤ P.length := by
    have h1 : (G.neighborFinset p0).card ≤ (P.toFinset.erase p0).card :=
      Finset.card_le_card fun w hw => Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset p0 w).mp hw)).symm,
          List.mem_toFinset.mpr (hnb_mem w ((G.mem_neighborFinset p0 w).mp hw))⟩
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem hPpos)),
      List.toFinset_card_of_nodup hPnd] at h1
    omega
  obtain ⟨w, hw⟩ : ((G.neighborFinset p0).erase (P[1]'(by omega))).Nonempty := by
    have := Finset.card_sub_one_le_card_erase (s := G.neighborFinset p0) (a := P[1]'(by omega))
    exact Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
  obtain ⟨j, hjlt, hjw⟩ := List.mem_iff_getElem.mp (hnb_mem w hw.2)
  have hj2 : 2 ≤ j := by
    by_contra hlt
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact G.loopless.irrefl w (hjw.symm ▸ hw.2)
    · exact hw.1 hjw.symm
  let C := P.take (j + 1)
  have hClen : C.length = j + 1 := List.length_take_of_le (by omega)
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hwrap : G.Adj (C.getLast hCne) (C.head hCne) := by
    simpa [C, List.getLast_eq_getElem hCne, List.head_eq_getElem_zero hCne, hClen, hjw]
      using hw.2.symm
  exact ⟨C, hPnd.take, by omega, cyc_of_isChain_and_wrap (by omega) (hPch.take _) hwrap⟩

private lemma isSimpleCycle_rotate {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (r : ℕ) : IsSimpleCycle G (C.rotate r) ∧ (C.rotate r).IsChain G.Adj := by
  have hlen : (C.rotate r).length = C.length := C.length_rotate r
  have hadj : ∀ i : Fin (C.rotate r).length,
      G.Adj ((C.rotate r)[i.val]'i.isLt)
        ((C.rotate r)[(finRotate (C.rotate r).length i).val]'(finRotate _ i).isLt) := fun i => by
    rw [List.getElem_rotate, List.getElem_rotate]
    have h := hC.2.2 ⟨(i.val + r) % C.length, Nat.mod_lt _ (by have := hC.2.1; omega)⟩
    convert h using 2
    simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hlen, Nat.mod_add_mod]
    exact congrArg (· % C.length) (by omega)
  refine ⟨⟨List.nodup_rotate.mpr hC.1, hlen.symm ▸ hC.2.1, hadj⟩,
    List.isChain_iff_getElem.mpr fun i hi => ?_⟩
  simpa only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
    Nat.mod_eq_of_lt hi] using hadj ⟨i, by omega⟩

private lemma rotate_succ_endpoints {C : List V} (hpos : 0 < C.length) (i : Fin C.length) :
    let S := C.rotate (i.val + 1)
    have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_rotate]; exact hpos)
    S.head hSne = C[(finRotate C.length i).val]'(finRotate C.length i).isLt ∧
      S.getLast hSne = C[i.val]'i.isLt := by
  intro S hSne
  have hlen : S.length = C.length := C.length_rotate _
  refine ⟨by simp [S, finRotate_apply, Fin.val_add, List.head_eq_getElem_zero hSne], ?_⟩
  rw [List.getLast_eq_getElem hSne, List.getElem_rotate]
  congr 1
  have hilt := i.isLt
  rw [show S.length - 1 + (i.val + 1) = i.val + C.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hilt]

/-- Every vertex of a `k`-vertex-connected finite simple graph has degree at least `k`. -/
private lemma minDegree_ge_of_isVertexConnected [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hconn : IsVertexConnected G k) (v : V) : k ≤ G.degree v := by
  classical
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_contra hlt
  let S := G.neighborFinset v
  have hScard : S.card < k := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hvU : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [S]⟩
  have hpos : ((Finset.univ \ S).erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hvU]
    have := hconnF.1
    finset_card [S]
  obtain ⟨w, hw⟩ := hpos
  rw [Finset.mem_erase] at hw
  obtain ⟨walk⟩ := hconnF.2 S hScard ⟨v, hvU⟩ ⟨w, hw.2⟩
  cases walk with
  | nil => exact hw.1 rfl
  | @cons _ z _ hadj _ =>
    exact (Finset.mem_sdiff.mp z.property).2 ((G.mem_neighborFinset v z.val).mpr hadj)

/-- Splicing a simple path `Q` disjoint from a cycle `C` between two consecutive vertices of `C`
produces a strictly longer simple cycle. -/
private lemma exists_longer_cycle_of_consec_attach {G : SimpleGraph V} {C Q : List V}
    (hC : IsSimpleCycle G C) (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hQdisj : ∀ x ∈ Q, x ∉ C) (hQch : Q.IsChain G.Adj) {i : Fin C.length}
    (hadj1 : G.Adj (C[i.val]'i.isLt) (Q.head hQne))
    (hadj2 : G.Adj (C[(finRotate C.length i).val]'(finRotate C.length i).isLt) (Q.getLast hQne)) :
    ∃ C' : List V, IsSimpleCycle G C' ∧ C.length < C'.length := by
  have h3 := hC.2.1
  have hQpos := List.length_pos_of_ne_nil hQne
  set R := C.rotate (i.val + 1)
  have hRlen : R.length = C.length := C.length_rotate _
  have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ⟨hRhead, hRlast⟩ := rotate_succ_endpoints (by omega) i
  let C' := R ++ Q
  have hC'len : C'.length = C.length + Q.length := by simp [C', hRlen]
  have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨(isSimpleCycle_rotate hC _).1.1, hQnd,
    fun _ ha _ hb hab => hQdisj _ hb (hab ▸ List.mem_rotate.mp ha)⟩
  have hC'ch : C'.IsChain G.Adj := isChain_append_of_adj hRne hQne (isSimpleCycle_rotate hC _).2
    hQch (by rwa [hRlast])
  have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    rw [List.getLast_append_of_ne_nil hC'ne hQne, List.head_append_of_ne_nil hRne, hRhead]
    exact hadj2.symm
  exact ⟨C', ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩, by omega⟩

/-- Splicing a simple path `Q` disjoint from a cycle `C` between two non-consecutive vertices
`C[i], C[j]` whose cycle successors are adjacent produces a strictly longer simple cycle. -/
private lemma exists_longer_cycle_of_succ_adj {G : SimpleGraph V} {C Q : List V}
    (hC : IsSimpleCycle G C) (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hQdisj : ∀ x ∈ Q, x ∉ C) (hQch : Q.IsChain G.Adj)
    {i j : Fin C.length} (hij : i ≠ j)
    (hne1 : j ≠ finRotate C.length i) (hne2 : i ≠ finRotate C.length j)
    (hadj1 : G.Adj (C[i.val]'i.isLt) (Q.head hQne))
    (hadj2 : G.Adj (C[j.val]'j.isLt) (Q.getLast hQne))
    (hchord : G.Adj (C[(finRotate C.length i).val]'(finRotate C.length i).isLt)
      (C[(finRotate C.length j).val]'(finRotate C.length j).isLt)) :
    ∃ C' : List V, IsSimpleCycle G C' ∧ C.length < C'.length := by
  have h3 := hC.2.1
  have hQpos := List.length_pos_of_ne_nil hQne
  have hilt := i.isLt
  have hjlt := j.isLt
  set S := C.rotate (i.val + 1)
  have ⟨hScyc, hSch⟩ := isSimpleCycle_rotate hC (i.val + 1)
  have hSlen : S.length = C.length := C.length_rotate _
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ⟨hShead, hSlast⟩ := rotate_succ_endpoints (by omega) i
  set d := (j.val + C.length - i.val) % C.length with hd_def
  have hdlt : d < C.length := Nat.mod_lt _ (by omega)
  have hd_mod : (d + i.val) % C.length = j.val := by
    rw [hd_def, Nat.mod_add_mod, show j.val + C.length - i.val + i.val = j.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
  have hd_ne0 : d ≠ 0 := fun h0 =>
    hij (Fin.ext (by simpa [h0, Nat.mod_eq_of_lt hilt] using hd_mod))
  have hd_ne1 : d ≠ 1 := fun h1 => hne1 (Fin.ext (by
    simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hd_mod, h1,
      Nat.add_comm]))
  have hd_nelast : d ≠ C.length - 1 := fun hlast => hne2 (Fin.ext (by
    simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hd_mod,
      Nat.mod_add_mod, hlast, show C.length - 1 + i.val + 1 = i.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hilt]))
  let A := S.take d
  let B := S.drop d
  have hAlen : A.length = d := List.length_take_of_le (by omega)
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hBne : B ≠ [] := mt List.drop_eq_nil_iff.mp (by omega)
  have hArev_ne : A.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hAne
  have hAhead : A.head hAne = C[(finRotate C.length i).val]'(finRotate C.length i).isLt :=
    (List.head_eq_getElem_zero hAne).trans
      (List.getElem_take.trans ((List.head_eq_getElem_zero hSne).symm.trans hShead))
  have hAlast : A.getLast hAne = C[j.val]'hjlt := by
    rw [List.getLast_eq_getElem hAne]
    simp only [A, S, List.getElem_take, List.getElem_rotate]
    congr 1
    rwa [show A.length - 1 + (i.val + 1) = d + i.val by omega]
  have hBhead : B.head hBne = C[(finRotate C.length j).val]'(finRotate C.length j).isLt := by
    rw [List.head_eq_getElem_zero hBne]
    simp only [B, S, List.getElem_drop, List.getElem_rotate, Nat.add_zero, finRotate_apply,
      Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    congr 1
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, hd_mod]
  have hBlast : B.getLast hBne = C[i.val]'hilt := (List.getLast_drop hBne).trans hSlast
  let C' := Q ++ (A.reverse ++ B)
  have hAB_perm : (A.reverse ++ B).Perm S :=
    List.take_append_drop d S ▸ (List.reverse_perm A).append_right B
  have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨hQnd, hAB_perm.nodup_iff.mpr hScyc.1,
    fun a ha b hb hab => hQdisj a ha (List.mem_rotate.mp (hAB_perm.subset (hab ▸ hb)))⟩
  have hAB_ch : (A.reverse ++ B).IsChain G.Adj := isChain_append_of_adj hArev_ne hBne
    (List.isChain_reverse.mpr ((hSch.take d).imp fun _ _ h => h.symm)) (hSch.drop d)
    (by rwa [List.getLast_reverse, hAhead, hBhead])
  have hABne : A.reverse ++ B ≠ [] := List.append_ne_nil_of_right_ne_nil _ hBne
  have hC'ch : C'.IsChain G.Adj := isChain_append_of_adj hQne hABne hQch hAB_ch
    (by simpa [List.head_append_of_ne_nil hArev_ne, List.head_reverse, hAlast] using hadj2.symm)
  have hC'len : C'.length = Q.length + C.length := by simp [C', hAB_perm.length_eq, hSlen]
  have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    simpa [C', List.getLast_append_of_ne_nil hC'ne hABne, List.getLast_append_of_ne_nil hABne hBne,
      hBlast, List.head_append_of_ne_nil hQne] using hadj1
  exact ⟨C', ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩, by omega⟩

/-- In a `k`-vertex-connected graph, any nonempty component `H` of `V \ C` whose attachments `X` on
a simple cycle `C` contain no consecutive pair must have at least `k` attachments (`k ≤ X.card`). -/
private lemma card_attachments_ge_of_isVertexConnected [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hconn : IsVertexConnected G k)
    {C : List V} (hC : IsSimpleCycle G C)
    {H : Finset V} {h0 : V} (hh0H : h0 ∈ H) (hHdisj : ∀ v ∈ H, v ∉ C)
    (hHclosed : ∀ u ∈ H, ∀ w : V, w ∉ C → G.Adj u w → w ∈ H)
    (X : Finset (Fin C.length))
    (hX_mem : ∀ i : Fin C.length, i ∈ X ↔ ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h)
    (hno_consec : ∀ i : Fin C.length, i ∈ X → finRotate C.length i ∉ X) :
    k ≤ X.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  let S : Finset V := X.image fun i => C[i.val]'i.isLt
  have hScard : S.card = X.card :=
    Finset.card_image_of_injective X (List.nodup_iff_injective_getElem.mp hC.1)
  have hXlt : X.card < C.length := by
    have hsub : X.image (finRotate C.length) ⊆ Finset.univ \ X :=
      Finset.image_subset_iff.mpr fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno_consec x hx⟩
    have := Finset.card_image_of_injective X (finRotate C.length).injective
    have := hC.2.1
    finset_card [X, X.image (finRotate C.length)]
  by_contra hlt
  obtain ⟨ic, hic⟩ : ∃ i : Fin C.length, i ∉ X := by finset_card [X]
  have hcnotS : C[ic.val]'ic.isLt ∉ S := fun hcS =>
    let ⟨_, hjX, hjEq⟩ := Finset.mem_image.mp hcS
    hic ((List.nodup_iff_injective_getElem.mp hC.1 hjEq) ▸ hjX)
  have hh0notS : h0 ∉ S := fun hh0S =>
    let ⟨j, _, hjEq⟩ := Finset.mem_image.mp hh0S
    hHdisj h0 hh0H (hjEq ▸ List.getElem_mem j.isLt)
  obtain ⟨w⟩ := hconnF.2 S (by omega) ⟨h0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh0notS⟩⟩
    ⟨C[ic.val]'ic.isLt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotS⟩⟩
  have hExit : ∀ {a b : {v : V // v ∈ (Finset.univ \ S : Finset V)}}
      (p : (G.induce ((Finset.univ \ S : Finset V) : Set V)).Walk a b),
      a.val ∈ H → b.val ∉ H → ∃ u ∈ H, ∃ v ∈ Finset.univ \ S, v ∉ H ∧ G.Adj u v := by
    intro a b p
    induction p with
    | nil => exact fun ha hb => (hb ha).elim
    | @cons x y _ hadj _ ih =>
      exact fun hx hz =>
        if hy : y.val ∈ H then ih hy hz else ⟨x.val, hx, y.val, y.property, hy, hadj⟩
  obtain ⟨u, huH, v, hvS, hvnotH, huv⟩ :=
    hExit w hh0H (fun hcH => hHdisj _ hcH (List.getElem_mem _))
  by_cases hvC : v ∈ C
  · obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hvC
    exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_image.mpr
      ⟨⟨j, hjlt⟩, (hX_mem ⟨j, hjlt⟩).mpr ⟨u, huH, hjEq.symm ▸ huv.symm⟩, hjEq⟩)
  · exact hvnotH (hHclosed u huH v hvC huv)

/-- **Chvátal–Erdős Hamiltonian cycle theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) on at
least `3` vertices and every independent set has size at most `k`, then `G` is Hamiltonian. -/
theorem chvatal_erdos_isHamiltonian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k) :
    G.IsHamiltonian := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hk0 : k = 0
  · exact absurd (hind {hneV.some} (by simp)) (by simp [hk0])
  by_cases hk1 : k = 1
  · have htop : G = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun huv => by_contra fun hnot => ?_⟩
      have := hind {u, v} fun x hx y hy hxy => by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        grind [SimpleGraph.adj_comm]
      rw [Finset.card_pair huv, hk1] at this
      omega
    exact htop ▸ SimpleGraph.isHamiltonian_top hcard
  -- Pick a longest simple cycle `C` using minimum degree `≥ k ≥ 2`.
  obtain ⟨C, hC, hCmax⟩ := exists_max_length_nodup (P := IsSimpleCycle G) (fun _ h => h.1)
    (exists_cycle_of_minDegree_ge_two G
      fun v => le_trans (by omega) (minDegree_ge_of_isVertexConnected G hconn v))
  have ⟨hCnd, hC3, hCadj⟩ := hC
  by_cases hfull : C.length = Fintype.card V
  · rw [isHamiltonian_iff_exists_cycEquiv G hcard]
    refine ⟨Equiv.ofBijective (fun i : Fin (Fintype.card V) => C[i.val]'(by omega))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => Fin.ext (hCnd.getElem_inj_iff.mp h), Fintype.card_fin _⟩), fun i => ?_⟩
    simpa only [Equiv.ofBijective_apply, finRotate_apply, Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, hfull] using hCadj ⟨i.val, by omega⟩
  · -- Pick a component `H` of `V \ C`, get `|X| ≥ k`, and build an independent set of size `|X|+1`.
    exfalso
    let U : Finset V := Finset.univ \ C.toFinset
    obtain ⟨h0, hh0U⟩ : U.Nonempty := by
      have := List.toFinset_card_of_nodup hCnd
      finset_card [C.toFinset]
    let H : Finset V :=
      Finset.univ.filter fun v => ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable ⟨h0, hh0U⟩ ⟨v, hv⟩
    have hh0H : h0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0U, .refl _⟩
    have hHdisj (v : V) (hv : v ∈ H) : v ∉ C := by simpa [U] using (Finset.mem_filter.mp hv).2.1
    have hHclosed (u : V) (hu : u ∈ H) (w : V) (hwC : w ∉ C) (hadj : G.Adj u w) : w ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [U] using hwC,
        (Finset.mem_filter.mp hu).2.2.trans (SimpleGraph.Adj.reachable hadj)⟩
    let X : Finset (Fin C.length) :=
      Finset.univ.filter fun i => ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h
    have hXpath {i j : Fin C.length} (hi : i ∈ X) (hj : j ∈ X) :
        ∃ Q : List V, ∃ hQne : Q ≠ [], Q.Nodup ∧ (∀ x ∈ Q, x ∉ C) ∧ Q.IsChain G.Adj ∧
          G.Adj (C[i.val]'i.isLt) (Q.head hQne) ∧ G.Adj (C[j.val]'j.isLt) (Q.getLast hQne) := by
      obtain ⟨h1, hh1, hadj1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨h2, hh2, hadj2⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨Q, hQne, hQnd, hQU, hQch, hQhead, hQlast⟩ := exists_simple_path_in_induce G U
        (Finset.mem_filter.mp hh1).2.1 (Finset.mem_filter.mp hh2).2.1
        ((Finset.mem_filter.mp hh1).2.2.symm.trans (Finset.mem_filter.mp hh2).2.2)
      exact ⟨Q, hQne, hQnd, fun x hx => by simpa [U] using hQU x hx, hQch,
        hQhead.symm ▸ hadj1, hQlast.symm ▸ hadj2⟩
    have hno_consec (i : Fin C.length) (hi : i ∈ X) : finRotate C.length i ∉ X := fun hi1 => by
      obtain ⟨Q, hQne, hQnd, hQdisj, hQch, hadj1, hadj2⟩ := hXpath hi hi1
      obtain ⟨C', hC', hlt⟩ :=
        exists_longer_cycle_of_consec_attach hC hQne hQnd hQdisj hQch hadj1 hadj2
      exact absurd (hCmax C' hC') (by omega)
    have hX_le : k ≤ X.card := card_attachments_ge_of_isVertexConnected hconn hC hh0H hHdisj
      hHclosed X (fun i => by simp [X]) hno_consec
    let succC : Fin C.length → V := fun i => C[(finRotate C.length i).val]'(finRotate _ i).isLt
    let I : Finset V := insert h0 (X.image succC)
    have hh0_not_img : h0 ∉ X.image succC := fun h =>
      let ⟨_, _, hjEq⟩ := Finset.mem_image.mp h
      hHdisj h0 hh0H (hjEq ▸ List.getElem_mem _)
    have hIcard : I.card = X.card + 1 := by
      rw [Finset.card_insert_of_notMem hh0_not_img, Finset.card_image_of_injective (f := succC) X
        ((List.nodup_iff_injective_getElem.mp hCnd).comp (finRotate C.length).injective)]
    have hIindep : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
        at hx hy
      rcases hx with hx0 | ⟨i, hiX, rfl⟩ <;> rcases hy with hy0 | ⟨j, hjX, rfl⟩
      · exact hxy (hx0.trans hy0.symm)
      · exact hno_consec j hjX (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h0, hh0H, (hx0 ▸ hadj).symm⟩)
      · exact hno_consec i hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0H, hy0 ▸ hadj⟩)
      · obtain ⟨Q, hQne, hQnd, hQdisj, hQch, hadj1, hadj2⟩ := hXpath hiX hjX
        obtain ⟨C', hC', hlt⟩ := exists_longer_cycle_of_succ_adj hC hQne hQnd hQdisj hQch
          (fun h => hxy (congrArg succC h)) (fun h => hno_consec i hiX (h ▸ hjX))
          (fun h => hno_consec j hjX (h ▸ hiX)) hadj1 hadj2 hadj
        exact absurd (hCmax C' hC') (by omega)
    exact absurd (hind I hIindep) (by omega)

/-- Apex-cone extension of `G` obtained by joining a universal vertex `none` to all of `V`. -/
private def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h => by cases x with | none => exact h | some v => exact G.loopless.irrefl v h⟩

/-- **Chvátal–Erdős Hamiltonian path theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) and
every independent set has size at most `k + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_hasHamiltonianPath [Fintype V]
    (G : SimpleGraph V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k + 1) :
    HasHamiltonianPath G := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hneV
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_cases h1 : Fintype.card V = 1
  · exact ⟨[hneV.some], List.cons_ne_nil _ _, List.nodup_singleton _, by simp [h1],
      List.isChain_singleton _⟩
  have hcardCone : 3 ≤ Fintype.card (Option V) :=
    (Fintype.card_option (α := V)).symm ▸ (by omega : 3 ≤ Fintype.card V + 1)
  have hcard_some (S : Finset (Option V)) :
      (Finset.univ.filter fun v : V => some v ∈ S).card = (S.erase none).card := by
    rw [← Finset.card_image_of_injective _ (Option.some_injective V)]
    exact congrArg Finset.card (Finset.ext fun x => by cases x <;> simp)
  have hconnCone : IsVertexConnected (coneGraph G) (k + 1) := by
    rw [isVertexConnected_iff_finset]
    refine ⟨by simpa [Fintype.card_option] using hconnF.1, fun S hS => ?_⟩
    by_cases hnone : (none : Option V) ∈ S
    · let S' : Finset V := Finset.univ.filter fun v : V => some v ∈ S
      have hS'card : S'.card < k := (Nat.add_lt_add_iff_right (k := 1)).mp
        (by rwa [hcard_some S, Finset.card_erase_add_one hnone])
      have hGconn := hconnF.2 S' hS'card
      let fHom : G.induce ((Finset.univ \ S' : Finset V) : Set V) →g
          (coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V)) :=
        ⟨fun x => ⟨some x.val, by simpa [S'] using x.property⟩, id⟩
      have hsurj (a : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))}) :
          ∃ x, fHom x = a := by
        rcases ha : a.val with _ | u
        · exact ((Finset.mem_sdiff.mp a.property).2 (ha ▸ hnone)).elim
        · exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by simpa [S', ← ha] using (Finset.mem_sdiff.mp a.property).2⟩⟩, Subtype.ext ha.symm⟩
      refine { preconnected := fun a b => ?_, nonempty := ⟨fHom hGconn.nonempty.some⟩ }
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      exact (hGconn x y).map fHom
    · let root : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))} :=
        ⟨none, by simp [hnone]⟩
      have hreach (x) :
          ((coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V))).Reachable
            root x := by
        rcases hx : x.val with _ | v
        · exact (Subtype.ext hx.symm : root = x) ▸ .refl _
        · exact SimpleGraph.Adj.reachable
            (show (coneGraph G).Adj none x.val by simp [coneGraph, hx])
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨root⟩ }
  have hindCone : ∀ I : Finset (Option V), (coneGraph G).IsIndepSet (I : Set (Option V)) →
      I.card ≤ k + 1 := fun I hI => by
    by_cases hnone : (none : Option V) ∈ I
    · exact (Finset.card_le_card (t := {none}) fun x hx => Finset.mem_singleton.mpr <|
        match x with | none => rfl | some _ => (hI hnone hx (by simp) trivial).elim).trans (by simp)
    · rw [← Finset.erase_eq_of_notMem hnone, ← hcard_some I]
      exact hind _ fun u hu v hv huv =>
        hI (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simpa using huv)
  -- Open the Hamiltonian cycle of `coneGraph G` at `none`.
  have : Nontrivial (Option V) := ⟨none, some hneV.some, by simp⟩
  obtain ⟨p, hp⟩ := (chvatal_erdos_isHamiltonian (coneGraph G) hcardCone hconnCone
    hindCone).exists_isHamiltonianCycle none
  let L := p.tail.support.dropLast
  have hnoneL : none ∉ L := fun h => by
    have hnd := hp.isHamiltonian_tail.isPath.support_nodup
    rw [← List.dropLast_append_getLast p.tail.support_ne_nil,
      SimpleGraph.Walk.getLast_support] at hnd
    exact (List.nodup_append.mp hnd).2.2 none h none (List.mem_singleton_self _) rfl
  let l := L.pmap (fun x (hx : x ≠ none) => x.get (Option.isSome_iff_ne_none.mpr hx))
    fun x hx h => hnoneL (h ▸ hx)
  have hl_map : l.map some = L := by simp [l, List.map_pmap]
  have hllen : l.length = Fintype.card V := by
    simpa [L, hp.isHamiltonian_tail.length_support] using congrArg List.length hl_map
  exact ⟨l, List.ne_nil_of_length_pos (hllen.symm ▸ hcard_pos),
    (List.nodup_map_iff (Option.some_injective V)).mp
      (hl_map.symm ▸ hp.isHamiltonian_tail.isPath.support_nodup.sublist (List.dropLast_sublist _)),
    hllen, (List.isChain_map (R := (coneGraph G).Adj) some).mp
      ((hl_map.trans List.dropLast_eq_take).symm ▸
        p.tail.isChain_adj_support.take (p.tail.support.length - 1))⟩

end ChvatalErdos

end Cslib.Combinatorics.HamiltonianAndGallai
