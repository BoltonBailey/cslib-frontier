/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Horn.PebbleGame
public import CslibFrontier.Logics.SecondOrder.Horn.BoundedTreewidth
public import CslibFrontier.Logics.SecondOrder.Horn.PolyTime
public import Mathlib.ModelTheory.Graph
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Tactic.FinCases

/-!
# Checked instances for Datalog pebble games, bounded treewidth, and SO∃-Horn polynomial time

This test module exercises ordinary (`module`) downstream imports of
`CslibFrontier.Logics.SecondOrder.Horn.PebbleGame`,
`CslibFrontier.Logics.SecondOrder.Horn.BoundedTreewidth`, and
`CslibFrontier.Logics.SecondOrder.Horn.PolyTime`:

1. **Datalog programs and existential pebble games (`PebbleGame`).** Defines a width-`2` Datalog
   program `noSelfLoopProg` forbidding self-loops (via a binary IDB predicate copying edges and a
   diagonal goal rule), checks positive (`K2`) and negative (`LoopVertex`) instances of
   `DatalogProgram.RealizeSNP` and `DatalogProgram.toHornSentence`, exhibits a nontrivial
   existential `2`-pebble winning family `PebbleFamily Language.graph 2 K3 K2` (where no global
   homomorphism `K3 → K2` exists) to apply `datalog_realizeSNP_of_pebbleFamily`, and applies
   `datalog_realizeSNP_of_finite_substructures` to the infinite loopless complete graph on `ℕ`.
2. **Oligomorphicity, treewidth, CSP, and canonical Datalog (`BoundedTreewidth`).** Exhibits both
   a positive (`K2`) and a negative (`NatLe`, i.e. `(ℕ, ≤)`) instance of `IsOligomorphic`, checks
   `structTreewidth` on `P3` (`≤ 1`), `LoopVertex` (`≤ 1`), and `K3` (exact treewidth `2`), checks
   `canonicalDatalog_isQF`, and checks positive (`P3`) and negative (`LoopVertex` at `k = 1`,
   `K3` at `k = 2`) instances of `CSP` and `canonicalDatalog_iff_of_treewidth_le`.
3. **Polynomial-time data complexity (`PolyTime`).** Applies `hornSentence_queryLanguage_mem_P`
   to `noSelfLoopProg.toHornSentence` and explicitly verifies the `|M| < 2` small-structure
   boundary on encoded inputs of cardinality `0` (accepted), `1` without self-loop (accepted), and
   `1` with self-loop (rejected).
-/

@[expose] public section

namespace Cslib.Tests.SecondOrderHornPebbleGame

open FirstOrder Language Structure CategoryTheory
open Cslib.Logic Cslib.Logic.ESO.Horn Cslib.Logic.ESO.Horn.PebbleGame Cslib.Complexity

/-! ### Graph structures and vocabulary -/

/-- The graph vocabulary with its single binary adjacency relation. -/
def graphVocabulary : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .adj⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .adj⟩ => rfl }

instance : Finite (Σ n, Language.graph.Relations n) :=
  Finite.of_equiv (Fin 1) graphVocabulary.symbol

/-- Vertex type of `K₂`. -/
structure K2 where
  /-- Underlying vertex index. -/
  val : Fin 2
  deriving DecidableEq

instance : Fintype K2 := Fintype.ofEquiv (Fin 2) ⟨K2.mk, K2.val, fun _ => rfl, fun _ => rfl⟩

instance : Language.graph.Structure K2 := (⊤ : SimpleGraph K2).structure

/-- Vertex type of `K₃`. -/
structure K3 where
  /-- Underlying vertex index. -/
  val : Fin 3
  deriving DecidableEq

instance : Fintype K3 := Fintype.ofEquiv (Fin 3) ⟨K3.mk, K3.val, fun _ => rfl, fun _ => rfl⟩

instance : Language.graph.Structure K3 := (⊤ : SimpleGraph K3).structure

/-- Vertex type of the path `P₃` (`0 — 1 — 2`). -/
structure P3 where
  /-- Underlying vertex index. -/
  val : Fin 3
  deriving DecidableEq

instance : Fintype P3 := Fintype.ofEquiv (Fin 3) ⟨P3.mk, P3.val, fun _ => rfl, fun _ => rfl⟩

/-- The simple path graph `P₃` (`0 — 1 — 2`). -/
def path3Graph : SimpleGraph P3 where
  Adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance : Language.graph.Structure P3 := path3Graph.structure

/-- Single-vertex directed graph with a self-loop. -/
structure LoopVertex where
  /-- Underlying vertex index. -/
  val : Fin 1
  deriving DecidableEq

instance : Fintype LoopVertex :=
  Fintype.ofEquiv (Fin 1) ⟨LoopVertex.mk, LoopVertex.val, fun _ => rfl, fun _ => rfl⟩

instance : Language.graph.Structure LoopVertex where
  funMap f := isEmptyElim f
  RelMap
    | .adj, _ => True

/-- The ordered natural numbers `(ℕ, ≤)` as a directed graph. -/
structure NatLe where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

instance : Language.graph.Structure NatLe where
  funMap f := isEmptyElim f
  RelMap
    | .adj, x => (x 0).val ≤ (x 1).val

/-- The loopless complete graph on `ℕ`. -/
structure NatComplete where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

instance : Nonempty NatComplete := ⟨⟨0⟩⟩

instance : Language.graph.Structure NatComplete := (⊤ : SimpleGraph NatComplete).structure

/-! ### 1. Datalog programs, existential pebble games, and finite-substructure transfer -/

/-- A width-`2` Datalog program over `Language.graph` whose rules copy `adj(x, y)` into a binary
IDB predicate `R(x, y)` and forbid `R(x, x)`. Thus `noSelfLoopProg.RealizeSNP M` holds iff `M`
has no self-loops. -/
def noSelfLoopProg : DatalogProgram Language.graph where
  Var := Unit
  arity := fun _ => 2
  rules :=
    [ { width := 2
        edbBody := [{ arity := 2, rel := .adj, args := ![0, 1] }]
        idbBody := []
        head := some ⟨(), ![0, 1]⟩ },
      { width := 1
        edbBody := []
        idbBody := [⟨(), ![0, 0]⟩]
        head := none } ]

/-- `noSelfLoopProg` has maximum rule width `2`. -/
theorem noSelfLoopProg_maxWidth : noSelfLoopProg.maxWidth = 2 := rfl

/-- `noSelfLoopProg.RealizeSNP M` holds if and only if `M` has no self-loops. -/
theorem noSelfLoopProg_realizeSNP_iff (M : Type*) [Language.graph.Structure M] :
    noSelfLoopProg.RealizeSNP M ↔ ∀ x : M, ¬ RelMap Language.adj ![x, x] := by
  simp only [DatalogProgram.realizeSNP_iff, noSelfLoopProg, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, DatalogRule.holds_iff, DatalogAtom.holds_iff,
    IsEmpty.forall_iff, implies_true, Option.elim_some, Option.elim_none, ESO.Horn.Atom.Holds]
  constructor
  · rintro ⟨R, hcopy, hgoal⟩ x hx
    have hcomp2 : (![x, x] : Fin 2 → M) ∘ ![0, 1] = ![x, x] := by
      ext i; fin_cases i <;> rfl
    have hcomp1 : (![x] : Fin 1 → M) ∘ ![0, 0] = ![x, x] := by
      ext i; fin_cases i <;> rfl
    have hRxx : (![x, x] : Fin 2 → M) ∈ R () := by
      have h := hcopy ![x, x] (by rwa [hcomp2]) trivial
      rwa [hcomp2] at h
    exact hgoal ![x] trivial (by rwa [hcomp1])
  · intro hno
    refine ⟨fun _ => {t : Fin 2 → M | t 0 ≠ t 1}, ?_, ?_⟩
    · intro v hv _
      change v 0 ≠ v 1
      intro heq
      have hcomp : v ∘ ![0, 1] = ![v 0, v 0] := by
        ext i; fin_cases i
        · rfl
        · exact heq.symm
      rw [hcomp] at hv
      exact hno (v 0) hv
    · intro v _ hv
      exact hv rfl

/-- Positive checked instance: `K2` satisfies `noSelfLoopProg` (both in Horn-SNP semantics and via
`toHornSentence`). -/
theorem noSelfLoopProg_realize_K2 :
    noSelfLoopProg.RealizeSNP K2 ∧ noSelfLoopProg.toHornSentence.Realize K2 := by
  have h : noSelfLoopProg.RealizeSNP K2 :=
    (noSelfLoopProg_realizeSNP_iff K2).2 fun x hx => hx rfl
  exact ⟨h, (noSelfLoopProg.realize_toHornSentence K2).2 h⟩

/-- Negative checked instance: `LoopVertex` fails `noSelfLoopProg` and
`noSelfLoopProg.toHornSentence`. -/
example :
    ¬ noSelfLoopProg.RealizeSNP LoopVertex ∧
      ¬ noSelfLoopProg.toHornSentence.Realize LoopVertex := by
  have h : ¬ noSelfLoopProg.RealizeSNP LoopVertex := by
    rw [noSelfLoopProg_realizeSNP_iff]
    push Not
    exact ⟨⟨0⟩, trivial⟩
  exact ⟨h, fun h' => h ((noSelfLoopProg.realize_toHornSentence LoopVertex).1 h')⟩

/-- There is no graph homomorphism from `K3` to `K2` (by pigeonhole on `Fin 3 → Fin 2`). -/
theorem not_nonempty_hom_K3_K2 : ¬ Nonempty (K3 →[Language.graph] K2) := by
  rintro ⟨f⟩
  have hne : ∀ a b : K3, a ≠ b → (f a).val.val ≠ (f b).val.val := fun a b hab hEq =>
    f.map_rel Language.adj ![a, b] hab (by
      cases ha : f a; cases hb : f b; simp_all [Fin.ext_iff])
  have c0 := (f ⟨0⟩).val.isLt
  have c1 := (f ⟨1⟩).val.isLt
  have c2 := (f ⟨2⟩).val.isLt
  have n01 := hne ⟨0⟩ ⟨1⟩ (by decide)
  have n02 := hne ⟨0⟩ ⟨2⟩ (by decide)
  have n12 := hne ⟨1⟩ ⟨2⟩ (by decide)
  omega

/-- A concrete nontrivial existential `2`-pebble winning family from `K3` to `K2`: all partial maps
defined on subsets of size at most `2` that are injective on their domain. Although no global
homomorphism `K3 → K2` exists, Duplicator wins the existential `2`-pebble game. -/
def pebbleFamilyK3K2 : PebbleFamily Language.graph 2 K3 K2 where
  mem S h := S.card ≤ 2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h x ≠ h y
  congr hEq := fun ⟨hcard, hinj⟩ =>
    ⟨hcard, fun x hx y hy hne => by rw [← hEq x hx, ← hEq y hy]; exact hinj x hx y hy hne⟩
  empty_mem := ⟨fun _ => ⟨0⟩, by simp⟩
  card_le h := h.1
  isPartialHom := fun {_ _} ⟨_, hinj⟩ {_} R x hx hrel => by
    cases R
    exact hinj (x 0) (hx 0) (x 1) (hx 1) hrel
  down := fun ⟨hcard, hinj⟩ hsub =>
    ⟨(Finset.card_le_card hsub).trans hcard, fun x hx y hy hne => hinj x (hsub hx) y (hsub hy) hne⟩
  forth := fun {hdec} {S} {h} ⟨_, hinj⟩ hlt x => by
    classical
    by_cases hx : x ∈ S
    · refine ⟨h, fun _ _ => rfl, ?_⟩
      rw [Finset.insert_eq_of_mem hx]
      exact ⟨Nat.le_of_lt hlt, hinj⟩
    · have hcard1 : S.card ≤ 1 := Nat.lt_succ_iff.mp hlt
      by_cases hEmpty : S = ∅
      · subst hEmpty
        refine ⟨h, fun _ hm => False.elim (Finset.notMem_empty _ hm), ?_⟩
        refine ⟨by simp, fun a ha b hb hne => ?_⟩
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
        exact absurd rfl hne
      · obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
        have hSsing : S = {y} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => by
            by_contra hzy
            have h2 : 2 ≤ S.card := by
              have hsub : ({y, z} : Finset K3) ⊆ S := by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hy
                · rw [Finset.mem_singleton.mp hu']; exact hz
              have hpair : ({y, z} : Finset K3).card = 2 :=
                Finset.card_pair (Ne.symm hzy)
              exact hpair ▸ Finset.card_le_card hsub
            omega⟩
        let c : K2 := if h y = ⟨0⟩ then ⟨1⟩ else ⟨0⟩
        have hc : c ≠ h y := by
          dsimp only [c]
          split_ifs with h0
          · rw [h0]; decide
          · exact Ne.symm h0
        let h' : K3 → K2 := fun z => if z = x then c else h z
        have hyx : y ≠ x := fun hEq => hx (hEq ▸ hy)
        have hh'x : h' x = c := ite_eq_left_iff.mpr fun hne => absurd rfl hne
        have hh'y : h' y = h y := ite_eq_right_iff.mpr fun hEq => absurd hEq hyx
        refine ⟨h', fun z hz => ?_, ?_, ?_⟩
        · have hzx : z ≠ x := fun hEq => hx (hEq ▸ hz)
          exact ite_eq_right_iff.mpr fun hEq => absurd hEq hzx
        · rw [Finset.card_insert_of_notMem hx]
          omega
        · intro a ha b hb hne
          rw [hSsing] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hne
          · rw [Finset.mem_singleton.mp hb', hh'x, hh'y]
            exact hc
          · rw [Finset.mem_singleton.mp ha', hh'x, hh'y]
            exact hc.symm
          · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hne
            exact absurd rfl hne

/-- Exercising `datalog_realizeSNP_of_pebbleFamily`: even though `K3` has no homomorphism to `K2`,
the existential `2`-pebble family `pebbleFamilyK3K2` transfers `noSelfLoopProg.RealizeSNP` from
`K2` to `K3`. -/
example : noSelfLoopProg.RealizeSNP K3 :=
  datalog_realizeSNP_of_pebbleFamily noSelfLoopProg (by rw [noSelfLoopProg_maxWidth])
    pebbleFamilyK3K2 noSelfLoopProg_realize_K2.1

/-- Exercising `datalog_realizeSNP_of_finite_substructures` with its substructure hypothesis on the
infinite loopless complete graph `NatComplete`. -/
example : noSelfLoopProg.RealizeSNP NatComplete :=
  datalog_realizeSNP_of_finite_substructures noSelfLoopProg NatComplete fun S _ _ =>
    (noSelfLoopProg_realizeSNP_iff S).2 fun _ hx => hx rfl

/-! ### 2. Oligomorphicity, treewidth, CSP, and canonical Datalog -/

/-- Positive checked instance of `IsOligomorphic`: every finite structure (`K2`) is oligomorphic. -/
theorem isOligomorphic_K2 : IsOligomorphic Language.graph K2 := fun n =>
  @Finite.of_surjective _ _ _ (Quotient.mk (sameOrbitSetoid Language.graph K2 n))
    Quotient.mk_surjective

/-- Negative checked instance of `IsOligomorphic`: `(ℕ, ≤)` has trivial automorphism group and hence
infinitely many orbits on `1`-tuples. -/
example : ¬ IsOligomorphic Language.graph NatLe := by
  intro holig
  have hAutId : ∀ (g : NatLe ≃[Language.graph] NatLe) (n : ℕ), (g ⟨n⟩).val = n := by
    intro g n
    have hle : ∀ a b : NatLe, (g a).val ≤ (g b).val ↔ a.val ≤ b.val := fun a b =>
      g.map_rel Language.adj ![a, b]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hge : n ≤ (g ⟨n⟩).val := by
        cases n with
        | zero => exact Nat.zero_le _
        | succ m =>
          have h1 : (g ⟨m⟩).val ≤ (g ⟨m + 1⟩).val := (hle ⟨m⟩ ⟨m + 1⟩).2 (Nat.le_succ m)
          have h2 : (g ⟨m⟩).val ≠ (g ⟨m + 1⟩).val := fun h => by
            have hEq : g ⟨m⟩ = g ⟨m + 1⟩ := by
              cases hgm : g ⟨m⟩; cases hgm1 : g ⟨m + 1⟩; simp_all
            have hInj : m = m + 1 := congrArg NatLe.val (g.injective hEq)
            omega
          have ihm : (g ⟨m⟩).val = m := ih m (Nat.lt_succ_self m)
          omega
      have hle' : (g ⟨n⟩).val ≤ n := by
        by_contra hgt
        have hlt : n < (g ⟨n⟩).val := Nat.lt_of_not_ge hgt
        have hlt_pre : (g.symm ⟨n⟩).val < n := by
          have h1 : (g (g.symm ⟨n⟩)).val < (g ⟨n⟩).val := by rwa [g.apply_symm_apply]
          have h2 : (g.symm ⟨n⟩).val ≤ n := (hle (g.symm ⟨n⟩) ⟨n⟩).1 (Nat.le_of_lt h1)
          have h3 : (g.symm ⟨n⟩).val ≠ n := fun h => by
            have hEq : g.symm ⟨n⟩ = ⟨n⟩ := by cases hs : g.symm ⟨n⟩; simp_all
            rw [hEq] at h1
            exact Nat.lt_irrefl _ h1
          omega
        have hfix : (g (g.symm ⟨n⟩)).val = (g.symm ⟨n⟩).val := ih (g.symm ⟨n⟩).val hlt_pre
        rw [g.apply_symm_apply] at hfix
        dsimp only at hfix
        omega
      exact Nat.le_antisymm hle' hge
  let f : ℕ → Quotient (sameOrbitSetoid Language.graph NatLe 1) :=
    fun n => Quotient.mk (sameOrbitSetoid Language.graph NatLe 1) (fun _ => ⟨n⟩)
  have hf : Function.Injective f := by
    intro m n hmn
    obtain ⟨g, hg⟩ := Quotient.exact hmn
    have h0 := congrArg NatLe.val (congrFun hg 0)
    change (g ⟨m⟩).val = n at h0
    rw [hAutId g m] at h0
    exact h0
  have : Finite (Quotient (sameOrbitSetoid Language.graph NatLe 1)) := holig 1
  have : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

/-- `canonicalDatalog` on `K2` has quantifier-free guards. -/
example : (canonicalDatalog K2 isOligomorphic_K2 1).IsQF :=
  canonicalDatalog_isQF K2 isOligomorphic_K2 1

/-- The Gaifman graph of `P3` is `path3Graph`, whose treewidth is at most `1` (witnessed by the
two-bag rooted tree decomposition `{0, 1}` and `{1, 2}`). -/
theorem structTreewidth_P3_le_one : structTreewidth (L := Language.graph) P3 ≤ 1 := by
  rw [structTreewidth, FO.Locality.gaifmanGraph_structure path3Graph]
  rw [SimpleGraph.treewidth_le_iff_exists_rooted]
  refine ⟨1,
    { parent := fun _ => 0
      parent_zero := rfl
      parent_lt := fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · decide
      bag := fun i => if i = 0 then {⟨0⟩, ⟨1⟩} else {⟨1⟩, ⟨2⟩}
      exists_mem_bag := fun ⟨v⟩ => by
        fin_cases v
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      exists_adj_mem_bag := fun ⟨u⟩ ⟨v⟩ huv => by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨1, by simp⟩
      top_unique := fun ⟨v⟩ i j hi hti hj htj => by
        fin_cases v <;> fin_cases i <;> fin_cases j <;> simp_all },
    ?_⟩
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro i
  fin_cases i <;> decide

/-- Bundled `P3` graph structure. -/
abbrev P3Bundled : Bundled.{0} Language.graph.Structure := Bundled.of P3

/-- Bundled `LoopVertex` graph structure. -/
abbrev LoopVertexBundled : Bundled.{0} Language.graph.Structure := Bundled.of LoopVertex

/-- Bundled `K3` graph structure. -/
abbrev K3Bundled : Bundled.{0} Language.graph.Structure := Bundled.of K3

/-- Positive checked instance for `CSP` and `canonicalDatalog_iff_of_treewidth_le`: `P3` has
treewidth `≤ 1`, is 2-colorable (`∈ CSP Language.graph K2`), and satisfies
`canonicalDatalog K2 _ 1`. -/
example :
    P3Bundled ∈ CSP Language.graph K2 ∧
      (canonicalDatalog K2 isOligomorphic_K2 1).Realize P3 := by
  have : Finite P3Bundled := inferInstanceAs (Finite P3)
  have hCSP : P3Bundled ∈ CSP Language.graph K2 := by
    refine ⟨this, ⟨{
      toFun := fun x => if x.val = 1 then ⟨1⟩ else ⟨0⟩
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun {n} r x hx => by
        cases r with
        | adj =>
          rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          · change (if (x 0).val = 1 then (⟨1⟩ : K2) else ⟨0⟩) ≠
              (if (x 1).val = 1 then (⟨1⟩ : K2) else ⟨0⟩)
            rw [h0, h1]
            decide }⟩⟩
  have hReal :=
    (canonicalDatalog_iff_of_treewidth_le K2 isOligomorphic_K2 1
      P3Bundled structTreewidth_P3_le_one).2 hCSP
  exact ⟨hCSP, hReal⟩

/-- Negative checked instance at `k = 1`: `LoopVertex` has treewidth `0 ≤ 1`, does not belong to
`CSP Language.graph K2`, and fails `canonicalDatalog K2 _ 1`. -/
example :
    structTreewidth (L := Language.graph) LoopVertex ≤ 1 ∧
    LoopVertexBundled ∉ CSP Language.graph K2 ∧
    ¬ (canonicalDatalog K2 isOligomorphic_K2 1).Realize LoopVertex := by
  have : Finite LoopVertexBundled := inferInstanceAs (Finite LoopVertex)
  have htw : structTreewidth (L := Language.graph) LoopVertex ≤ 1 := by
    rw [structTreewidth]
    have hcard : (FO.Locality.gaifmanGraph Language.graph LoopVertex).treewidth ≤
        Fintype.card LoopVertex - 1 := SimpleGraph.treewidth_le_card
    have h1 : Fintype.card LoopVertex = 1 := Fintype.card_fin 1
    omega
  have hNotCSP : LoopVertexBundled ∉ CSP Language.graph K2 := by
    rintro ⟨_, ⟨f⟩⟩
    exact f.map_rel Language.adj ![⟨0⟩, ⟨0⟩] trivial rfl
  have hNotReal : ¬ (canonicalDatalog K2 isOligomorphic_K2 1).Realize LoopVertex :=
    mt (canonicalDatalog_iff_of_treewidth_le K2 isOligomorphic_K2 1
      LoopVertexBundled htw).1 hNotCSP
  exact ⟨htw, hNotCSP, hNotReal⟩

/-- Exact treewidth and negative `CSP` / `canonicalDatalog` witness on `K3`:
`structTreewidth K3 = 2` (in particular `¬ structTreewidth K3 ≤ 1`),
`K3 ∉ CSP Language.graph K2`, and `K3` fails `canonicalDatalog K2 _ 2`. -/
example :
    structTreewidth (L := Language.graph) K3 = 2 ∧
    K3Bundled ∉ CSP Language.graph K2 ∧
    ¬ (canonicalDatalog K2 isOligomorphic_K2 2).Realize K3 := by
  have : Finite K3Bundled := inferInstanceAs (Finite K3)
  have htw : structTreewidth (L := Language.graph) K3 = 2 := by
    rw [structTreewidth, FO.Locality.gaifmanGraph_structure (⊤ : SimpleGraph K3),
      SimpleGraph.treewidth_top]
    have h3 : Fintype.card K3 = 3 := Fintype.card_fin 3
    omega
  have hNotCSP : K3Bundled ∉ CSP Language.graph K2 := by
    rintro ⟨_, hhom⟩
    exact not_nonempty_hom_K3_K2 hhom
  have hNotReal : ¬ (canonicalDatalog K2 isOligomorphic_K2 2).Realize K3 :=
    mt (canonicalDatalog_iff_of_treewidth_le K2 isOligomorphic_K2 2
      K3Bundled (le_of_eq htw)).1 hNotCSP
  exact ⟨htw, hNotCSP, hNotReal⟩

/-! ### 3. Polynomial-time evaluation and the `|M| < 2` small-structure boundary -/

/-- Checked client call to `hornSentence_queryLanguage_mem_P`: the loop-free graph query defined by
`noSelfLoopProg.toHornSentence` belongs to `P encStructure`. -/
example :
    graphVocabulary.queryLanguage
      {M : Bundled.{0} Language.graph.Structure | noSelfLoopProg.toHornSentence.Realize M} ∈
      P encStructure :=
  hornSentence_queryLanguage_mem_P graphVocabulary noSelfLoopProg.toHornSentence

/-- Small-structure boundary (`|M| < 2`): `graphVocabulary.queryLanguage` for
`noSelfLoopProg.toHornSentence` accepts the empty graph (`n = 0`) and the loopless 1-vertex graph
(`n = 1`), and rejects the 1-vertex self-loop graph (`n = 1`). -/
example :
    ((0, [ [] ]) : EncodedStructure) ∈ graphVocabulary.queryLanguage
        {M : Bundled.{0} Language.graph.Structure | noSelfLoopProg.toHornSentence.Realize M} ∧
      ((1, [ [false] ]) : EncodedStructure) ∈ graphVocabulary.queryLanguage
        {M : Bundled.{0} Language.graph.Structure | noSelfLoopProg.toHornSentence.Realize M} ∧
      ((1, [ [true] ]) : EncodedStructure) ∉ graphVocabulary.queryLanguage
        {M : Bundled.{0} Language.graph.Structure | noSelfLoopProg.toHornSentence.Realize M} := by
  have hidx : tupleIndex (![0, 0] : Fin 2 → Fin 1) = 0 :=
    Nat.lt_one_iff.mp (tupleIndex_lt (![0, 0] : Fin 2 → Fin 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [Vocabulary.mem_queryLanguage]
    refine ⟨⟨rfl, fun i => by fin_cases i; rfl⟩, ?_⟩
    let _ : Language.graph.Structure (Fin 0) := graphVocabulary.decode (0, [ [] ])
    change noSelfLoopProg.toHornSentence.Realize (Fin 0)
    rw [noSelfLoopProg.realize_toHornSentence, noSelfLoopProg_realizeSNP_iff]
    exact fun x => Fin.elim0 x
  · rw [Vocabulary.mem_queryLanguage]
    refine ⟨⟨rfl, fun i => by fin_cases i; rfl⟩, ?_⟩
    let _ : Language.graph.Structure (Fin 1) := graphVocabulary.decode (1, [ [false] ])
    change noSelfLoopProg.toHornSentence.Realize (Fin 1)
    rw [noSelfLoopProg.realize_toHornSentence, noSelfLoopProg_realizeSNP_iff]
    intro x hrel
    have h0 : x = 0 := Subsingleton.elim x 0
    subst h0
    change ([false].getD (tupleIndex (![0, 0] : Fin 2 → Fin 1)) false = true) at hrel
    rw [hidx] at hrel
    cases hrel
  · rw [Vocabulary.mem_queryLanguage]
    rintro ⟨_, hreal⟩
    let _ : Language.graph.Structure (Fin 1) := graphVocabulary.decode (1, [ [true] ])
    change noSelfLoopProg.toHornSentence.Realize (Fin 1) at hreal
    rw [noSelfLoopProg.realize_toHornSentence, noSelfLoopProg_realizeSNP_iff] at hreal
    apply hreal 0
    change ([true].getD (tupleIndex (![0, 0] : Fin 2 → Fin 1)) false = true)
    rw [hidx]
    rfl

end Cslib.Tests.SecondOrderHornPebbleGame
