/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Basic

import Cslib.Foundations.Relation.Preserves
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Monotone.Clique.Essential
import CslibFrontier.Computability.Circuit.Unfolding
import Mathlib.Tactic.GCongr

/-!
# Series-parallel simulations (`mNC¹ ⊆ mL`) and `mNL ⊆ mP/poly`

This module defines single-variable contacts (`input`), series and parallel composition
(`series`, `parallel`), and the linear-size monotone formula translation (`ofFormula`), proving
`MonotoneNC_one_subset_MonotoneL` (`mNC¹ ⊆ mL`) and, via iterated monotone Boolean matrix
squaring, `MonotoneNL_subset_MonotonePPoly` (`mNL ⊆ mP/poly`).

## Main definitions

* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.input`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.series`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.parallel`: single-contact and series-parallel
  network combinators.
* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.combineAux`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.ofFormulaAux`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.ofFormula`: constant-eliminating series-parallel
  simulation of monotone formulas.

## Main results

* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_input`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_series`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_parallel`.
* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_ofFormula`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.size_ofFormula_le_leafSize`.
* `Cslib.Circuits.Monotone.MonotoneNC_one_subset_MonotoneL`,
  `Cslib.Circuits.Monotone.MonotoneNL_subset_MonotonePPoly`.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib Cslib.BitString Cslib.Circuits Finset
open scoped BigOperators

namespace MonotoneSwitchingNetwork

/-- Two-vertex single-variable contact switching network for input `i`. -/
@[expose] def input (n : ℕ) (i : Fin n) : MonotoneSwitchingNetwork n where
  size := 2
  start := 0
  target := 1
  edges := [⟨0, 1, some i⟩]

/-- Undirected evaluation of the single-variable contact network `input n i` returns `x i`. -/
@[simp] theorem evalUndir_input (n : ℕ) (i : Fin n) (x : BitString n) :
    (input n i).evalUndir x = x i := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true]
  refine ⟨fun h => ?_, fun hx => Relation.ReflTransGen.single
    ⟨⟨(input n i).start, (input n i).target, some i⟩, List.Mem.head _,
      Or.inl ⟨rfl, rfl⟩, by simpa using hx⟩⟩
  rcases h.cases_head with h01 | ⟨_, ⟨e, he, _, ha⟩, _⟩
  · exact absurd h01 (by simp [input])
  · obtain rfl : e = ⟨(input n i).start, (input n i).target, some i⟩ := List.mem_singleton.1 he
    simpa using ha

private theorem reach_of_mapFin_mem {n : ℕ} {N M : MonotoneSwitchingNetwork n}
    (f : Fin N.size → Fin M.size) (hf : ∀ e ∈ N.edges, e.mapFin f ∈ M.edges)
    (x : BitString n) {u v : Fin N.size} (h : Relation.ReflTransGen (N.undirAdj x) u v) :
    Relation.ReflTransGen (M.undirAdj x) (f u) (f v) :=
  h.lift f fun _ _ ⟨e, he, huv, ha⟩ =>
    ⟨e.mapFin f, hf e he,
      huv.imp (fun ⟨hs, hd⟩ => ⟨congrArg f hs, congrArg f hd⟩)
        (fun ⟨hs, hd⟩ => ⟨congrArg f hs, congrArg f hd⟩), ha⟩

private theorem addCases_preserved_of_bridges {n : ℕ} {N₀ N₁ : MonotoneSwitchingNetwork n}
    {s t : Fin (N₀.size + N₁.size)}
    {bridges : List (MonotoneSwitchingEdge (N₀.size + N₁.size) n)}
    {x : BitString n} {P₀ : Fin N₀.size → Prop} {P₁ : Fin N₁.size → Prop}
    (hP₀ : ∀ u v, P₀ u → N₀.undirAdj x u v → P₀ v)
    (hP₁ : ∀ u v, P₁ u → N₁.undirAdj x u v → P₁ v)
    (hbr : ∀ e ∈ bridges, e.active x = true →
      (Fin.addCases P₀ P₁ e.src → Fin.addCases P₀ P₁ e.dst) ∧
      (Fin.addCases P₀ P₁ e.dst → Fin.addCases P₀ P₁ e.src))
    {a b : Fin (N₀.size + N₁.size)}
    (hab : Relation.ReflTransGen
      (MonotoneSwitchingNetwork.undirAdj
        ⟨N₀.size + N₁.size, s, t,
          N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
          N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++ bridges⟩ x)
      a b) :
    Fin.addCases P₀ P₁ a → Fin.addCases P₀ P₁ b := by
  refine (Relation.preserves_reflTransGen_iff.2 fun _ _ ⟨e, he, huv, ha⟩ hu => ?_) hab
  simp only [List.mem_append, List.mem_map] at he
  rcases he with (⟨e₀, he₀, rfl⟩ | ⟨e₁, he₁, rfl⟩) | hebr
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [MonotoneSwitchingEdge.mapFin, Fin.addCases_left] at hu ⊢
    · exact hP₀ _ _ hu ⟨e₀, he₀, Or.inl ⟨rfl, rfl⟩, ha⟩
    · exact hP₀ _ _ hu ⟨e₀, he₀, Or.inr ⟨rfl, rfl⟩, ha⟩
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [MonotoneSwitchingEdge.mapFin, Fin.addCases_right] at hu ⊢
    · exact hP₁ _ _ hu ⟨e₁, he₁, Or.inl ⟨rfl, rfl⟩, ha⟩
    · exact hP₁ _ _ hu ⟨e₁, he₁, Or.inr ⟨rfl, rfl⟩, ha⟩
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hbr e hebr ha).1 hu
    · exact (hbr e hebr ha).2 hu

/-- Series composition of `N₀` and `N₁` on disjoint vertex blocks (`N₀.size + N₁.size`), joining
`N₀.target` to `N₁.start` by a free rectifier edge. -/
@[expose] def series {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) :
    MonotoneSwitchingNetwork n where
  size := N₀.size + N₁.size
  start := Fin.castAdd N₁.size N₀.start
  target := Fin.natAdd N₀.size N₁.target
  edges :=
    N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
    N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
    [⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩]

/-- Undirected evaluation of the series composition computes the conjunction of its components. -/
@[simp] theorem evalUndir_series {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) (x : BitString n) :
    (series N₀ N₁).evalUndir x = (N₀.evalUndir x && N₁.evalUndir x) := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true, Bool.and_eq_true, evalUndir_eq_true, evalUndir_eq_true]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
  · by_contra hno
    have hres := addCases_preserved_of_bridges
      (P₀ := Relation.ReflTransGen (N₀.undirAdj x) N₀.start) (P₁ := fun _ => False)
      (fun _ _ hu => hu.tail) (fun _ _ hf _ => hf.elim)
      (fun e he _ => by
        rw [List.mem_singleton.1 he]
        simp [hno])
      h (by simpa only [series, Fin.addCases_left] using Relation.ReflTransGen.refl)
    simp only [series, Fin.addCases_right] at hres
  · have hres := addCases_preserved_of_bridges
      (P₀ := fun _ => True) (P₁ := Relation.ReflTransGen (N₁.undirAdj x) N₁.start)
      (fun _ _ _ _ => trivial) (fun _ _ hu => hu.tail)
      (fun e he _ => by
        rw [List.mem_singleton.1 he]
        simp [Relation.ReflTransGen.refl])
      h (by simp [series])
    simpa only [series, Fin.addCases_right] using hres
  · have hL := reach_of_mapFin_mem (M := series N₀ N₁) (Fin.castAdd N₁.size)
      (fun _ he => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))) x h0
    have hR := reach_of_mapFin_mem (M := series N₀ N₁) (Fin.natAdd N₀.size)
      (fun _ he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))) x h1
    exact hL.trans ((Relation.ReflTransGen.single
      ⟨⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩,
        List.mem_append_right _ (List.Mem.head _), Or.inl ⟨rfl, rfl⟩, rfl⟩).trans hR)

/-- Parallel composition of `N₀` and `N₁` on disjoint vertex blocks (`N₀.size + N₁.size`), joining
`N₀.start` to `N₁.start` and `N₀.target` to `N₁.target` by free rectifier edges. -/
@[expose] def parallel {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) :
    MonotoneSwitchingNetwork n where
  size := N₀.size + N₁.size
  start := Fin.castAdd N₁.size N₀.start
  target := Fin.castAdd N₁.size N₀.target
  edges :=
    N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
    N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
    [⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩,
     ⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩]

/-- Undirected evaluation of the parallel composition computes the disjunction of its components. -/
@[simp] theorem evalUndir_parallel {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) (x : BitString n) :
    (parallel N₀ N₁).evalUndir x = (N₀.evalUndir x || N₁.evalUndir x) := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true, Bool.or_eq_true, evalUndir_eq_true, evalUndir_eq_true]
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hres := addCases_preserved_of_bridges
      (P₀ := Relation.ReflTransGen (N₀.undirAdj x) N₀.start)
      (P₁ := Relation.ReflTransGen (N₁.undirAdj x) N₁.start)
      (fun _ _ hu => hu.tail) (fun _ _ hu => hu.tail)
      (fun e he _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp [Relation.ReflTransGen.refl]
        · simp [hno.1, hno.2])
      h (by simpa only [parallel, Fin.addCases_left] using Relation.ReflTransGen.refl)
    exact hno.1 (by simpa only [parallel, Fin.addCases_left] using hres)
  · rintro (h0 | h1)
    · exact reach_of_mapFin_mem (M := parallel N₀ N₁) (Fin.castAdd N₁.size)
        (fun _ he => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))) x h0
    · have hmid := reach_of_mapFin_mem (M := parallel N₀ N₁) (Fin.natAdd N₀.size)
        (fun _ he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))
        x h1
      exact (Relation.ReflTransGen.single
        ⟨⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩,
          List.mem_append_right _ (List.Mem.head _), Or.inl ⟨rfl, rfl⟩, rfl⟩).trans
        (hmid.trans (Relation.ReflTransGen.single
          ⟨⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩,
            List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)),
            Or.inr ⟨rfl, rfl⟩, rfl⟩))

/-- Auxiliary constant-eliminating combination for monotone formula translation. -/
@[expose] def combineAux {n : ℕ} (zero : Bool)
    (comb : MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n)
    (l r : Bool ⊕ MonotoneSwitchingNetwork n) : Bool ⊕ MonotoneSwitchingNetwork n :=
  match l, r with
  | .inl b, r => if b == zero then .inl zero else r
  | l, .inl b => if b == zero then .inl zero else l
  | .inr N₀, .inr N₁ => .inr (comb N₀ N₁)

private def evalSum {n : ℕ} : Bool ⊕ MonotoneSwitchingNetwork n → BitString n → Bool
  | .inl b, _ => b
  | .inr N, x => N.evalUndir x

private def sizeSum {n : ℕ} : Bool ⊕ MonotoneSwitchingNetwork n → ℕ
  | .inl _ => 0
  | .inr N => N.size

private theorem combineAux_inl_spec {n : ℕ} (zero b : Bool) (op : Bool → Bool → Bool)
    (hzl : ∀ c, op zero c = zero) (hol : ∀ c, op (!zero) c = c)
    {r : Bool ⊕ MonotoneSwitchingNetwork n} {f₀ f₁ : BitString n → Bool} {k₀ k₁ : ℕ}
    (hl : ∀ x, b = f₀ x) (hr : (∀ x, evalSum r x = f₁ x) ∧ sizeSum r ≤ 2 * k₁) :
    (∀ x, evalSum (if b == zero then .inl zero else r) x = op (f₀ x) (f₁ x)) ∧
    sizeSum (if b == zero then .inl zero else r) ≤ 2 * (k₀ + k₁) := by
  by_cases h0 : b = zero
  · subst h0
    exact ⟨fun x => by simp [evalSum, ← hl x, hzl], by simp [sizeSum]⟩
  · have h1 : b = !zero := by cases b <;> cases zero <;> simp_all
    subst h1
    refine ⟨fun x => by simp [hr.1 x, ← hl x, hol], ?_⟩
    simp only [beq_iff_eq, Bool.not_eq_self, ↓reduceIte]
    exact hr.2.trans (by omega)

private theorem combineAux_spec {n : ℕ} (zero : Bool) (op : Bool → Bool → Bool)
    (comb : MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n)
    (hzl : ∀ b, op zero b = zero) (hzr : ∀ b, op b zero = zero)
    (hol : ∀ b, op (!zero) b = b) (hor : ∀ b, op b (!zero) = b)
    (heval : ∀ N₀ N₁ x, (comb N₀ N₁).evalUndir x = op (N₀.evalUndir x) (N₁.evalUndir x))
    (hsize : ∀ N₀ N₁, (comb N₀ N₁).size = N₀.size + N₁.size)
    {l r : Bool ⊕ MonotoneSwitchingNetwork n} {f₀ f₁ : BitString n → Bool} {k₀ k₁ : ℕ}
    (hl : (∀ x, evalSum l x = f₀ x) ∧ sizeSum l ≤ 2 * k₀)
    (hr : (∀ x, evalSum r x = f₁ x) ∧ sizeSum r ≤ 2 * k₁) :
    (∀ x, evalSum (combineAux zero comb l r) x = op (f₀ x) (f₁ x)) ∧
    sizeSum (combineAux zero comb l r) ≤ 2 * (k₀ + k₁) := by
  cases l with
  | inl b₀ => exact combineAux_inl_spec zero b₀ op hzl hol hl.1 hr
  | inr N₀ =>
    cases r with
    | inl b₁ =>
      simpa only [combineAux, add_comm k₁ k₀] using
        combineAux_inl_spec zero b₁ (fun x y => op y x) hzr hor (r := .inr N₀) (k₀ := k₁) hr.1 hl
    | inr N₁ =>
      refine ⟨fun x => by simp [combineAux, evalSum, heval, ← hl.1 x, ← hr.1 x], ?_⟩
      simp only [combineAux, sizeSum, hsize] at hl hr ⊢
      omega

/-- Constant-eliminating translation of a monotone formula into a Boolean constant or an
undirected monotone switching network with at most `2 * leafSize` vertices. -/
@[expose] def ofFormulaAux {n : ℕ} :
    Formula Monotone.signature n → Bool ⊕ MonotoneSwitchingNetwork n
  | .input i => .inr (input n i)
  | .gate (.const b) _ => .inl b
  | .gate .and args => combineAux false series (ofFormulaAux (args 0)) (ofFormulaAux (args 1))
  | .gate .or args => combineAux true parallel (ofFormulaAux (args 0)) (ofFormulaAux (args 1))

private theorem ofFormulaAux_spec {n : ℕ} (F : Formula Monotone.signature n) :
    (∀ x, evalSum (ofFormulaAux F) x = F.eval Monotone.interpretation x) ∧
    sizeSum (ofFormulaAux F) ≤ 2 * F.leafSize := by
  induction F with
  | input i =>
    exact ⟨fun x => by simp [ofFormulaAux, evalSum], by simp [ofFormulaAux, sizeSum, input]⟩
  | gate op args ih =>
    cases op with
    | const b => exact ⟨fun x => by simp [ofFormulaAux, evalSum], by simp [ofFormulaAux, sizeSum]⟩
    | and =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two] using
        combineAux_spec false (· && ·) series (fun _ => rfl) Bool.and_false (fun _ => rfl)
          Bool.and_true evalUndir_series (fun _ _ => rfl) (ih 0) (ih 1)
    | or =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two] using
        combineAux_spec true (· || ·) parallel (fun _ => rfl) Bool.or_true (fun _ => rfl)
          Bool.or_false evalUndir_parallel (fun _ _ => rfl) (ih 0) (ih 1)

/-- Undirected monotone switching network simulating a monotone formula `F` with vertex count
at most `2 * F.leafSize + 2`. -/
@[expose] def ofFormula {n : ℕ} (F : Formula Monotone.signature n) :
    MonotoneSwitchingNetwork n :=
  match ofFormulaAux F with
  | .inl b => const n b
  | .inr N => N

/-- Undirected evaluation of `ofFormula F` equals the Boolean evaluation of `F`. -/
theorem evalUndir_ofFormula {n : ℕ} (F : Formula Monotone.signature n) (x : BitString n) :
    (ofFormula F).evalUndir x = F.eval Monotone.interpretation x := by
  have h := (ofFormulaAux_spec F).1 x
  dsimp only [ofFormula]
  cases hf : ofFormulaAux F <;> simpa [hf, evalSum] using h

/-- `ofFormula F` uses at most `2 * F.leafSize + 2` vertices. -/
theorem size_ofFormula_le_leafSize {n : ℕ} (F : Formula Monotone.signature n) :
    (ofFormula F).size ≤ 2 * F.leafSize + 2 := by
  have h := (ofFormulaAux_spec F).2
  dsimp only [ofFormula]
  cases hf : ofFormulaAux F with
  | inl b => simp
  | inr N =>
    simp only [hf, sizeSum] at h
    dsimp only
    omega

end MonotoneSwitchingNetwork

/-- Every language in non-uniform `mNC¹` (`MonotoneNC 1`) lies in `MonotoneL` (`mL`). -/
theorem MonotoneNC_one_subset_MonotoneL : MonotoneNC 1 ⊆ MonotoneL := by
  intro L hL
  obtain ⟨c, _, _, hC⟩ := Boolean.PolylogDepth.mem_iff.1 hL
  refine ⟨fun n => 2 * (2 ^ c * (n + 1) ^ c) + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, -⟩ := hC n
  let F := C.toFormula 0
  refine ⟨MonotoneSwitchingNetwork.ofFormula F, fun x =>
      (MonotoneSwitchingNetwork.evalUndir_ofFormula F x).trans (hCc.toFormula 0 x), ?_⟩
  have hFsize : F.size < 2 ^ C.depth :=
    Circuit.size_toFormula_lt C 0 (program_fanInAtMost_two C.program) le_rfl
  have hFleaf : F.leafSize ≤ F.size + 1 := by
    simpa using Formula.leafSize_le (r := 2) (fun op => by cases op <;> simp) F
  have h2 : 2 ^ Nat.log 2 n ≤ n + 1 := by
    cases n with
    | zero => decide
    | succ k => exact (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)).trans (Nat.le_succ _)
  have hpow_le : 2 ^ C.depth ≤ 2 ^ c * (n + 1) ^ c :=
    calc 2 ^ C.depth ≤ 2 ^ (c * (Nat.log 2 n + 1)) :=
          Nat.pow_le_pow_right (by omega) (by simpa using hCd)
      _ = (2 * 2 ^ Nat.log 2 n) ^ c := by rw [mul_comm, pow_mul, pow_succ']
      _ ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
      _ = 2 ^ c * (n + 1) ^ c := mul_pow 2 (n + 1) c
  have := MonotoneSwitchingNetwork.size_ofFormula_le_leafSize F
  dsimp only
  omega

private def monConst (n : ℕ) (b : Bool) : Circuit Monotone.signature n 1 :=
  Circuit.oneGate (Monotone.Op.const b) Fin.elim0

private def monOrGate : Circuit Monotone.signature 2 1 :=
  Circuit.oneGate Monotone.Op.or id

private def monOrList {m : ℕ} (L : List (Circuit Monotone.signature m 1)) :
    Circuit Monotone.signature m 1 :=
  Circuit.balanced monOrGate (monConst m false) L

private theorem eval_monOrList {m : ℕ} (L : List (Circuit Monotone.signature m 1))
    (x : BitString m) :
    (monOrList L).eval Monotone.interpretation x 0 = true ↔
      ∃ C ∈ L, C.eval Monotone.interpretation x 0 = true := by
  have h0 := congrFun
    (Circuit.eval_balanced Monotone.interpretation monOrGate (monConst m false) L x) 0
  have hhom := List.balancedFold_hom (fun f : Fin 1 → Bool => f 0)
    (op := fun a c => monOrGate.eval Monotone.interpretation (Fin.append a c))
    (op' := Bool.or)
    (e := (monConst m false).eval Monotone.interpretation x)
    (f := fun C : Circuit Monotone.signature m 1 => C.eval Monotone.interpretation x)
    (fun a c => by
      simp only [monOrGate, Circuit.eval_oneGate, Monotone.interpretation_or, id_eq]
      change (Fin.append a c (Fin.castAdd 1 0) || Fin.append a c (Fin.natAdd 1 0)) = (a 0 || c 0)
      rw [Fin.append_left, Fin.append_right])
    L
  rw [monOrList, h0, hhom, List.balancedFold_eq_foldr]
  clear h0 hhom
  induction L with
  | nil => simp [monConst, Circuit.eval_oneGate]
  | cons C rest ih => simp [ih]

private theorem size_monOrList_map_le {α : Type*} {m c : ℕ} (l : List α)
    (f : α → Circuit Monotone.signature m 1) (hf : ∀ a ∈ l, (f a).size ≤ c) :
    (monOrList (l.map f)).size ≤ l.length * (c + 1) + 1 := by
  have hsum : ((l.map f).map Circuit.size).sum ≤ l.length * c := by
    induction l with
    | nil => simp
    | cons a rest ih =>
      have ha := hf a List.mem_cons_self
      have hrest := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hbal := Circuit.size_balanced_le monOrGate (monConst m false) (l.map f)
  change (monOrList (l.map f)).size ≤ 1 + ((l.map f).map Circuit.size).sum +
    (l.map f).length * 1 at hbal
  rw [List.length_map] at hbal
  rw [Nat.mul_add, mul_one]
  omega

private def boolMatSquare (n : ℕ) : Circuit Monotone.signature (n * n) (n * n) :=
  Circuit.pi fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    monOrList ((List.finRange n).map fun w =>
      Circuit.oneGate (σ := Monotone.signature) Monotone.Op.and
        ![finProdFinEquiv (u, w), finProdFinEquiv (w, v)])

private theorem eval_boolMatSquare {n : ℕ} (x : BitString (n * n)) (u v : Fin n) :
    (boolMatSquare n).eval Monotone.interpretation x (finProdFinEquiv (u, v)) = true ↔
      ∃ w : Fin n, x (finProdFinEquiv (u, w)) = true ∧ x (finProdFinEquiv (w, v)) = true := by
  simp only [boolMatSquare, Circuit.eval_pi, Equiv.symm_apply_apply, eval_monOrList,
    List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, Circuit.eval_oneGate,
    Monotone.interpretation_and, Bool.and_eq_true]
  rfl

private theorem eval_iterate_boolMatSquare {n : ℕ} (R : Fin n → Fin n → Prop)
    {init : BitString (n * n)} (t : ℕ)
    (hinit : ∀ u v, init (finProdFinEquiv (u, v)) = true ↔ u = v ∨ R u v)
    (u v : Fin n) :
    ((boolMatSquare n).iterate t).eval Monotone.interpretation init (finProdFinEquiv (u, v)) =
        true ↔
      reachIn R (2 ^ t) u v := by
  induction t generalizing u v with
  | zero =>
    rw [Circuit.eval_iterate, Function.iterate_zero_apply, pow_zero, hinit u v]
    simp [reachIn]
  | succ t ih =>
    rw [Circuit.iterate, Circuit.eval_comp, eval_boolMatSquare]
    simp_rw [ih, pow_succ', two_mul, reachIn_add]

private theorem size_boolMatSquare_le (n : ℕ) :
    (boolMatSquare n).size ≤ n * n * (2 * n + 1) := by
  rw [boolMatSquare, Circuit.size_pi]
  refine (Finset.sum_le_sum (g := fun _ => 2 * n + 1) fun e _ => ?_).trans_eq (by simp)
  simpa [List.length_finRange, mul_comm] using
    size_monOrList_map_le (c := 1) (List.finRange n) _ (fun _ _ => le_rfl)

private def initNetworkAdjCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    Circuit Monotone.signature n (N.size * N.size) :=
  Circuit.pi fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    if u = v ∨ (⟨u, v, none⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges then
      monConst n true
    else
      monOrList (((List.finRange n).filter fun i =>
        decide ((⟨u, v, some i⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges)).map
        fun i => Circuit.wiring Monotone.signature fun _ => i)

private theorem eval_initNetworkAdjCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n)
    (x : BitString n) (u v : Fin N.size) :
    (initNetworkAdjCircuit N).eval Monotone.interpretation x (finProdFinEquiv (u, v)) = true ↔
      (u = v ∨ N.dirAdj x u v) := by
  simp only [initNetworkAdjCircuit, Circuit.eval_pi, Equiv.symm_apply_apply]
  split_ifs with hconst
  · simp only [monConst, Circuit.eval_oneGate, Monotone.interpretation_const, true_iff]
    exact hconst.imp id fun hnone => ⟨⟨u, v, none⟩, hnone, rfl, rfl, rfl⟩
  · push Not at hconst
    rw [eval_monOrList]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      exists_exists_and_eq_and, Circuit.eval_wiring, Function.comp_apply]
    refine ⟨fun ⟨i, hi, hxi⟩ => Or.inr ⟨⟨u, v, some i⟩, hi, rfl, rfl, by simpa using hxi⟩, ?_⟩
    rintro (huv | ⟨⟨_, _, lab⟩, hemem, rfl, rfl, ha⟩)
    · exact absurd huv hconst.1
    · cases lab with
      | none => exact absurd hemem hconst.2
      | some i => exact ⟨i, hemem, by simpa using ha⟩

private theorem size_initNetworkAdjCircuit_le {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    (initNetworkAdjCircuit N).size ≤ N.size * N.size * (n + 1) := by
  rw [initNetworkAdjCircuit, Circuit.size_pi]
  refine (Finset.sum_le_sum (g := fun _ => n + 1) fun e _ => ?_).trans_eq (by simp)
  dsimp only
  split_ifs
  · exact Nat.le_add_left 1 n
  · let p : Fin n → Bool := fun i =>
      decide ((⟨(finProdFinEquiv.symm e).1, (finProdFinEquiv.symm e).2, some i⟩ :
        MonotoneSwitchingEdge N.size n) ∈ N.edges)
    have h := size_monOrList_map_le (c := 0) ((List.finRange n).filter p)
      (fun i => Circuit.wiring Monotone.signature fun _ => i) (fun _ _ => le_rfl)
    have hlen : ((List.finRange n).filter p).length ≤ n :=
      (List.length_filter_le p (List.finRange n)).trans (by simp)
    dsimp only [p] at h hlen
    omega

private def networkToCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    Circuit Monotone.signature n 1 :=
  (Circuit.wiring Monotone.signature fun _ => finProdFinEquiv (N.start, N.target)).comp
    (((boolMatSquare N.size).iterate (Nat.clog 2 N.size)).comp (initNetworkAdjCircuit N))

private theorem computes_networkToCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    (networkToCircuit N).Computes Monotone.interpretation (single N.evalDir) := by
  intro x
  funext j
  fin_cases j
  simp only [networkToCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, single]
  rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true,
    eval_iterate_boolMatSquare (N.dirAdj x) _ (eval_initNetworkAdjCircuit N x)]
  exact ⟨reachIn_imp_reflTransGen, fun h =>
    reachIn_mono (Nat.le_pow_clog (by decide) N.size) (reachIn_fin_iff_reflTransGen.2 h)⟩

/-- Every `MonotoneNL` language lies in `MonotonePPoly` (`mNL ⊆ mP/poly`). -/
theorem MonotoneNL_subset_MonotonePPoly : MonotoneNL ⊆ MonotonePPoly := by
  rintro L ⟨s, hs, hN⟩
  refine ⟨fun n => s n * s n * (n + 1) + s n * (s n * s n * (2 * s n + 1)), by fun_prop,
    fun n => ?_⟩
  obtain ⟨N, hNc, hNs⟩ := hN n
  refine ⟨networkToCircuit N, fun x => (computes_networkToCircuit N x).trans ?_, ?_⟩
  · funext j
    fin_cases j
    simp [single, hNc x]
  simp only [networkToCircuit, Circuit.size_comp, Circuit.size_iterate]
  have hw : (Circuit.wiring Monotone.signature fun _ : Fin 1 =>
      finProdFinEquiv (N.start, N.target)).size = 0 := rfl
  have hinit := size_initNetworkAdjCircuit_le N
  have hclog : Nat.clog 2 N.size ≤ N.size :=
    (Nat.clog_le_iff_le_pow (by decide)).2 Nat.lt_two_pow_self.le
  have hiter := Nat.mul_le_mul hclog (size_boolMatSquare_le N.size)
  have hmono1 : N.size * N.size * (n + 1) ≤ s n * s n * (n + 1) := by gcongr
  have hmono2 : N.size * (N.size * N.size * (2 * N.size + 1)) ≤
      s n * (s n * s n * (2 * s n + 1)) := by gcongr
  omega

end Cslib.Circuits.Monotone
