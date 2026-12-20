/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.TotalDegree

/-!
# Constant-degree collapse (`PC`/`PCR` degree `= 3`) on Tseitin-extended `E-LOP_n`

This module formalizes exact constant-degree `PCR` refutations for Tseitin-extended `E-LOP_n` over
every nontrivial commutative ring `R`:

* `ELOPExtVar`, `ELOPVar`, and `elopAxioms n R`: the degree-`≤ 3`, zero-`boolAxiom` Tseitin
  extension of `LOP_n` introducing prefix-product variables `z(i; k, a)` for `U_{k, a}`.
* `PC.elop_degree_ge_three`: proves `3 ≤ d` (even with all Boolean axioms appended) for every
  `n ≥ 3` over every nontrivial commutative ring `R`, via the no-source tournament `T_1`
  (`0 → 1 → 2 → 0` beating `3 → ⋯ → n - 1`).
* `PC.elop_exact_deg_three_and_cubic_lines`: constructs an explicit zero-`boolAxiom` `PCR`
  refutation of `elopAxioms n R` achieving **exact constant degree `3`**, line count strictly less
  than `5 * n ^ 3`, and monomial size at most `n ^ 4 + 30 * n ^ 3` for all `n ≥ 3`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic PC.BlockExclusion

/-- Extension variable `z(vertex; sizeParam, topVertex)` encoding `nomin_{U_{k, a}}(i)` in
Tseitin-extended `E-LOP_n`. -/
structure ELOPExtVar (n : ℕ) where
  /-- Vertex `i ∈ U_{k, a}` whose no-source product is named. -/
  vertex : Fin n
  /-- Subset size parameter `k ∈ {0, ..., n}`. -/
  sizeParam : Fin (n + 1)
  /-- Top vertex `a ∈ Fin n` in `U_{k, a} = {0, ..., k - 2} ∪ {a}`. -/
  topVertex : Fin n
  deriving DecidableEq

instance instFintypeELOPExtVar (n : ℕ) : Fintype (ELOPExtVar n) :=
  Fintype.ofEquiv (Fin n × Fin (n + 1) × Fin n)
    { toFun := fun ⟨v, k, a⟩ => ⟨v, k, a⟩
      invFun := fun z => (z.vertex, z.sizeParam, z.topVertex)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Combined variable type of `E-LOP_n`: edge literals `Literal (OrderedPair n)` plus extension
variables `ELOPExtVar n`. -/
abbrev ELOPVar (n : ℕ) := Literal (OrderedPair n) ⊕ ELOPExtVar n

section ELOPSystem

variable {n : ℕ} {R : Type*} [CommRing R]

private noncomputable def zv (i : Fin n) (k : Fin (n + 1)) (a : Fin n) :
    MvPolynomial (ELOPVar n) R :=
  X (Sum.inr ⟨i, k, a⟩)

private noncomputable def wAVar (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n)
    (_hx : x.val < k - 2) : MvPolynomial (ELOPVar n) R :=
  if h4 : k = 4 then embEx Sum.inl x ⟨1 - x.val, by omega⟩
  else zv x ⟨k - 2, by omega⟩ ⟨k - 3, by omega⟩

private noncomputable def wAVarLit (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n)
    (_hx : x.val < k - 2) : ELOPVar n :=
  if h4 : k = 4 then
    Sum.inl (lopEdgeLit x ⟨1 - x.val, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega))
  else
    Sum.inr ⟨x, ⟨k - 2, by omega⟩, ⟨k - 3, by omega⟩⟩

private theorem wAVar_eq_X (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) (hx : x.val < k - 2) :
    wAVar (R := R) x k hk4 hkn hx = X (wAVarLit x k hk4 hkn hx) := by
  unfold wAVar wAVarLit
  split_ifs with h4
  · rw [embEx_eq_X]
  · rfl

/-- Degree-`≤ 3`, zero-`boolAxiom` Tseitin extension `elopAxioms n R` of `LOP_n`:
1. Complementarity `t_{ij}` (deg 1) and 3-cycles `cyc_{abc}` (deg 3);
2. Base `k = 3` defining equations `z(i; 3, a) - nomin_{0,1,a}(i)` (deg 2);
3. Inductive `4 ≤ k ≤ n` defining equations (deg 2);
4. Top-level unit axioms `z(i; n, n - 1)` (deg 1). -/
noncomputable def elopAxioms (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (ELOPVar n) R) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => embT (R := R) Sum.inl i j) ++
  ((List.finRange n).flatMap fun a =>
    ((List.finRange n).filter (a < ·)).flatMap fun b =>
      ((List.finRange n).filter (b < ·)).flatMap fun c =>
        [embCyc (R := R) Sum.inl a b c, embCyc (R := R) Sum.inl a c b]) ++
  (if h3 : 3 ≤ n then
    let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
    let k3 : Fin (n + 1) := ⟨3, by omega⟩
    ((List.finRange n).filter fun a => decide (2 ≤ a.val)).flatMap fun a =>
      [zv z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a,
       zv z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a,
       zv a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1]
  else []) ++
  ((List.finRange (n + 1)).flatMap fun kf =>
    if hk : 4 ≤ kf.val then
      let k := kf.val; let u : Fin n := ⟨k - 2, by omega⟩
      let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
      ((List.finRange n).filter fun a => decide (k - 1 ≤ a.val)).flatMap fun a =>
        [zv u kf a - zv u km1 u * embEx Sum.inl u a,
         zv a kf a - zv a km1 a * embEx Sum.inl a u] ++
        (((List.finRange n).filter fun x : Fin n => decide (x.val < k - 2)).pmap
          (fun x hx =>
            let wx := wAVar (R := R) x k hk (by omega) hx
            [zv x km1 u - wx * embEx Sum.inl x u,
             zv x km1 a - wx * embEx Sum.inl x a,
             zv x kf a - zv x km1 u * embEx Sum.inl x a])
          (fun _ hx => by rw [List.mem_filter] at hx; exact of_decide_eq_true hx.2)).flatten
    else []) ++
  (if h1 : 1 ≤ n then
    (List.finRange n).map fun i => zv (R := R) i ⟨n, Nat.lt_succ_self n⟩ ⟨n - 1, by omega⟩
  else [])

private theorem totalDegree_le_three_of_mem_elopAxioms {p : MvPolynomial (ELOPVar n) R}
    (hp : p ∈ elopAxioms n R) : p.totalDegree ≤ 3 := by
  have hdeg2 {a b c : MvPolynomial (ELOPVar n) R}
      (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 1) :
      (a - b * c).totalDegree ≤ 3 := by total_degree
  have hzv (i : Fin n) (k : Fin (n + 1)) (a : Fin n) : (zv (R := R) i k a).totalDegree ≤ 1 :=
    totalDegree_X_le _
  have hwA (x : Fin n) (k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) (hx : x.val < k - 2) :
      (wAVar (R := R) x k hk4 hkn hx).totalDegree ≤ 1 :=
    wAVar_eq_X (R := R) x k hk4 hkn hx ▸ totalDegree_X_le _
  simp only [elopAxioms, List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h1
    obtain ⟨i, j, _, rfl⟩ := h1
    exact (totalDegree_embT_le Sum.inl i j).trans (by omega)
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    obtain ⟨a, b, _, c, _, rfl | rfl⟩ := h2 <;> exact totalDegree_embCyc_le Sum.inl _ _ _
  · split_ifs at h3 with hn3
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      obtain ⟨_, _, rfl | rfl | rfl⟩ := h3 <;>
        exact hdeg2 (hzv _ _ _) (totalDegree_embEx_le _ _ _) (totalDegree_embEx_le _ _ _)
    · cases h3
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
    obtain ⟨kf, hkf⟩ := h4
    split_ifs at hkf with hk4
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
        List.mem_pmap] at hkf
      obtain ⟨_, _, (rfl | rfl) | ⟨_, ⟨_, _, rfl⟩, hxc⟩⟩ := hkf
      · exact hdeg2 (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
      · exact hdeg2 (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with rfl | rfl | rfl
        · exact hdeg2 (hzv _ _ _) (hwA _ _ _ _ _) (totalDegree_embEx_le _ _ _)
        · exact hdeg2 (hzv _ _ _) (hwA _ _ _ _ _) (totalDegree_embEx_le _ _ _)
        · exact hdeg2 (hzv _ _ _) (hzv _ _ _) (totalDegree_embEx_le _ _ _)
    · cases hkf
  · split_ifs at h5 with hn1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h5
      exact (hzv _ _ _).trans (by omega)
    · cases h5

/-! ### 1. Degree Lower Bound `≥ 3` via No-Source Tournament `T_1` -/

private def evalT1Edge (i j : Fin n) : Bool :=
  if i.val < 3 ∧ j.val < 3 then decide ((j.val + 3 - i.val) % 3 = 1)
  else if i.val < 3 then true
  else if j.val < 3 then false
  else decide (i.val < j.val)

private theorem evalT1Edge_anti {i j : Fin n} (hij : i ≠ j) :
    evalT1Edge i j = ! evalT1Edge j i := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  unfold evalT1Edge
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp only [hi, hj, and_self, ↓reduceIte]
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases ‹i.val = 0 ∨ _› with h1 | h1 | h1 <;> rcases ‹j.val = 0 ∨ _› with h2 | h2 | h2 <;>
      simp [h1, h2] at hne ⊢
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, and_self, ↓reduceIte]
    by_cases hlt : i.val < j.val
    · simp [hlt, show ¬ j.val < i.val by omega]
    · simp [hlt, show j.val < i.val by omega]

private def evalT1Assign (n : ℕ) (R : Type*) [CommRing R] : ELOPVar n → R
  | Sum.inl l => Literal.toPolyAssignment R (fun e : OrderedPair n => evalT1Edge e.lo e.hi) l
  | Sum.inr z =>
      ∏ j ∈ (lopPrefixSet n z.sizeParam.val z.topVertex).erase z.vertex,
        if evalT1Edge z.vertex j then (1 : R) else 0

private theorem evalT1_embEx {i j : Fin n} (hij : i ≠ j) :
    MvPolynomial.eval (evalT1Assign n R) (embEx (R := R) Sum.inl i j) =
      if evalT1Edge i j then 1 else 0 := by
  rw [embEx_eq_X Sum.inl hij, eval_X, evalT1Assign]
  by_cases hlt : i < j
  · simp only [lopEdgeLit, hlt, ↓reduceDIte, Literal.toPolyAssignment_pos]
    cases evalT1Edge i j <;> simp
  · simp only [lopEdgeLit, hlt, ↓reduceDIte]
    rw [Literal.toPolyAssignment_neg_eq_one_sub, evalT1Edge_anti hij]
    dsimp only; cases evalT1Edge j i <;> simp

private theorem evalT1_isBool (v : ELOPVar n) :
    evalT1Assign n R v = 0 ∨ evalT1Assign n R v = 1 := by
  cases v with
  | inl l =>
    dsimp only [evalT1Assign]; rcases l with ⟨e, b⟩
    cases b <;> cases h : evalT1Edge e.lo e.hi <;> simp [Literal.toPolyAssignment, h]
  | inr z =>
    dsimp only [evalT1Assign]
    induction ((lopPrefixSet n z.sizeParam.val z.topVertex).erase z.vertex) using
      Finset.induction_on with
    | empty => right; simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      cases evalT1Edge z.vertex j
      · left; simp
      · simpa using ih

private theorem totalDegree_embCyc_inl_eq_three [Nontrivial R] {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) (Sum.inl : Literal (OrderedPair n) → ELOPVar n) a b c).totalDegree = 3 := by
  have hnd := lopCycClause_vars_nodup hab hbc hca
  have hfst : ∀ {x y : Fin n} (h : x ≠ y), (lopEdgeLit x y h).1 = (lopEdgeLit y x h.symm).1 :=
    fun h => by rw [← lopEdgeLit_negate h]; rfl
  simp only [lopCycClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  have h12 : lopEdgeLit a b hab ≠ lopEdgeLit b c hbc := fun h =>
    hnd.1.1 (((hfst hab).symm.trans (congrArg Prod.fst h)).trans (hfst hbc))
  have h13 : lopEdgeLit a b hab ≠ lopEdgeLit c a hca := fun h =>
    hnd.1.2 (((hfst hab).symm.trans (congrArg Prod.fst h)).trans (hfst hca))
  have h23 : lopEdgeLit b c hbc ≠ lopEdgeLit c a hca := fun h =>
    hnd.2 (((hfst hbc).symm.trans (congrArg Prod.fst h)).trans (hfst hca))
  have heq : embCyc (R := R) (Sum.inl : Literal (OrderedPair n) → ELOPVar n) a b c =
      ∏ w ∈ ({Sum.inl (lopEdgeLit a b hab), Sum.inl (lopEdgeLit b c hbc),
        Sum.inl (lopEdgeLit c a hca)} : Finset (ELOPVar n)), X w := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair (by simp [h23]),
      embCyc, embEx_eq_X _ hab, embEx_eq_X _ hbc, embEx_eq_X _ hca, mul_assoc]
  rw [heq, totalDegree_finsetProd_X_eq_card, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair (by simp [h23])]

/-- Helper: product-insertion cancellation for `evalT1Assign` on `U₁ = insert y U₂`. -/
private theorem evalT1_elop_insert_eq_zero {U₁ U₂ : Finset (Fin n)} {x y : Fin n}
    (hxy : x ≠ y) (hyU₂ : y ∉ U₂) (hU : U₁ = insert y U₂) :
    (∏ j ∈ U₁.erase x, if evalT1Edge x j then (1 : R) else 0) -
      (∏ j ∈ U₂.erase x, if evalT1Edge x j then (1 : R) else 0) *
        (if evalT1Edge x y then (1 : R) else 0) = 0 := by
  rw [hU, Finset.erase_insert_of_ne hxy.symm,
    Finset.prod_insert (fun h => hyU₂ (Finset.mem_of_mem_erase h)), mul_comm, sub_self]

/-- Helper: inductive `k ≥ 4` axioms of `elopAxioms n R` vanish under `evalT1Assign`. -/
private theorem evalT1_elop_inductive_eq_zero {p : MvPolynomial (ELOPVar n) R}
    (h4 : p ∈ (List.finRange (n + 1)).flatMap fun kf =>
      if hk : 4 ≤ kf.val then
        let k := kf.val; let u : Fin n := ⟨k - 2, by omega⟩
        let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
        ((List.finRange n).filter fun a => decide (k - 1 ≤ a.val)).flatMap fun a =>
          [zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a,
           zv a kf a - zv a km1 a * embEx Sum.inl a u] ++
          (((List.finRange n).filter fun x : Fin n => decide (x.val < k - 2)).pmap
            (fun x hx =>
              let wx := wAVar (R := R) x k hk (by omega) hx
              [zv x km1 u - wx * embEx Sum.inl x u,
               zv x km1 a - wx * embEx Sum.inl x a,
               zv x kf a - zv x km1 u * embEx Sum.inl x a])
            (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)).flatten
      else []) :
    MvPolynomial.eval (evalT1Assign n R) p = 0 := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
  obtain ⟨kf, hkf⟩ := h4
  split_ifs at hkf with hk4
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_pmap] at hkf
    set k := kf.val
    let u : Fin n := ⟨k - 2, by omega⟩
    obtain ⟨a, hak, hcase⟩ := hkf
    obtain ⟨hua, huA, haA, hWu, hWa, hU, _⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl hak
    have hUk : lopPrefixSet n k a = insert a (lopPrefixSet n (k - 1) u) := hU.trans (by rw [hWu])
    have hUk' : lopPrefixSet n k a = insert u (lopPrefixSet n (k - 1) a) :=
      hU.trans (by rw [hWa, Finset.insert_comm])
    have ha_not : a ∉ lopPrefixSet n (k - 1) u := by simp [hWu, hua.symm, haA]
    have hu_not : u ∉ lopPrefixSet n (k - 1) a := by simp [hWa, hua, huA]
    rcases hcase with (rfl | rfl) | ⟨_, ⟨x, hx, rfl⟩, hxc⟩
    · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]
      rw [evalT1_embEx hua]
      exact evalT1_elop_insert_eq_zero hua ha_not hUk
    · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]
      rw [evalT1_embEx hua.symm]
      exact evalT1_elop_insert_eq_zero hua.symm hu_not hUk'
    · have hxu : x ≠ u := Fin.ne_of_val_ne (by dsimp only [u]; omega)
      have hxa : x ≠ a := Fin.ne_of_val_ne (by omega)
      have hwA_eval : MvPolynomial.eval (evalT1Assign n R)
          (wAVar (R := R) x k hk4 (by omega) hx) =
          ∏ j ∈ (lopPrefixA n k).erase x, if evalT1Edge x j then (1 : R) else 0 := by
        unfold wAVar
        split_ifs with h4'
        · rw [evalT1_embEx (Fin.ne_of_val_ne (by dsimp only; omega)),
            show (lopPrefixA n k).erase x = {⟨1 - x.val, by omega⟩} from Finset.ext fun j => by
              simp only [lopPrefixA, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton, Fin.ext_iff]
              omega,
            Finset.prod_singleton]
        · simp only [zv, eval_X, evalT1Assign]
          congr 2
          exact Finset.ext fun j => by
            simp only [mem_lopPrefixSet, lopPrefixA, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff]
            omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | rfl | rfl
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]
        rw [hwA_eval, evalT1_embEx hxu]
        exact evalT1_elop_insert_eq_zero hxu huA hWu
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]
        rw [hwA_eval, evalT1_embEx hxa]
        exact evalT1_elop_insert_eq_zero hxa haA hWa
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign]
        rw [evalT1_embEx hxa]
        exact evalT1_elop_insert_eq_zero hxa ha_not hUk
  · cases hkf

/-- **`E-LOP_n` degree lower bound (`3 ≤ d`):** for all `n ≥ 3` and every nontrivial commutative
ring `R`, every `PCR` refutation of `elopAxioms n R ++ boolAxioms (ELOPVar n) R` has degree at
least `3`. -/
theorem PC.elop_degree_ge_three
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 3 ≤ n)
    (h : PC.RefutableInDegree (elopAxioms n R ++ boolAxioms (ELOPVar n) R) d) :
    3 ≤ d := by
  by_contra hlt
  push Not at hlt
  refine PC.not_refutableInDegree_of_eval_zero (evalT1Assign n R) (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfE | hfB
  · simp only [elopAxioms, List.mem_append] at hfE
    rcases hfE with (((h1 | h2) | h3) | h4) | h5
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at h1
      obtain ⟨i, j, hij, rfl⟩ := h1
      simp only [embT, map_sub, map_add, map_one, evalT1_embEx hij.ne, evalT1_embEx hij.ne',
        evalT1Edge_anti hij.ne]
      cases evalT1Edge j i <;> simp
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h2
      obtain ⟨a, b, hab, c, hbc, rfl | rfl⟩ := h2
      · have := totalDegree_embCyc_inl_eq_three (R := R) hab.ne hbc.ne (hab.trans hbc).ne'; omega
      · have := totalDegree_embCyc_inl_eq_three (R := R) (hab.trans hbc).ne hbc.ne' hab.ne'; omega
    · simp only [hn, ↓reduceDIte, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h3
      obtain ⟨a, ha2, hcase⟩ := h3
      let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
      obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
      change z0 ≠ z1 at h01; change z0 ≠ a at h0a; change z1 ≠ a at h1a
      have hU3 : lopPrefixSet n 3 a = {z0, z1, a} := lopPrefixSet_three hn a
      rcases hcase with rfl | rfl | rfl
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h01, evalT1_embEx h0a, Finset.erase_insert (by simp [h01, h0a]),
          Finset.prod_pair h1a, sub_self]
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h01.symm, evalT1_embEx h1a, erase_triple_mid h01 h1a,
          Finset.prod_pair h0a, sub_self]
      · simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hU3]
        rw [evalT1_embEx h0a.symm, evalT1_embEx h1a.symm, erase_triple_last h0a h1a,
          Finset.prod_pair h01, sub_self]
    · exact evalT1_elop_inductive_eq_zero h4
    · simp only [show 1 ≤ n by omega, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at h5
      obtain ⟨i, hi⟩ := h5
      rw [← hi]
      simp only [zv, eval_X, evalT1Assign]
      have hUn : lopPrefixSet n n ⟨n - 1, by omega⟩ = Finset.univ := by
        ext j
        simp only [mem_lopPrefixSet, Finset.mem_univ, iff_true, Fin.ext_iff]
        omega
      rw [hUn]
      let w : Fin n :=
        if i.val = 0 then ⟨2, by omega⟩
        else if i.val = 2 then ⟨1, by omega⟩
        else ⟨0, by omega⟩
      have hwi : w ≠ i := Fin.ne_of_val_ne <| by
        dsimp only [w]
        split_ifs <;> dsimp only <;> omega
      have hwf : evalT1Edge i w = false := by
        by_cases h3 : i.val < 3
        · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h | h | h <;> simp [w, evalT1Edge, h]
        · simp [w, evalT1Edge, h3, show i.val ≠ 0 by omega, show i.val ≠ 2 by omega]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwi, Finset.mem_univ _⟩) (by simp [hwf])
  · obtain ⟨v, rfl⟩ := mem_boolAxioms.mp hfB
    rcases evalT1_isBool (R := R) v with h0 | h0 <;> simp [boolAxiom, h0]

/-! ### 2. Exact Degree `= 3`, Cubic Line Count `< 5 * n ^ 3`, & Size `≤ n ^ 4 + 30 * n ^ 3` -/

private noncomputable def Lpoly (k : Fin (n + 1)) (a : Fin n) : MvPolynomial (ELOPVar n) R :=
  1 - ∑ i ∈ lopPrefixSet n k.val a, zv i k a

private theorem card_support_Lpoly_le {k : Fin (n + 1)} {a : Fin n} (hk : 1 ≤ k.val)
    (ha : k.val - 1 ≤ a.val) :
    (Lpoly (R := R) k a).support.card ≤ k.val + 1 := by
  refine (card_support_sub_le (1 : MvPolynomial _ R) _).trans ?_
  have h1 := card_support_one_le_one (W := ELOPVar n) (R := R)
  have h3 : (∑ i ∈ lopPrefixSet n k.val a, zv (R := R) i k a).support.card ≤ k.val :=
    (card_support_finsetSum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ => card_support_X_le_one _).trans <| by
        simp [card_lopPrefixSet hk ha]
  omega

private theorem totalDegree_Lpoly_le (k : Fin (n + 1)) (a : Fin n) :
    (Lpoly (R := R) k a).totalDegree ≤ 1 := by
  have : (∑ i ∈ lopPrefixSet n k.val a, zv (R := R) i k a).totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => totalDegree_X_le _)
  total_degree [Lpoly]

private theorem embT_inl_mem_elop {i j : Fin n} (hij : i ≠ j) :
    embT (R := R) Sum.inl i j ∈ elopAxioms n R := by
  have hlt_mem : ∀ {p q : Fin n}, p < q → embT (R := R) Sum.inl p q ∈ elopAxioms n R := by
    intro p q hpq
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, q, hpq, rfl⟩)))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_mem hlt
  · rw [embT_comm]; exact hlt_mem hlt

private theorem embCyc_inl_mem_elop {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) Sum.inl a b c ∈ elopAxioms n R :=
  embCyc_mem_of_ord Sum.inl (fun hpq hqr => by
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inl rfl⟩))),
           Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inr rfl⟩)))⟩) hab hbc hca

private theorem card_support_elopAx2_le (p₁ p₂ p₃ : ELOPVar n) :
    (X p₁ - X p₂ * X p₃ : MvPolynomial (ELOPVar n) R).support.card ≤ 2 :=
  (card_support_sub_le _ _).trans
    (Nat.add_le_add (card_support_X_le_one p₁)
      ((card_support_X_mul_le p₂ (X p₃)).trans (card_support_X_le_one p₃)))

private noncomputable def stateL (kf km1 : Fin (n + 1)) (u v : Fin n)
    (done rem : List (Fin n)) : MvPolynomial (ELOPVar n) R :=
  1 - zv u kf v - zv v kf v - (done.map fun x => zv x kf v).sum -
    (rem.map fun x => embEx Sum.inl u v * zv x km1 u + embEx Sum.inl v u * zv x km1 v).sum

private theorem card_support_embEx_mul_zv_add_le {u v x : Fin n} (huv : u ≠ v)
    (km1 : Fin (n + 1)) :
    (embEx (R := R) Sum.inl u v * zv x km1 u +
      embEx Sum.inl v u * zv x km1 v).support.card ≤ 2 := by
  have h1 : ∀ (p q a' : Fin n), p ≠ q →
      (embEx (R := R) Sum.inl p q * zv x km1 a').support.card ≤ 1 := fun p q a' hpq => by
    rw [embEx_eq_X Sum.inl hpq]; exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  exact (card_support_add_le _ _).trans (Nat.add_le_add (h1 u v u huv) (h1 v u v huv.symm))

private theorem elop_ind_axioms_mem {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    (zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a ∈ elopAxioms n R) ∧
    (zv (R := R) a kf a - zv a km1 a * embEx Sum.inl a u ∈ elopAxioms n R) ∧
    (∀ (x : Fin n) (hx : x.val < k - 2),
      (zv (R := R) x km1 u - wAVar x k hk4 hkn hx * embEx Sum.inl x u ∈ elopAxioms n R) ∧
      (zv (R := R) x km1 a - wAVar x k hk4 hkn hx * embEx Sum.inl x a ∈ elopAxioms n R) ∧
      (zv (R := R) x kf a - zv x km1 u * embEx Sum.inl x a ∈ elopAxioms n R)) := by
  intro kf km1 u
  have hmemA : ∀ p, (p = zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a ∨
      p = zv a kf a - zv a km1 a * embEx Sum.inl a u ∨
      ∃ x : Fin n, ∃ hx : x.val < k - 2, p ∈
        [zv x km1 u - wAVar x k hk4 hkn hx * embEx Sum.inl x u,
         zv x km1 a - wAVar x k hk4 hkn hx * embEx Sum.inl x a,
         zv x kf a - zv x km1 u * embEx Sum.inl x a]) → p ∈ elopAxioms n R := by
    intro p hp
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    refine Or.inl (Or.inr ⟨kf, ?_⟩)
    simp only [show 4 ≤ kf.val from hk4, ↓reduceDIte, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatten, List.mem_pmap]
    rcases hp with rfl | rfl | ⟨x, hx, hxq⟩
    · exact ⟨a, ha, Or.inl (Or.inl rfl)⟩
    · exact ⟨a, ha, Or.inl (Or.inr rfl)⟩
    · exact ⟨a, ha, Or.inr ⟨_, ⟨x, hx, rfl⟩, hxq⟩⟩
  refine ⟨hmemA _ (Or.inl rfl), hmemA _ (Or.inr (Or.inl rfl)), fun x hx =>
    ⟨hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩)),
     hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩)),
     hmemA _ (Or.inr (Or.inr ⟨x, hx, by simp⟩))⟩⟩

/-- Support size `≤ 2` and total degree `≤ 2` for an `E-LOP` defining axiom
`X p₁ - X p₂ * embEx`. -/
private theorem card_and_deg_sub_mul_embEx {i j : Fin n} (hij : i ≠ j) (p₁ p₂ : ELOPVar n) :
    (X p₁ - X p₂ * embEx (R := R) Sum.inl i j).support.card ≤ 2 ∧
    (X p₁ - X p₂ * embEx (R := R) Sum.inl i j).totalDegree ≤ 2 := by
  rw [embEx_eq_X Sum.inl hij]
  exact ⟨card_support_elopAx2_le _ _ _, by total_degree⟩

/-- Download an axiom `ax ∈ elopAxioms n R` with support `≤ 2` and subtract it from `g ∈ ls` in 2
lines and degree `≤ 3`. -/
private theorem subAx_elop {ls₀ ls : List (MvPolynomial (ELOPVar n) R)} {len sz c : ℕ}
    (h : PCExt (elopAxioms n R) ls₀ ls len sz 3) {g ax : MvPolynomial (ELOPVar n) R}
    (hg : g ∈ ls) (hax : ax ∈ elopAxioms n R) (cax : ax.support.card ≤ 2)
    (csub : (g - ax).support.card ≤ c) (dg : g.totalDegree ≤ 3) :
    PCExt (elopAxioms n R) ls₀ ((g - ax) :: ax :: ls) (len + 2) (sz + (2 + c)) 3 := by
  have dax := totalDegree_le_three_of_mem_elopAxioms hax
  simpa only [Nat.add_assoc] using (h.mem hax cax dax).sub (List.mem_cons_of_mem _ hg)
    List.mem_cons_self csub (by total_degree)

/-- Helper: 9-line setup deriving `stateL kf km1 u a [] A.toList` in `extend_Lpoly_step`. -/
private theorem extend_Lpoly_setup {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)} (hls : PC.IsProof (elopAxioms n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls)
    (hLu : Lpoly (R := R) ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ ∈ ls)
    (hLv : Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩
    let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 2
    ∃ ls₁, ls ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
      stateL (R := R) kf km1 u a [] A.toList ∈ ls₁ ∧
      ls₁.length = ls.length + 9 ∧
      PC.size ls₁ ≤ PC.size ls + (9 * k + 25) ∧
      PC.degree ls₁ ≤ max (PC.degree ls) 3 := by
  intro kf km1 u A
  obtain ⟨huv, huA, hvA, hWu, hWv, _, _⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  obtain ⟨hax_u_mem, hax_v_mem, _⟩ := elop_ind_axioms_mem (R := R) hk4 hkn ha
  let l4 := (-embT (R := R) Sum.inl u a + embEx Sum.inl u a * Lpoly km1 u) +
    embEx Sum.inl a u * Lpoly km1 a
  let axu := zv (R := R) u kf a - zv u km1 u * embEx Sum.inl u a
  let axv := zv (R := R) a kf a - zv a km1 a * embEx Sum.inl a u
  have hLu_c : (Lpoly (R := R) km1 u).support.card ≤ k :=
    (card_support_Lpoly_le (by dsimp only [km1]; omega) (by dsimp only [km1, u]; omega)).trans
      (by dsimp only [km1]; omega)
  have hLv_c : (Lpoly (R := R) km1 a).support.card ≤ k :=
    (card_support_Lpoly_le (by dsimp only [km1]; omega) (by dsimp only [km1]; omega)).trans
      (by dsimp only [km1]; omega)
  have cl4 : l4.support.card ≤ 2 * k + 3 :=
    ((card_support_add_le _ _).trans <| Nat.add_le_add
      ((card_support_add_le _ _).trans <| Nat.add_le_add
        (support_neg (p := embT (W := ELOPVar n) (R := R) Sum.inl u a) ▸
          card_support_embT_le Sum.inl u a)
        (card_support_embEx_mul_le Sum.inl huv hLu_c))
      (card_support_embEx_mul_le Sum.inl huv.symm hLv_c)).trans (by omega)
  have caxu : axu.support.card ≤ 2 := (card_and_deg_sub_mul_embEx (R := R) huv _ _).1
  have caxv : axv.support.card ≤ 2 := (card_and_deg_sub_mul_embEx (R := R) huv.symm _ _).1
  have dl4 : l4.totalDegree ≤ 3 := by
    have := totalDegree_embT_le (W := ELOPVar n) (R := R) Sum.inl u a
    have := totalDegree_embEx_mul_le Sum.inl huv (totalDegree_Lpoly_le (R := R) km1 u)
    have := totalDegree_embEx_mul_le Sum.inl huv.symm (totalDegree_Lpoly_le (R := R) km1 a)
    total_degree
  have cl5 : (l4 - axu).support.card ≤ 2 * k + 5 := (card_support_sub_le l4 axu).trans (by omega)
  have dl5 : (l4 - axu).totalDegree ≤ 3 := by
    have := totalDegree_le_three_of_mem_elopAxioms hax_u_mem
    total_degree
  have e := subAx_elop
    (subAx_elop
      ((PCExt.refl hls 3).combineEmbT Sum.inl huv (ht u a huv) hLu hLv hLu_c hLv_c
        ((Nat.add_le_add_right (totalDegree_Lpoly_le (R := R) km1 u) 1).trans (by omega))
        ((Nat.add_le_add_right (totalDegree_Lpoly_le (R := R) km1 a) 1).trans (by omega))
        (by omega))
      List.mem_cons_self hax_u_mem caxu cl5 dl4)
    List.mem_cons_self hax_v_mem caxv (c := 2 * k + 7)
      ((card_support_sub_le (l4 - axu) axv).trans (by omega)) dl5
  have hl6_eq : l4 - axu - axv = stateL kf km1 u a [] A.toList := by
    dsimp only [l4, axu, axv, Lpoly, embT, stateL]
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset,
      show lopPrefixSet n km1.val u = insert u A from hWu,
      show lopPrefixSet n km1.val a = insert a A from hWv,
      Finset.sum_insert huA, Finset.sum_insert hvA]
    simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  obtain ⟨ls₁, hsub, hpf, hmem, hlen, hsz, hdeg⟩ := e.toExists List.mem_cons_self
  exact ⟨ls₁, hsub, hpf, hl6_eq ▸ hmem, hlen, hsz.trans (by omega), hdeg⟩

/-- Helper: 11-line derivation of the single-element correction `t4` from `embQ Sum.inl x u a`. -/
private theorem extend_Lpoly_peel_t4 {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a x : Fin n} (ha : k - 1 ≤ a.val) (hxlt : x.val < k - 2)
    {ls₁ : List (MvPolynomial (ELOPVar n) R)} (hpf₁ : PC.IsProof (elopAxioms n R) ls₁)
    (hQm₁ : embQ (R := R) Sum.inl x ⟨k - 2, by omega⟩ a ∈ ls₁) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩
    let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let t4 : MvPolynomial (ELOPVar n) R :=
      embEx Sum.inl u a * zv x km1 u + embEx Sum.inl a u * zv x km1 a - zv x kf a
    ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (elopAxioms n R) ls₂ ∧ t4 ∈ ls₂ ∧
      ls₂.length = ls₁.length + 11 ∧ PC.size ls₂ ≤ PC.size ls₁ + 40 ∧
      PC.degree ls₂ ≤ max (PC.degree ls₁) 3 := by
  intro kf km1 u t4_goal
  have huv : u ≠ a := Fin.ne_of_val_ne (by dsimp only [u]; omega)
  have hxu : x ≠ u := Fin.ne_of_val_ne (by dsimp only [u]; omega)
  have hxv : x ≠ a := Fin.ne_of_val_ne (by omega)
  obtain ⟨hmem_wu, hmem_wv, hmem_uk⟩ := (elop_ind_axioms_mem (R := R) hk4 hkn ha).2.2 x hxlt
  let wx := wAVar (R := R) x k hk4 hkn hxlt
  let t0 := X (wAVarLit x k hk4 hkn hxlt) * embQ (R := R) Sum.inl x u a
  let ax_wu := zv (R := R) x km1 u - wx * embEx Sum.inl x u
  let ax_wv := zv (R := R) x km1 a - wx * embEx Sum.inl x a
  let ax_uk := zv (R := R) x kf a - zv x km1 u * embEx Sum.inl x a
  let m_wu := embEx (R := R) Sum.inl u a * ax_wu
  let t1 := t0 + m_wu
  let m_wv := embEx (R := R) Sum.inl a u * ax_wv
  let t2 := t1 + m_wv
  let m_xv := embEx (R := R) Sum.inl x a * ax_wu
  let t3 := t2 - m_xv
  have ht4_eq : t3 - ax_uk = t4_goal := by
    simp only [t3, t2, t1, t0, m_wu, m_wv, m_xv, ax_wu, ax_wv, ax_uk, t4_goal, embQ,
      ← wAVar_eq_X x k hk4 hkn hxlt]
    ring
  have ⟨cawu, dawu⟩ : ax_wu.support.card ≤ 2 ∧ ax_wu.totalDegree ≤ 2 := by
    dsimp only [ax_wu, zv, wx]
    rw [wAVar_eq_X]
    exact card_and_deg_sub_mul_embEx (R := R) hxu _ _
  have ⟨cawv, dawv⟩ : ax_wv.support.card ≤ 2 ∧ ax_wv.totalDegree ≤ 2 := by
    dsimp only [ax_wv, zv, wx]
    rw [wAVar_eq_X]
    exact card_and_deg_sub_mul_embEx (R := R) hxv _ _
  have cauk : ax_uk.support.card ≤ 2 := (card_and_deg_sub_mul_embEx (R := R) hxv _ _).1
  have ct1 : t1.support.card ≤ 5 := (card_support_add_le t0 m_wu).trans
    (Nat.add_le_add ((card_support_X_mul_le _ _).trans (card_support_embQ_le Sum.inl hxu hxv huv))
      (card_support_embEx_mul_le Sum.inl huv cawu))
  have ct2 : t2.support.card ≤ 7 := (card_support_add_le t1 m_wv).trans
    (Nat.add_le_add ct1 (card_support_embEx_mul_le Sum.inl huv.symm cawv))
  have ct3 : t3.support.card ≤ 9 := (card_support_sub_le t2 m_xv).trans
    (Nat.add_le_add ct2 (card_support_embEx_mul_le Sum.inl hxv cawu))
  have dt0 : t0.totalDegree ≤ 3 := (totalDegree_X_mul_le _ _).trans
    ((Nat.add_le_add_right (totalDegree_embQ_le (R := R) Sum.inl x u a) 1).trans (by omega))
  have dmwu : m_wu.totalDegree ≤ 3 := totalDegree_embEx_mul_le Sum.inl huv dawu
  have dmwv : m_wv.totalDegree ≤ 3 := totalDegree_embEx_mul_le Sum.inl huv.symm dawv
  have dt3 : t3.totalDegree ≤ 3 := by
    have := totalDegree_embEx_mul_le Sum.inl hxv dawu
    total_degree
  have ct4 : (t3 - ax_uk).support.card ≤ 3 := ht4_eq ▸ (card_support_sub_le _ _).trans
    (Nat.add_le_add (card_support_embEx_mul_zv_add_le (R := R) (x := x) huv km1)
      (card_support_X_le_one _))
  have e := subAx_elop
    ((PCExt.refl hpf₁ 3)
      |>.mulX (wAVarLit x k hk4 hkn hxlt) hQm₁ (card_support_embQ_le Sum.inl hxu hxv huv)
        ((Nat.add_le_add_right (totalDegree_embQ_le (R := R) Sum.inl x u a) 1).trans (by omega))
      |>.mem (p := ax_wu) hmem_wu cawu (dawu.trans (by omega))
      |>.mulEmbEx Sum.inl huv List.mem_cons_self cawu (by omega)
      |>.add (p := t0) (q := m_wu)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self ct1 (by total_degree)
      |>.mem (p := ax_wv) hmem_wv cawv (dawv.trans (by omega))
      |>.mulEmbEx Sum.inl huv.symm List.mem_cons_self cawv (by omega)
      |>.add (p := t1) (q := m_wv) (by simp [t1]) List.mem_cons_self ct2 (by total_degree)
      |>.mulEmbEx Sum.inl hxv (by simp [ax_wu]) cawu (by omega)
      |>.sub (p := t2) (q := m_xv) (by simp [t2]) List.mem_cons_self ct3 dt3)
    List.mem_cons_self hmem_uk cauk ct4 dt3
  obtain ⟨ls₂, hsub, hpf, hmem, hlen, hsz, hdeg⟩ := e.toExists List.mem_cons_self
  exact ⟨ls₂, hsub, hpf, ht4_eq ▸ hmem, hlen, hsz.trans (by omega), hdeg⟩

/-- Helper: peeling loop over `A` in `extend_Lpoly_step` (`24` lines per element). -/
private theorem extend_Lpoly_peel {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)}
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls) :
    let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
    let u : Fin n := ⟨k - 2, by omega⟩
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 2
    ∀ (rem done : List (Fin n)) (ls₀ : List (MvPolynomial (ELOPVar n) R)),
      (∀ x ∈ rem, x ∈ A) → (∀ x ∈ done, x ∈ A) → rem.length + done.length = k - 2 →
      ls ⊆ ls₀ → PC.IsProof (elopAxioms n R) ls₀ → stateL kf km1 u a done rem ∈ ls₀ →
      ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
        stateL kf km1 u a (rem.reverse ++ done) [] ∈ ls' ∧
        ls'.length = ls₀.length + 24 * rem.length ∧
        PC.size ls' ≤ PC.size ls₀ + rem.length * (2 * k + 79) ∧
        PC.degree ls' ≤ max (PC.degree ls₀) 3 := by
  intro kf km1 u A
  have huv : u ≠ a := Fin.ne_of_val_ne <| by
    dsimp only [u]
    omega
  have huA : u ∉ A := by simp [A, u]
  have hvA : a ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    omega
  intro rem
  induction rem with
  | nil =>
    intro done ls₀ _ _ _ _ hpf₀ hm₀
    exact ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp, by omega⟩
  | cons x rem ih =>
    intro done ls₀ hrem hdone hlen hsub₀ hpf₀ hm₀
    have hxA : x ∈ A := hrem x List.mem_cons_self
    have hxlt : x.val < k - 2 := (Finset.mem_filter.mp hxA).2
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, hlen₁, hs₁, hd₁⟩ := extend_embQ hpf₀ Sum.inl hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_inl_mem_elop hxu huv hxv.symm) (embCyc_inl_mem_elop hxv huv.symm hxu.symm)
    obtain ⟨ls₂, hsub₂, hpf₂, ht4_m, hlen₂, hs₂, hd₂⟩ :=
      extend_Lpoly_peel_t4 hk4 hkn ha hxlt hpf₁ hQm₁
    let nxt := stateL (R := R) kf km1 u a (x :: done) rem
    have hnxt_eq : nxt = stateL kf km1 u a done (x :: rem) +
        (embEx Sum.inl u a * zv x km1 u + embEx Sum.inl a u * zv x km1 a - zv x kf a) := by
      simp only [nxt, stateL, List.map_cons, List.sum_cons]
      ring
    have pnxt : PC.IsProof (elopAxioms n R) (nxt :: ls₂) :=
      hnxt_eq ▸ isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) ht4_m
    have cnxt : nxt.support.card ≤ 2 * k :=
      (card_support_sub4_le (1 : MvPolynomial (ELOPVar n) R) _ _ _ _).trans <| by
        have := card_support_one_le_one (W := ELOPVar n) (R := R)
        have : (zv (R := R) u kf a).support.card ≤ 1 := card_support_X_le_one _
        have : (zv (R := R) a kf a).support.card ≤ 1 := card_support_X_le_one _
        have hcd := card_support_listMap_sum_le (fun y => zv (R := R) y kf a) 1 (x :: done)
          fun _ _ => card_support_X_le_one _
        have hcr := card_support_listMap_sum_le
          (fun y => embEx (R := R) Sum.inl u a * zv y km1 u + embEx Sum.inl a u * zv y km1 a)
          2 rem fun _ _ => card_support_embEx_mul_zv_add_le (R := R) huv km1
        simp only [List.length_cons, one_mul] at hlen hcd
        omega
    have dnxt : nxt.totalDegree ≤ 3 :=
      totalDegree_sub4_le _ _ _ _ _ 3 (by total_degree)
        ((totalDegree_X_le _).trans (by omega)) ((totalDegree_X_le _).trans (by omega))
        ((totalDegree_listMap_sum_le _ 1 (x :: done) fun _ _ => totalDegree_X_le _).trans
          (by omega))
        ((totalDegree_listMap_sum_le _ 2 rem fun _ _ =>
          (totalDegree_add _ _).trans <| max_le
            (totalDegree_embEx_mul_le (R := R) Sum.inl huv (totalDegree_X_le _))
            (totalDegree_embEx_mul_le (R := R) Sum.inl huv.symm (totalDegree_X_le _))).trans
          (by omega))
    obtain ⟨hrem', hdone', hlen', hsub'⟩ := lopPeel_cons_hyps hrem hdone hlen hsub₀ hsub₁ hsub₂
    obtain ⟨ls_f, hsub_f, hpf_f, hm_f, hlen_f, hs_f, hd_f⟩ :=
      ih (x :: done) (nxt :: ls₂) hrem' hdone' hlen' hsub' pnxt List.mem_cons_self
    refine ⟨ls_f, List.Subset.trans hsub₁ (List.Subset.trans hsub₂
      (List.Subset.trans (List.subset_cons_self _ _) hsub_f)), hpf_f,
      (by simp : (x :: rem).reverse ++ done = rem.reverse ++ (x :: done)) ▸ hm_f, ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen_f ⊢
      omega
    · simp only [PC.size_cons, List.length_cons, Nat.add_mul, one_mul] at hs_f ⊢
      linarith
    · rw [PC.degree_cons] at hd_f
      omega

/-- Inductive degree-3 step for `E-LOP_n`: derives `Lpoly ⟨k, _⟩ a` in degree `≤ 3`,
`9 + 24 * (k - 2)` lines, and size `≤ (9 * k + 25) + (k - 2) * (2 * k + 79)`. -/
private theorem extend_Lpoly_step {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)} (hls : PC.IsProof (elopAxioms n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls)
    (hLu : Lpoly (R := R) ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ ∈ ls)
    (hLv : Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
      Lpoly (R := R) ⟨k, by omega⟩ a ∈ ls' ∧
      ls'.length = ls.length + 9 + 24 * (k - 2) ∧
      PC.size ls' ≤ PC.size ls + (9 * k + 25) + (k - 2) * (2 * k + 79) ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let kf : Fin (n + 1) := ⟨k, by omega⟩; let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
  let u : Fin n := ⟨k - 2, by omega⟩
  let A := lopPrefixA n k
  obtain ⟨huv, huA, hvA, _, _, hU, hA_card⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  obtain ⟨ls_setup, hsub_s, hpf_s, hm_s, hlen_s, hs_s, hd_s⟩ :=
    extend_Lpoly_setup hk4 hkn ha hls ht hLu hLv
  obtain ⟨ls_end, hsub_end, hpf_end, hm_end, hlen_end, hs_end, hd_end⟩ :=
    extend_Lpoly_peel hk4 hkn ha ht A.toList [] ls_setup (fun x hx => A.mem_toList.mp hx)
      (fun _ h => by cases h)
      (by simp only [List.length_nil, Nat.add_zero, Finset.length_toList]; exact hA_card)
      hsub_s hpf_s hm_s
  have hfin_eq : stateL (R := R) kf km1 u a (A.toList.reverse ++ []) [] = Lpoly kf a := by
    dsimp only [stateL, Lpoly]; simp only [List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [(List.nodup_reverse.mpr A.nodup_toList).sum_map_eq_sum_of_mem_iff (s := A) fun i => by simp,
      show lopPrefixSet n kf.val a = insert a (insert u A) from hU,
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨huv.symm, hvA⟩),
      Finset.sum_insert huA]; ring
  rw [Finset.length_toList, hA_card] at hlen_end hs_end
  exact ⟨ls_end, List.Subset.trans hsub_s hsub_end, hpf_end, hfin_eq ▸ hm_end,
    by omega, by linarith, by omega⟩

/-- Helper: single base `k = 3` derivation of `Lpoly ⟨3, _⟩ a` in `24` lines and size `≤ 110`. -/
private theorem elop_step1_base_one (hn : 3 ≤ n) {a : Fin n} (ha2 : 2 ≤ a.val)
    {ls_a : List (MvPolynomial (ELOPVar n) R)} (hpf_a : PC.IsProof (elopAxioms n R) ls_a)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls_a) (hd_a : PC.degree ls_a ≤ 3) :
    ∃ ls_b, ls_a ⊆ ls_b ∧ PC.IsProof (elopAxioms n R) ls_b ∧
      Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls_b ∧
      ls_b.length ≤ ls_a.length + 25 ∧ PC.size ls_b ≤ PC.size ls_a + 110 ∧
      PC.degree ls_b ≤ 3 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let k3 : Fin (n + 1) := ⟨3, by omega⟩
  obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
  obtain ⟨ls_b, hsub_b, hpf_b, hS3_m, hlen_b, hs_b, hd_b⟩ := extend_embS3 hpf_a Sum.inl
    h01 h0a h1a (ht z0 z1 h01) (ht z0 a h0a) (ht z1 a h1a)
    (embCyc_inl_mem_elop h01 h1a h0a.symm) (embCyc_inl_mem_elop h0a h1a.symm h01.symm)
  let ax0 := zv (R := R) z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a
  let ax1 := zv (R := R) z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a
  let axa := zv (R := R) a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1
  have hmem : ∀ q ∈ [ax0, ax1, axa], q ∈ elopAxioms n R := fun q hq => by
    simp only [elopAxioms, List.mem_append]
    refine Or.inl (Or.inl (Or.inr ?_))
    simp only [hn, ↓reduceDIte, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨a, ha2, hq⟩
  have hm0 : ax0 ∈ elopAxioms n R := hmem _ (by simp)
  have hm1 : ax1 ∈ elopAxioms n R := hmem _ (by simp)
  have hma : axa ∈ elopAxioms n R := hmem _ (by simp)
  let r1 := embS3 (R := R) Sum.inl z0 z1 a - ax0
  let r2 := r1 - ax1
  let r3 := r2 - axa
  have hr3_eq : r3 = Lpoly (R := R) k3 a := by
    dsimp only [Lpoly]
    rw [show lopPrefixSet n k3.val a = {z0, z1, a} from lopPrefixSet_three hn a,
      Finset.sum_insert (by simp [z0, z1, h01, h0a]), Finset.sum_pair h1a]
    simp only [r3, r2, r1, ax0, ax1, axa, embS3]
    ring
  have cax {u₁ u₂ v₁ v₂ : Fin n} (h₁ : u₁ ≠ u₂) (h₂ : v₁ ≠ v₂) (p : ELOPVar n) :
      (X p - embEx (R := R) Sum.inl u₁ u₂ * embEx Sum.inl v₁ v₂).support.card ≤ 2 := by
    rw [embEx_eq_X Sum.inl h₁]
    exact (card_and_deg_sub_mul_embEx (R := R) h₂ _ _).1
  have cax0 : ax0.support.card ≤ 2 := cax h01 h0a _
  have cax1 : ax1.support.card ≤ 2 := cax h01.symm h1a _
  have caxa : axa.support.card ≤ 2 := cax h0a.symm h1a.symm _
  have cr3 : r3.support.card ≤ 4 := hr3_eq ▸ card_support_Lpoly_le (by dsimp only [k3]; omega)
    (by dsimp only [k3]; omega)
  have cr2 : r2.support.card ≤ 6 :=
    (show r2 = r3 + axa by simp only [r3]; ring) ▸ (card_support_add_le r3 axa).trans (by omega)
  have cr1 : r1.support.card ≤ 8 :=
    (show r1 = r2 + ax1 by simp only [r2]; ring) ▸ (card_support_add_le r2 ax1).trans (by omega)
  have dS3 : (embS3 (R := R) Sum.inl z0 z1 a).totalDegree ≤ 3 :=
    (PC.degree_le_iff.mp hd_b _ hS3_m).trans (by omega)
  have dr1 : r1.totalDegree ≤ 3 := by
    have := totalDegree_le_three_of_mem_elopAxioms hm0
    total_degree
  have dr2 : r2.totalDegree ≤ 3 := by
    have := totalDegree_le_three_of_mem_elopAxioms hm1
    total_degree
  have e := subAx_elop
    (subAx_elop (subAx_elop (PCExt.refl hpf_b 3) hS3_m hm0 cax0 cr1 dS3)
      List.mem_cons_self hm1 cax1 cr2 dr1)
    List.mem_cons_self hma caxa cr3 dr2
  obtain ⟨ls_c, hsub_c, hpf_c, hmem_c, hlen_c, hs_c, hd_c⟩ := e.toExists List.mem_cons_self
  exact ⟨ls_c, List.Subset.trans hsub_b hsub_c, hpf_c, hr3_eq ▸ hmem_c, by omega, by omega,
    by omega⟩

/-- Helper deriving all base `k = 3` polynomials `Lpoly ⟨3, _⟩ a` for `E-LOP_n`. -/
private theorem elop_step1_base (hn : 3 ≤ n)
    {ls₀ : List (MvPolynomial (ELOPVar n) R)} (hpf₀ : PC.IsProof (elopAxioms n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁) ∧
      ls₁.length ≤ ls₀.length + 25 * (n - 2) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 110 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hlen₁, hs₁, hd₁⟩ := extend_for_finRange_ge (m := 2) (l := 25)
    (c := 110) (d := 3) (by omega) (fun a ls => Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls)
    (fun hsub h => hsub h) hpf₀ fun a ha2 ls hsub hpf hd => by
      obtain ⟨ls', hsub', hpf', hm', hlen', hs', hd'⟩ :=
        elop_step1_base_one hn ha2 hpf (fun i j hij => hsub (ht₀ i j hij)) (by omega)
      exact ⟨ls', hsub', hpf', hm', hlen', hs', hd'.trans (le_max_right _ _)⟩
  exact ⟨ls₁, hsub₁, hpf₁, hm₁, by rw [mul_comm] at hlen₁; exact hlen₁,
    by rw [mul_comm] at hs₁; exact hs₁, by omega⟩

/-- Helper inductively deriving `Lpoly ⟨m + 3, _⟩ a` for all `m + 3 ≤ n` in `E-LOP_n`. -/
private theorem elop_step2_ind (hn : 3 ≤ n)
    {ls₀ ls₁ : List (MvPolynomial (ELOPVar n) R)}
    (hsub₁ : ls₀ ⊆ ls₁) (hpf₁ : PC.IsProof (elopAxioms n R) ls₁)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls₀)
    (hL1 : ∀ a : Fin n, 2 ≤ a.val → Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁)
    (hd₁ : PC.degree ls₁ ≤ 3) :
    ∀ (m : ℕ) (hmn : m + 3 ≤ n),
      ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (elopAxioms n R) ls₂ ∧
        (∀ a : Fin n, m + 2 ≤ a.val → Lpoly (R := R) ⟨m + 3, by omega⟩ a ∈ ls₂) ∧
        ls₂.length ≤ ls₁.length +
          ∑ k ∈ Finset.Ico 4 (m + 4), (n + 1 - k) * (9 + 24 * (k - 2)) ∧
        PC.size ls₂ ≤ PC.size ls₁ +
          ∑ k ∈ Finset.Ico 4 (m + 4),
            (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79)) ∧
        PC.degree ls₂ ≤ 3 := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨ls₁, List.Subset.refl _, hpf₁, hL1, by simp, by simp, hd₁⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hLp, hlen_p, hs_p, hd_p⟩ := ihm (by omega)
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, hlen_n, hs_n, hd_n⟩ := extend_for_finRange_ge (m := m + 3)
      (l := 9 + 24 * (m + 4 - 2)) (c := (9 * (m + 4) + 25) + (m + 4 - 2) * (2 * (m + 4) + 79))
      (d := 3) (by omega) (fun a ls => Lpoly (R := R) ⟨m + 4, by omega⟩ a ∈ ls)
      (fun hsub h => hsub h) hpf_p fun a haK ls hsub hpf _ => by
        obtain ⟨ls', hsub', hpf', hm', hlen', hs', hd'⟩ := extend_Lpoly_step (k := m + 4) (by omega)
          (by omega) haK hpf (fun i j hij => hsub (hsub_p (hsub₁ (ht₀ i j hij))))
          (hsub (hLp ⟨m + 2, by omega⟩ le_rfl)) (hsub (hLp a (by omega)))
        exact ⟨ls', hsub', hpf', hm', by omega, by omega, hd'⟩
    rw [show n - (m + 3) = n + 1 - (m + 4) by omega] at hlen_n hs_n
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4),
      Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4)]
    exact ⟨ls_n, List.Subset.trans hsub_p hsub_n, hpf_n, fun a ha => hm_n a (by omega),
      by omega, by omega, by omega⟩

/-- Helper: closed-form `Ico 4 (4 + m + 1)` sums for `E-LOP_n` line and size accounting. -/
private theorem elop_ico_sums (m : ℕ) :
    2 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) = (m + 2) * (m + 1) ∧
    6 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * (k - 2)) =
      (m + 2) * (m + 1) * (m + 6) := by
  have hinc (f : ℕ → ℕ) (r : ℕ) :
      ∑ k ∈ Finset.Ico 4 (4 + (r + 1) + 1), (4 + (r + 1) + 1 - k) * f k =
        (∑ k ∈ Finset.Ico 4 (4 + r + 1), (4 + r + 1 - k) * f k) +
          ∑ k ∈ Finset.Ico 4 (4 + (r + 1) + 1), f k := by
    rw [show 4 + (r + 1) + 1 = (4 + r + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + r + 1),
      Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + r + 1),
      show 4 + r + 1 + 1 - (4 + r + 1) = 1 by omega, one_mul, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have := (Finset.mem_Ico.mp hk).2
    rw [show 4 + r + 1 + 1 - k = (4 + r + 1 - k) + 1 by omega, add_mul, one_mul]
  constructor
  · induction m with
    | zero => decide
    | succ r ihr =>
      have h1 := hinc (fun _ => 1) r
      simp only [mul_one, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h1
      rw [h1, mul_add, ihr, show 4 + (r + 1) + 1 - 4 = r + 2 by omega]
      ring
  · induction m with
    | zero => decide
    | succ r ihr =>
      have hlin : 2 * (∑ k ∈ Finset.Ico 4 (4 + (r + 1) + 1), (k - 2)) = (r + 2) * (r + 5) := by
        clear ihr
        induction r with
        | zero => decide
        | succ s ihs =>
          rw [show 4 + (s + 1 + 1) + 1 = (4 + (s + 1) + 1) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + (s + 1) + 1), mul_add, ihs,
            show 4 + (s + 1) + 1 - 2 = s + 4 by omega]
          ring
      rw [hinc (· - 2) r, mul_add, ihr,
        show 6 * ∑ k ∈ Finset.Ico 4 (4 + (r + 1) + 1), (k - 2) =
          3 * (2 * ∑ k ∈ Finset.Ico 4 (4 + (r + 1) + 1), (k - 2)) by ring, hlin]
      ring

/-- Helper: arithmetic bounds `< 5 * n ^ 3` lines and `≤ n ^ 4 + 30 * n ^ 3` size for `E-LOP_n`. -/
private theorem elop_line_and_size_bounds {n L S : ℕ} (hn : 3 ≤ n)
    (hL : L ≤ n ^ 2 + 25 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (9 + 24 * (k - 2))) + 2 * n)
    (hS : S ≤ 2 * n ^ 2 + 110 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1),
        (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79))) + n * (n + 2)) :
    L < 5 * n ^ 3 ∧ S ≤ n ^ 4 + 30 * n ^ 3 := by
  by_cases hn3 : n = 3
  · subst hn3
    simp only [Finset.Ico_eq_empty (by decide : ¬ 4 < 4), Finset.sum_empty, add_zero] at hL hS
    omega
  · have hn4 : 4 ≤ n := by omega
    have hlin_exact : ∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (9 + 24 * (k - 2)) =
        9 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k)) +
          24 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (k - 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hstep_sz : ∑ k ∈ Finset.Ico 4 (n + 1),
        (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79)) ≤
        2 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2) +
          88 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : (9 * k + 25) + (k - 2) * (2 * k + 79) ≤ 2 * k ^ 2 + 88 * k := by
        have h2 : (k - 2) * (2 * k + 79) + 2 * (2 * k + 79) = k * (2 * k + 79) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        nlinarith
      calc (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 79))
          ≤ (n + 1 - k) * (2 * k ^ 2 + 88 * k) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((n + 1 - k) * k ^ 2) + 88 * ((n + 1 - k) * k) := by ring
    have hsq := sum_weighted_sq_le n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
    obtain ⟨hc, hk2⟩ := elop_ico_sums m
    rw [show 4 + m - 2 = m + 2 by omega] at hL hS
    have hsum_k : 6 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * k) =
        (m + 2) * (m + 1) * (m + 12) := by
      have hdecomp : ∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * k =
          (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k) * (k - 2)) +
            2 * (∑ k ∈ Finset.Ico 4 (4 + m + 1), (4 + m + 1 - k)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk => by
          have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
          rw [show 2 * (4 + m + 1 - k) = (4 + m + 1 - k) * 2 by ring, ← mul_add,
            Nat.sub_add_cancel (by omega)]
      rw [hdecomp, mul_add, hk2, congrArg (6 * ·) hc]
      ring
    refine ⟨?_, ?_⟩
    · have : 2 * (5 * (4 + m) ^ 3) =
          (2 * ((4 + m) ^ 2 + 25 * (m + 2) + 2 * (4 + m)) +
            9 * ((m + 2) * (m + 1)) + 8 * ((m + 2) * (m + 1) * (m + 6))) +
          (2 * m ^ 3 + 37 * m ^ 2 + 223 * m + 378) := by ring
      omega
    · have : 6 * ((4 + m) ^ 4 + 30 * (4 + m) ^ 3) =
          (6 * (2 * (4 + m) ^ 2 + 110 * (m + 2) + (4 + m) * (4 + m + 2)) +
            (4 + m) * (4 + m + 1) ^ 2 * (4 + m + 2) + 88 * ((m + 2) * (m + 1) * (m + 12))) +
          (5 * m ^ 4 + 168 * m ^ 3 + 1249 * m ^ 2 + 5526 * m + 8688) := by ring
      omega

/-- **Exact constant `PCR` degree `= 3`, line count `< 5 * n ^ 3`, and size `≤ n ^ 4 + 30 * n ^ 3`
on `E-LOP_n`:** for every `n ≥ 3` and every nontrivial commutative ring `R`, `elopAxioms n R`
(degree `≤ 3`, zero `boolAxiom`) has `PCR` degree at least `3` (even with Boolean axioms), and
admits an explicit zero-`boolAxiom` `PCR` refutation achieving exact degree `3`, line count
strictly less than `5 * n ^ 3`, and monomial size at most `n ^ 4 + 30 * n ^ 3`. -/
theorem PC.elop_exact_deg_three_and_cubic_lines
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n) :
    (∀ d, PC.RefutableInDegree (elopAxioms n R ++ boolAxioms (ELOPVar n) R) d → 3 ≤ d) ∧
    ∃ ls : List (MvPolynomial (ELOPVar n) R),
      PC.IsProof (elopAxioms n R) ls ∧ (1 : MvPolynomial (ELOPVar n) R) ∈ ls ∧
      PC.degree ls = 3 ∧ ls.length < 5 * n ^ 3 ∧ PC.size ls ≤ n ^ 4 + 30 * n ^ 3 := by
  refine ⟨fun d hd => PC.elop_degree_ge_three R hn hd, ?_⟩
  obtain ⟨ls₀, hpf₀, ht₀, hlen₀, hs₀, hd₀⟩ :=
    extend_load_embT (F := elopAxioms n R) Sum.inl (fun _ _ hij => embT_inl_mem_elop hij)
  obtain ⟨ls₁, hsub₁, hpf₁, hL1, hlen₁, hs₁, hd₁⟩ := elop_step1_base hn hpf₀ ht₀ hd₀
  obtain ⟨ls₂, _, hpf₂, hL₂, hlen₂, hs₂, hd₂⟩ := elop_step2_ind hn hsub₁ hpf₁ ht₀ hL1 hd₁ (n - 3)
    (by omega)
  let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩; let an : Fin n := ⟨n - 1, by omega⟩
  have hLn_mem : Lpoly (R := R) kn an ∈ ls₂ :=
    (show (⟨n - 3 + 3, by omega⟩ : Fin (n + 1)) = kn from Fin.ext (by dsimp only [kn]; omega)) ▸
      hL₂ an (by dsimp only [an]; omega)
  have hunit_mem : ∀ i : Fin n, zv (R := R) i kn an ∈ elopAxioms n R := fun i => by
    simp only [elopAxioms, List.mem_append]; refine Or.inr ?_
    simp only [show 1 ≤ n by omega, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, rfl⟩
  have hLn_list : Lpoly (R := R) kn an = 1 - ((List.finRange n).map fun i => zv i kn an).sum := by
    rw [Lpoly, (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff (s := lopPrefixSet n kn.val an)
      fun i => by
        simp only [List.mem_finRange, lopPrefixSet, kn, an, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun _ => by omega, fun _ => trivial⟩]
  obtain ⟨ls_f, _, hpf_f, h1_f, hlen_f, hs_f, hd_f⟩ := extend_cancel_sum (d := 1)
    (fun i : Fin n => zv (R := R) i kn an) hunit_mem (fun _ => card_support_X_le_one _)
    (fun _ => totalDegree_X_le _) (List.finRange n) hpf₂ (hLn_list ▸ hLn_mem)
  have hdeg_ge : 3 ≤ PC.degree ls_f :=
    PC.elop_degree_ge_three R hn ⟨ls_f, hpf_f.mono (List.subset_append_left _ _), h1_f, le_rfl⟩
  rw [show n - 3 + 4 = n + 1 by omega] at hlen₂ hs₂
  rw [List.length_finRange] at hlen_f hs_f
  obtain ⟨hlen_lt, hsize_le⟩ :=
    elop_line_and_size_bounds (L := ls_f.length) (S := PC.size ls_f) hn (by omega) (by omega)
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm (by omega) hdeg_ge, hlen_lt, hsize_le⟩

end ELOPSystem

end Cslib.Logic.PL
