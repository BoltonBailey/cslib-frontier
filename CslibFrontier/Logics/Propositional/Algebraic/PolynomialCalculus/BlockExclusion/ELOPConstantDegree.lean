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
  split_ifs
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

private theorem mem_elopAxioms_elim {p : MvPolynomial (ELOPVar n) R} (hp : p ∈ elopAxioms n R)
    {P : Prop}
    (hT : ∀ {i j : Fin n}, i < j → p = embT (R := R) Sum.inl i j → P)
    (hC : ∀ {a b c : Fin n}, a < b → b < c →
      (p = embCyc (R := R) Sum.inl a b c ∨ p = embCyc (R := R) Sum.inl a c b) → P)
    (h3 : ∀ (hn : 3 ≤ n) (a : Fin n), 2 ≤ a.val →
      let z0 : Fin n := ⟨0, by omega⟩
      let z1 : Fin n := ⟨1, by omega⟩
      let k3 : Fin (n + 1) := ⟨3, by omega⟩
      (p = zv z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a ∨
       p = zv z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a ∨
       p = zv a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1) → P)
    (h4 : ∀ (kf : Fin (n + 1)) (hk4 : 4 ≤ kf.val) (a : Fin n), kf.val - 1 ≤ a.val →
      let k := kf.val
      let u : Fin n := ⟨k - 2, by omega⟩
      let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
      (p = zv u kf a - zv u km1 u * embEx Sum.inl u a ∨
       p = zv a kf a - zv a km1 a * embEx Sum.inl a u ∨
       ∃ (x : Fin n) (hx : x.val < k - 2),
         let wx := wAVar (R := R) x k hk4 (by omega) hx
         p = zv x km1 u - wx * embEx Sum.inl x u ∨
         p = zv x km1 a - wx * embEx Sum.inl x a ∨
         p = zv x kf a - zv x km1 u * embEx Sum.inl x a) → P)
    (h5 : ∀ (hn : 1 ≤ n) (i : Fin n),
      p = zv (R := R) i ⟨n, Nat.lt_succ_self n⟩ ⟨n - 1, by omega⟩ → P) : P := by
  have hd {Q : Prop} [Decidable Q] {l : Q → List (MvPolynomial (ELOPVar n) R)} {x} :
      x ∈ (if h : Q then l h else []) ↔ ∃ h, x ∈ l h := by split_ifs with h <;> simp [h]
  simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatten, List.mem_pmap, hd] at hp
  rcases hp with (((⟨_, _, hij, rfl⟩ | ⟨_, _, hab, _, hbc, hc⟩) | ⟨hn, a, ha, hc⟩) |
    ⟨kf, hk4, a, ha, (hc | hc) | ⟨_, ⟨x, hx, rfl⟩, hxc⟩⟩) | ⟨hn, i, rfl⟩
  · exact hT hij rfl
  · exact hC hab hbc hc
  · exact h3 hn a ha hc
  · exact h4 kf hk4 a ha (Or.inl hc)
  · exact h4 kf hk4 a ha (Or.inr (Or.inl hc))
  · exact h4 kf hk4 a ha (Or.inr (Or.inr ⟨x, hx, by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hxc⟩))
  · exact h5 hn i rfl

private theorem totalDegree_le_three_of_mem_elopAxioms {p : MvPolynomial (ELOPVar n) R}
    (hp : p ∈ elopAxioms n R) : p.totalDegree ≤ 3 :=
  mem_elopAxioms_elim hp
    (fun _ h => h ▸ (totalDegree_embT_le _ _ _).trans (by omega))
    (fun _ _ hc => hc.elim (· ▸ totalDegree_embCyc_le _ _ _ _) (· ▸ totalDegree_embCyc_le _ _ _ _))
    (fun _ _ _ hc => by rcases hc with rfl | rfl | rfl <;> total_degree [zv, totalDegree_embEx_le])
    (fun _ _ _ _ hc => by
      rcases hc with rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩ <;>
        total_degree [zv, wAVar, totalDegree_embEx_le])
    (fun _ _ h => h ▸ (totalDegree_X_le _).trans (by omega))

/-! ### 1. Degree Lower Bound `≥ 3` via No-Source Tournament `T_1` -/

private def evalT1Edge (i j : Fin n) : Bool :=
  if i.val < 3 ∧ j.val < 3 then decide ((j.val + 3 - i.val) % 3 = 1)
  else if i.val < 3 then true
  else if j.val < 3 then false
  else decide (i.val < j.val)

private theorem evalT1Edge_anti {i j : Fin n} (hij : i ≠ j) :
    evalT1Edge i j = ! evalT1Edge j i := by
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  unfold evalT1Edge
  split_ifs <;> simp only [Bool.not_true, Bool.not_false, ← decide_not, decide_eq_decide] <;> omega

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
  · simp only [lopEdgeLit, hlt, ↓reduceDIte, Literal.toPolyAssignment_neg_eq_one_sub,
      evalT1Edge_anti hij]
    cases evalT1Edge j i <;> simp

private theorem evalT1_isBool (v : ELOPVar n) :
    evalT1Assign n R v = 0 ∨ evalT1Assign n R v = 1 := by
  rcases v with ⟨e, b⟩ | z
  · cases b <;> cases h : evalT1Edge e.lo e.hi <;> simp [evalT1Assign, Literal.toPolyAssignment, h]
  · exact Finset.prod_induction _ (fun x : R => x = 0 ∨ x = 1)
      (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) (Or.inr rfl)
      (fun j _ => by cases evalT1Edge z.vertex j <;> simp)

private theorem totalDegree_embCyc_inl_eq_three [Nontrivial R] {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) (Sum.inl : Literal (OrderedPair n) → ELOPVar n) a b c).totalDegree = 3 := by
  let L := (lopCycClause a b c hab hbc hca).map fun l => (Sum.inl l.negate : ELOPVar n)
  have hnd : L.Nodup := (List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup hab hbc hca)).map
    fun (l₁ l₂ : Literal (OrderedPair n)) h => by
      simpa [Std.Internal.Sat.Literal.negate, Prod.ext_iff] using Sum.inl.inj h
  rw [show embCyc (R := R) Sum.inl a b c = ∏ v ∈ L.toFinset, X v by
      rw [List.prod_toFinset _ hnd, List.map_map]
      simp only [lopCycClause, embCyc, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Function.comp_apply, mul_assoc, embEx_eq_X Sum.inl hab,
        embEx_eq_X Sum.inl hbc, embEx_eq_X Sum.inl hca, lopEdgeLit_negate hab.symm,
        lopEdgeLit_negate hbc.symm, lopEdgeLit_negate hca.symm],
    totalDegree_finsetProd_X_eq_card, List.toFinset_card_of_nodup hnd]
  rfl

/-- Helper: product-insertion cancellation for `evalT1Assign` on `U₁ = insert y U₂`. -/
private theorem evalT1_elop_insert_eq_zero {i : Fin n} {k : Fin (n + 1)} {a y : Fin n}
    {U₂ : Finset (Fin n)} {w : MvPolynomial (ELOPVar n) R}
    (hiy : i ≠ y) (hyU₂ : y ∉ U₂) (hU : lopPrefixSet n k.val a = insert y U₂)
    (hw : MvPolynomial.eval (evalT1Assign n R) w =
      ∏ j ∈ U₂.erase i, if evalT1Edge i j then (1 : R) else 0) :
    MvPolynomial.eval (evalT1Assign n R) (zv i k a - w * embEx Sum.inl i y) = 0 := by
  simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, hw, evalT1_embEx hiy, hU,
    Finset.erase_insert_of_ne hiy.symm,
    Finset.prod_insert (fun h => hyU₂ (Finset.mem_of_mem_erase h)), mul_comm, sub_self]

/-- Helper: inductive `k ≥ 4` axioms of `elopAxioms n R` vanish under `evalT1Assign`. -/
private theorem evalT1_elop_inductive_eq_zero {p : MvPolynomial (ELOPVar n) R}
    (kf : Fin (n + 1)) (hk4 : 4 ≤ kf.val) (a : Fin n) (hak : kf.val - 1 ≤ a.val)
    (hcase :
      let k := kf.val
      let u : Fin n := ⟨k - 2, by omega⟩
      let km1 : Fin (n + 1) := ⟨k - 1, by omega⟩
      p = zv u kf a - zv u km1 u * embEx Sum.inl u a ∨
      p = zv a kf a - zv a km1 a * embEx Sum.inl a u ∨
      ∃ (x : Fin n) (hx : x.val < k - 2),
        let wx := wAVar (R := R) x k hk4 (by omega) hx
        p = zv x km1 u - wx * embEx Sum.inl x u ∨
        p = zv x km1 a - wx * embEx Sum.inl x a ∨
        p = zv x kf a - zv x km1 u * embEx Sum.inl x a) :
    MvPolynomial.eval (evalT1Assign n R) p = 0 := by
  set k := kf.val
  let u : Fin n := ⟨k - 2, by omega⟩
  obtain ⟨hua, huA, haA, hWu, hWa, hU, _⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl hak
  have hUk : lopPrefixSet n k a = insert a (lopPrefixSet n (k - 1) u) := hU.trans (by rw [hWu])
  have ha_not : a ∉ lopPrefixSet n (k - 1) u := by simp [hWu, hua.symm, haA]
  rcases hcase with rfl | rfl | ⟨x, hx, hxc⟩
  · exact evalT1_elop_insert_eq_zero hua ha_not hUk (by simp only [zv, eval_X, evalT1Assign, k, u])
  · exact evalT1_elop_insert_eq_zero (U₂ := lopPrefixSet n (k - 1) a) hua.symm
      (show u ∉ lopPrefixSet n (k - 1) a by simp [hWa, hua, huA])
      (hU.trans (by rw [hWa, Finset.insert_comm])) (by simp only [zv, eval_X, evalT1Assign, k])
  · have hxa : x ≠ a := Fin.ne_of_val_ne (Nat.ne_of_lt (by omega))
    have hwA_eval : MvPolynomial.eval (evalT1Assign n R) (wAVar (R := R) x k hk4 (by omega) hx) =
        ∏ j ∈ (lopPrefixA n k).erase x, if evalT1Edge x j then (1 : R) else 0 := by
      unfold wAVar
      split_ifs
      · rw [evalT1_embEx (Fin.ne_of_val_ne (show x.val ≠ 1 - x.val by omega)),
          show (lopPrefixA n k).erase x = {⟨1 - x.val, by omega⟩} from Finset.ext fun j => by
            simp only [lopPrefixA, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.ext_iff]
            omega, Finset.prod_singleton]
      · rw [zv, eval_X, evalT1Assign, show lopPrefixSet n (k - 2) ⟨k - 3, by omega⟩ =
          lopPrefixA n k from Finset.ext fun j => by
            simp only [mem_lopPrefixSet, lopPrefixA, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.ext_iff]
            omega]
    exact hxc.elim (· ▸ evalT1_elop_insert_eq_zero (Fin.ne_of_val_ne (Nat.ne_of_lt hx)) huA hWu
      hwA_eval) fun h => h.elim (· ▸ evalT1_elop_insert_eq_zero hxa haA hWa hwA_eval)
      (· ▸ evalT1_elop_insert_eq_zero hxa ha_not hUk
        (by simp only [zv, eval_X, evalT1Assign, k, u]))

/-- **`E-LOP_n` degree lower bound (`3 ≤ d`):** for all `n ≥ 3` and every nontrivial commutative
ring `R`, every `PCR` refutation of `elopAxioms n R ++ boolAxioms (ELOPVar n) R` has degree at
least `3`. -/
theorem PC.elop_degree_ge_three
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 3 ≤ n)
    (h : PC.RefutableInDegree (elopAxioms n R ++ boolAxioms (ELOPVar n) R) d) :
    3 ≤ d := by
  by_contra hlt
  refine PC.not_refutableInDegree_of_eval_zero (evalT1Assign n R) (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfE | hfB
  · refine mem_elopAxioms_elim hfE (fun hij hEq => ?_) (fun hab hbc hc => ?_)
      (fun _ a ha2 hc => ?_) (fun kf hk4 a ha hc => evalT1_elop_inductive_eq_zero kf hk4 a ha hc)
      (fun _ ⟨i, hi⟩ hEq => ?_)
    · simp only [hEq, embT, map_sub, map_add, map_one, evalT1_embEx hij.ne, evalT1_embEx hij.ne',
        evalT1Edge_anti hij.ne]
      cases evalT1Edge _ _ <;> simp
    · rcases hc with rfl | rfl
      · linarith [totalDegree_embCyc_inl_eq_three (R := R) hab.ne hbc.ne (hab.trans hbc).ne']
      · linarith [totalDegree_embCyc_inl_eq_three (R := R) (hab.trans hbc).ne hbc.ne' hab.ne']
    · obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
      rcases hc with rfl | rfl | rfl <;>
        simp only [map_sub, map_mul, zv, eval_X, evalT1Assign, lopPrefixSet_three hn a,
          evalT1_embEx h01, evalT1_embEx h01.symm, evalT1_embEx h0a, evalT1_embEx h0a.symm,
          evalT1_embEx h1a, evalT1_embEx h1a.symm,
          Finset.erase_insert
            (by simp [h01, h0a] : (⟨0, by omega⟩ : Fin n) ∉ ({⟨1, by omega⟩, a} : Finset _)),
          erase_triple_mid h01 h1a, erase_triple_last h0a h1a, Finset.prod_pair h1a,
          Finset.prod_pair h0a, Finset.prod_pair h01, sub_self]
    · rw [hEq, zv, eval_X, evalT1Assign]
      let w : Fin n :=
        if i = 0 then ⟨2, by omega⟩ else if i = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine Finset.prod_eq_zero (i := w) ?_ ?_
      · rw [Finset.mem_erase, mem_lopPrefixSet]
        dsimp only [w]
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
      · rcases lt_or_ge i 3 with h3 | h3
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [w, evalT1Edge]
        · simp [w, evalT1Edge, show i ≠ 0 by omega, show i ≠ 2 by omega, Nat.not_lt.2 h3]
  · obtain ⟨v, rfl⟩ := mem_boolAxioms.mp hfB
    rcases evalT1_isBool (R := R) v with h0 | h0 <;> simp [boolAxiom, h0]

/-! ### 2. Exact Degree `= 3`, Cubic Line Count `< 5 * n ^ 3`, & Size `≤ n ^ 4 + 30 * n ^ 3` -/

private noncomputable def Lpoly (k : Fin (n + 1)) (a : Fin n) : MvPolynomial (ELOPVar n) R :=
  1 - ∑ i ∈ lopPrefixSet n k.val a, zv i k a

private theorem card_support_Lpoly_le {k : Fin (n + 1)} {a : Fin n} (hk : 1 ≤ k.val)
    (ha : k.val - 1 ≤ a.val) :
    (Lpoly (R := R) k a).support.card ≤ k.val + 1 :=
  (card_support_sub_le _ _).trans <| Nat.add_comm 1 k.val ▸ Nat.add_le_add card_support_one_le_one
    ((card_support_finsetSum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ => card_support_X_le_one _).trans <| by
        simp [card_lopPrefixSet hk ha])

private theorem totalDegree_Lpoly_le (k : Fin (n + 1)) (a : Fin n) :
    (Lpoly (R := R) k a).totalDegree ≤ 1 := by
  total_degree [Lpoly, zv]

private theorem embT_inl_mem_elop {i j : Fin n} (hij : i ≠ j) :
    embT (R := R) Sum.inl i j ∈ elopAxioms n R := by
  wlog h : i < j generalizing i j
  · rw [embT_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)
  simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, h, rfl⟩)))

private theorem embCyc_inl_mem_elop {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) Sum.inl a b c ∈ elopAxioms n R :=
  embCyc_mem_of_ord Sum.inl (fun hpq hqr => by
    simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inl rfl⟩))),
           Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hpq, _, hqr, Or.inr rfl⟩)))⟩) hab hbc hca

private noncomputable def stateL (kf km1 : Fin (n + 1)) (u v : Fin n)
    (done rem : List (Fin n)) : MvPolynomial (ELOPVar n) R :=
  1 - zv u kf v - zv v kf v - (done.map fun x => zv x kf v).sum -
    (rem.map fun x => embEx Sum.inl u v * zv x km1 u + embEx Sum.inl v u * zv x km1 v).sum

private theorem card_support_embEx_mul_zv_add_le {u v x : Fin n} (huv : u ≠ v)
    (km1 : Fin (n + 1)) :
    (embEx (R := R) Sum.inl u v * zv x km1 u +
      embEx Sum.inl v u * zv x km1 v).support.card ≤ 2 :=
  (card_support_add_le _ _).trans <| Nat.add_le_add
    (card_support_embEx_mul_le Sum.inl huv (card_support_X_le_one _))
    (card_support_embEx_mul_le Sum.inl huv.symm (card_support_X_le_one _))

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
  refine ⟨?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  all_goals simp only [elopAxioms, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  all_goals refine Or.inl (Or.inr ⟨kf, ?_⟩)
  all_goals simp only [show 4 ≤ kf.val from hk4, ↓reduceDIte, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatten, List.mem_pmap]
  all_goals refine ⟨a, ha, ?_⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  all_goals exact Or.inr ⟨_, ⟨x, hx, rfl⟩, by simp [kf, km1, u]⟩

/-- Support size `≤ 2` and total degree `≤ 2` for an `E-LOP` defining axiom
`X p₁ - q * embEx` with `q = X p₂`. -/
private theorem card_and_deg_sub_mul_embEx {i j : Fin n} (hij : i ≠ j) (p₁ : ELOPVar n)
    {q : MvPolynomial (ELOPVar n) R} (hq : ∃ p₂, q = X p₂) :
    (X p₁ - q * embEx (R := R) Sum.inl i j).support.card ≤ 2 ∧
    (X p₁ - q * embEx (R := R) Sum.inl i j).totalDegree ≤ 2 := by
  obtain ⟨p₂, rfl⟩ := hq
  rw [embEx_eq_X Sum.inl hij]
  exact ⟨(card_support_sub_le _ _).trans (Nat.add_le_add (card_support_X_le_one _)
      ((card_support_X_mul_le _ _).trans (card_support_X_le_one _))),
    by total_degree⟩

/-- Tracked head polynomial in a degree-`≤ 3` `PCExt` over `elopAxioms n R`. -/
private def HeadExt (ls₀ : List (MvPolynomial (ELOPVar n) R))
    (g : MvPolynomial (ELOPVar n) R) (len sz c : ℕ) : Prop :=
  ∃ ls, PCExt (elopAxioms n R) ls₀ ls len sz 3 ∧ g ∈ ls ∧ g.support.card ≤ c ∧ g.totalDegree ≤ 3

/-- Download `ax ∈ elopAxioms n R` (`card ≤ 2`) and subtract it from the head in 2 lines. -/
private theorem HeadExt.subAx {ls₀ : List (MvPolynomial (ELOPVar n) R)}
    {g ax : MvPolynomial (ELOPVar n) R} {len sz c : ℕ} (h : HeadExt ls₀ g len sz c)
    (hax : ax ∈ elopAxioms n R) (cax : ax.support.card ≤ 2) :
    HeadExt ls₀ (g - ax) (len + 2) (sz + (2 + (c + 2))) (c + 2) := by
  obtain ⟨ls, hext, hmem, hcard, hdeg⟩ := h
  have dax := totalDegree_le_three_of_mem_elopAxioms hax
  have hc : (g - ax).support.card ≤ c + 2 :=
    (card_support_sub_le g ax).trans (Nat.add_le_add hcard cax)
  have hd : (g - ax).totalDegree ≤ 3 := totalDegree_sub_le hdeg dax
  exact ⟨_, by simpa only [Nat.add_assoc] using
      (hext.mem hax cax dax).sub (List.mem_cons_of_mem _ hmem) List.mem_cons_self hc hd,
    List.mem_cons_self, hc, hd⟩

/-- Unpack a `HeadExt` into the standard existential proof-extension tuple via `g = goal`. -/
private theorem HeadExt.toExistsEq {ls₀ : List (MvPolynomial (ELOPVar n) R)}
    {g goal : MvPolynomial (ELOPVar n) R} {len sz c : ℕ}
    (e : HeadExt ls₀ g len sz c) (heq : g = goal) {L S : ℕ}
    (hL : len = L) (hS : sz ≤ S) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧ goal ∈ ls' ∧
      ls'.length = ls₀.length + L ∧ PC.size ls' ≤ PC.size ls₀ + S ∧
      PC.degree ls' ≤ max (PC.degree ls₀) 3 :=
  let ⟨ls, hext, hmem, _, _⟩ := e
  ⟨ls, hext.1, hext.2.1, heq ▸ hmem, hL ▸ hext.2.2.1, hext.2.2.2.1.trans (by omega), hext.2.2.2.2⟩

/-- Download `ax ∈ elopAxioms n R` (`card ≤ 2`, `deg ≤ 2`), multiply by `embEx Sum.inl u v`,
and add `C s` times the product to the head in 3 lines. -/
private theorem HeadExt.addMulAx {ls₀ : List (MvPolynomial (ELOPVar n) R)}
    {g ax : MvPolynomial (ELOPVar n) R} {len sz c : ℕ} (h : HeadExt ls₀ g len sz c)
    (s : R) {u v : Fin n} (huv : u ≠ v) (hax : ax ∈ elopAxioms n R)
    (cax : ax.support.card ≤ 2) (dax : ax.totalDegree ≤ 2) :
    HeadExt ls₀ (g + C s * (embEx Sum.inl u v * ax))
      (len + 3) (sz + (4 + (c + 2))) (c + 2) := by
  obtain ⟨ls, hext, hmem, hcard, hdeg⟩ := h
  have hc : (g + C s * (embEx (R := R) Sum.inl u v * ax)).support.card ≤ c + 2 :=
    (card_support_add_le g _).trans <| Nat.add_le_add hcard
      ((card_support_C_mul_le s _).trans (card_support_embEx_mul_le _ huv cax))
  have hd : (g + C s * (embEx (R := R) Sum.inl u v * ax)).totalDegree ≤ 3 :=
    totalDegree_add_le hdeg ((totalDegree_C_mul_le s _).trans (totalDegree_embEx_mul_le _ huv dax))
  have e1 := (hext.mem hax cax (dax.trans (by omega))).mulEmbEx Sum.inl huv
    List.mem_cons_self cax (by omega)
  have hpf : PC.IsProof (elopAxioms n R)
      ((g + C s * (embEx (R := R) Sum.inl u v * ax)) :: embEx Sum.inl u v * ax :: ax :: ls) := by
    simpa only [map_one, one_mul] using
      e1.2.1.linear 1 s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) List.mem_cons_self
  exact ⟨_, ⟨e1.1.trans (List.subset_cons_self _ _), hpf,
      List.length_cons.trans ((congrArg (· + 1) e1.2.2.1).trans (by omega)),
      (PC.size_cons _ _).trans_le ((Nat.add_le_add hc e1.2.2.2.1).trans (by omega)),
      (PC.degree_cons _ _).trans_le (max_le (hd.trans (le_max_right _ _)) e1.2.2.2.2)⟩,
    List.mem_cons_self, hc, hd⟩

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
  have hLc {v : Fin n} (hv : k - 2 ≤ v.val) : (Lpoly (R := R) km1 v).support.card ≤ k :=
    (card_support_Lpoly_le (show 1 ≤ k - 1 by omega) (show k - 1 - 1 ≤ v.val by omega)).trans
      (show k - 1 + 1 ≤ k by omega)
  have h0 : HeadExt ls _ _ _ (2 * k + 3) :=
    ⟨_, (PCExt.refl hls 3).combineEmbT Sum.inl huv (ht u a huv) hLu hLv
      (hLc le_rfl) (hLc (by omega))
      ((Nat.add_le_add_right (totalDegree_Lpoly_le (R := R) km1 u) 1).trans (by omega))
      ((Nat.add_le_add_right (totalDegree_Lpoly_le (R := R) km1 a) 1).trans (by omega))
      (by omega), List.mem_cons_self,
      ((card_support_add_le _ _).trans <| Nat.add_le_add ((card_support_add_le _ _).trans <|
        Nat.add_le_add (support_neg (p := embT (W := ELOPVar n) (R := R) Sum.inl u a) ▸
          card_support_embT_le Sum.inl u a)
          (card_support_embEx_mul_le Sum.inl huv (hLc le_rfl)))
        (card_support_embEx_mul_le Sum.inl huv.symm (hLc (by omega)))).trans (by omega),
      by total_degree [totalDegree_embT_le, totalDegree_embEx_le, totalDegree_Lpoly_le]⟩
  refine ((h0.subAx hax_u_mem (card_and_deg_sub_mul_embEx (R := R) huv _ ⟨_, rfl⟩).1).subAx
    hax_v_mem (card_and_deg_sub_mul_embEx (R := R) huv.symm _ ⟨_, rfl⟩).1).toExistsEq ?_ rfl
      (by omega)
  simp only [Lpoly, embT, stateL, List.map_nil, List.sum_nil, sub_zero]
  rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset, hWu, hWv,
    Finset.sum_insert huA, Finset.sum_insert hvA]
  simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Helper: 12-line derivation of the single-element correction `t4` from `embQ Sum.inl x u a`. -/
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
      ls₂.length = ls₁.length + 12 ∧ PC.size ls₂ ≤ PC.size ls₁ + 49 ∧
      PC.degree ls₂ ≤ max (PC.degree ls₁) 3 := by
  intro kf km1 u t4_goal
  have huv : u ≠ a := Fin.ne_of_val_ne (show k - 2 ≠ a.val by omega)
  have hxu : x ≠ u := Fin.ne_of_val_ne (show x.val ≠ k - 2 by omega)
  have hxv : x ≠ a := Fin.ne_of_val_ne (by omega)
  obtain ⟨hmem_wu, hmem_wv, hmem_uk⟩ := (elop_ind_axioms_mem (R := R) hk4 hkn ha).2.2 x hxlt
  have ⟨cawu, dawu⟩ := card_and_deg_sub_mul_embEx (R := R) hxu
    (Sum.inr ⟨x, km1, u⟩) ⟨_, wAVar_eq_X x k hk4 hkn hxlt⟩
  have ⟨cawv, dawv⟩ := card_and_deg_sub_mul_embEx (R := R) hxv
    (Sum.inr ⟨x, km1, a⟩) ⟨_, wAVar_eq_X x k hk4 hkn hxlt⟩
  have h0 : HeadExt ls₁ (X (wAVarLit x k hk4 hkn hxlt) * embQ (R := R) Sum.inl x u a) _ _ 3 :=
    ⟨_, (PCExt.refl hpf₁ 3).mulX (wAVarLit x k hk4 hkn hxlt) hQm₁
        (card_support_embQ_le Sum.inl hxu hxv huv)
        ((Nat.add_le_add_right (totalDegree_embQ_le (R := R) Sum.inl x u a) 1).trans (by omega)),
      List.mem_cons_self,
      (card_support_X_mul_le _ _).trans (card_support_embQ_le Sum.inl hxu hxv huv),
      by total_degree [totalDegree_embQ_le]⟩
  refine ((((h0.addMulAx 1 huv hmem_wu cawu dawu).addMulAx
      1 huv.symm hmem_wv cawv dawv).addMulAx (-1) hxv hmem_wu cawu dawu).subAx
    hmem_uk (card_and_deg_sub_mul_embEx (R := R) hxv _ ⟨_, rfl⟩).1).toExistsEq ?_ rfl (by omega)
  simp only [map_one, map_neg, one_mul, neg_mul, t4_goal, embQ, ← wAVar_eq_X x k hk4 hkn hxlt]
  ring

/-- Helper: peeling loop over `A` in `extend_Lpoly_step` (`25` lines per element). -/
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
        ls'.length = ls₀.length + 25 * rem.length ∧
        PC.size ls' ≤ PC.size ls₀ + rem.length * (2 * k + 87) ∧
        PC.degree ls' ≤ max (PC.degree ls₀) 3 := by
  intro kf km1 u A rem
  obtain ⟨huv, huA, hvA, -⟩ := lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  induction rem with
  | nil => exact fun _ ls₀ _ _ _ _ hpf₀ hm₀ =>
    ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp, by omega⟩
  | cons x rem ih =>
    intro done ls₀ hrem hdone hlen hsub₀ hpf₀ hm₀
    have hxA : x ∈ A := hrem x List.mem_cons_self
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, hlen₁, hs₁, hd₁⟩ := extend_embQ hpf₀ Sum.inl hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_inl_mem_elop hxu huv hxv.symm) (embCyc_inl_mem_elop hxv huv.symm hxu.symm)
    obtain ⟨ls₂, hsub₂, hpf₂, ht4_m, hlen₂, hs₂, hd₂⟩ :=
      extend_Lpoly_peel_t4 hk4 hkn ha (Finset.mem_filter.mp hxA).2 hpf₁ hQm₁
    let nxt := stateL (R := R) kf km1 u a (x :: done) rem
    have cnxt : nxt.support.card ≤ 2 * k := (card_support_sub4_le _ _ _ _ _).trans <|
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_support_one_le_one
        (card_support_X_le_one _)) (card_support_X_le_one _))
        (card_support_listMap_sum_le _ 1 (x :: done) fun _ _ => card_support_X_le_one _))
        (card_support_listMap_sum_le _ 2 rem fun _ _ =>
          card_support_embEx_mul_zv_add_le huv km1)).trans <| by
        simp only [List.length_cons, one_mul] at hlen ⊢
        omega
    have dnxt : nxt.totalDegree ≤ 3 := totalDegree_sub4_le _ _ _ _ _ 3 (by total_degree)
      (by total_degree [zv]) (by total_degree [zv])
      (totalDegree_listMap_sum_le _ 3 _ fun _ _ => by total_degree [zv])
      (totalDegree_listMap_sum_le _ 3 _ fun _ _ => by total_degree [zv, totalDegree_embEx_le])
    obtain ⟨hrem', hdone', hlen', hsub'⟩ := lopPeel_cons_hyps hrem hdone hlen hsub₀ hsub₁ hsub₂
    obtain ⟨ls_f, hsub_f, hpf_f, hm_f, hlen_f, hs_f, hd_f⟩ := ih (x :: done) (nxt :: ls₂) hrem'
      hdone' hlen' hsub'
      ((by simp only [nxt, stateL, List.map_cons, List.sum_cons]
           ring : nxt = stateL kf km1 u a done (x :: rem) +
             (embEx Sum.inl u a * zv x km1 u + embEx Sum.inl a u * zv x km1 a - zv x kf a)) ▸
        isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) ht4_m) List.mem_cons_self
    simp only [List.length_cons, PC.size_cons, PC.degree_cons, Nat.add_mul] at hlen_f hs_f hd_f ⊢
    exact ⟨ls_f, hsub₁.trans (hsub₂.trans ((List.subset_cons_self _ _).trans hsub_f)), hpf_f,
      (by simp : (x :: rem).reverse ++ done = rem.reverse ++ (x :: done)) ▸ hm_f,
      by omega, by linarith, by omega⟩

/-- Inductive degree-3 step for `E-LOP_n`: derives `Lpoly ⟨k, _⟩ a` in degree `≤ 3`,
`9 + 25 * (k - 2)` lines, and size `≤ (9 * k + 25) + (k - 2) * (2 * k + 87)`. -/
private theorem extend_Lpoly_step {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (ELOPVar n) R)} (hls : PC.IsProof (elopAxioms n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls)
    (hLu : Lpoly (R := R) ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ ∈ ls)
    (hLv : Lpoly (R := R) ⟨k - 1, by omega⟩ a ∈ ls) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof (elopAxioms n R) ls' ∧
      Lpoly (R := R) ⟨k, by omega⟩ a ∈ ls' ∧
      ls'.length = ls.length + 9 + 25 * (k - 2) ∧
      PC.size ls' ≤ PC.size ls + (9 * k + 25) + (k - 2) * (2 * k + 87) ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  obtain ⟨huv, huA, hvA, _, _, hU, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 (u := (⟨k - 2, by omega⟩ : Fin n)) rfl ha
  obtain ⟨ls_s, hsub_s, hpf_s, hm_s, hlen_s, hs_s, hd_s⟩ :=
    extend_Lpoly_setup hk4 hkn ha hls ht hLu hLv
  obtain ⟨ls_e, hsub_e, hpf_e, hm_e, hlen_e, hs_e, hd_e⟩ :=
    extend_Lpoly_peel hk4 hkn ha ht (lopPrefixA n k).toList [] ls_s
      (fun _ hx => (lopPrefixA n k).mem_toList.mp hx) (fun _ h => by cases h)
      (by simpa only [List.length_nil, Nat.add_zero, Finset.length_toList] using hA_card)
      hsub_s hpf_s hm_s
  have hfin_eq : stateL (R := R) ⟨k, by omega⟩ ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ a
      ((lopPrefixA n k).toList.reverse ++ []) [] = Lpoly ⟨k, by omega⟩ a := by
    simp only [stateL, Lpoly, List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [(List.nodup_reverse.mpr (lopPrefixA n k).nodup_toList).sum_map_eq_sum_of_mem_iff
        (s := lopPrefixA n k) fun _ => by simp,
      hU, Finset.sum_insert (by simpa only [Finset.mem_insert, not_or] using ⟨huv.symm, hvA⟩),
      Finset.sum_insert huA]
    ring
  rw [Finset.length_toList, hA_card] at hlen_e hs_e
  exact ⟨ls_e, hsub_s.trans hsub_e, hpf_e, hfin_eq ▸ hm_e, by omega, by linarith, by omega⟩

/-- Helper: single base `k = 3` derivation of `Lpoly ⟨3, _⟩ a` in `24` lines and size `≤ 116`. -/
private theorem elop_step1_base_one (hn : 3 ≤ n) {a : Fin n} (ha2 : 2 ≤ a.val)
    {ls_a : List (MvPolynomial (ELOPVar n) R)} (hpf_a : PC.IsProof (elopAxioms n R) ls_a)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls_a) (hd_a : PC.degree ls_a ≤ 3) :
    ∃ ls_b, ls_a ⊆ ls_b ∧ PC.IsProof (elopAxioms n R) ls_b ∧
      Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls_b ∧
      ls_b.length ≤ ls_a.length + 25 ∧ PC.size ls_b ≤ PC.size ls_a + 116 ∧
      PC.degree ls_b ≤ 3 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let k3 : Fin (n + 1) := ⟨3, by omega⟩
  obtain ⟨h01, h0a, h1a⟩ := lopThree_ne hn ha2
  obtain ⟨ls_b, hsub_b, hpf_b, hS3_m, hlen_b, hs_b, hd_b⟩ := extend_embS3 hpf_a Sum.inl
    h01 h0a h1a (ht z0 z1 h01) (ht z0 a h0a) (ht z1 a h1a)
    (embCyc_inl_mem_elop h01 h1a h0a.symm) (embCyc_inl_mem_elop h0a h1a.symm h01.symm)
  have hmem {q : MvPolynomial (ELOPVar n) R} (hq : q ∈
      [zv z0 k3 a - embEx Sum.inl z0 z1 * embEx Sum.inl z0 a,
       zv z1 k3 a - embEx Sum.inl z1 z0 * embEx Sum.inl z1 a,
       zv a k3 a - embEx Sum.inl a z0 * embEx Sum.inl a z1]) : q ∈ elopAxioms n R :=
    List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <| by
      simpa only [hn, ↓reduceDIte, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] using ⟨a, ha2, hq⟩
  have ce {x y z : Fin n} (h : x ≠ y) :=
    card_support_embEx_mul_le (W := ELOPVar n) (R := R) Sum.inl h
      (card_support_embEx_le (W := ELOPVar n) (R := R) Sum.inl x z)
  have h0 : HeadExt ls_b (embS3 (R := R) Sum.inl z0 z1 a) 0 0 4 :=
    ⟨ls_b, PCExt.refl hpf_b 3, hS3_m, (card_support_sub_le _ _).trans <| Nat.add_le_add
      ((card_support_sub_le _ _).trans <| Nat.add_le_add ((card_support_sub_le _ _).trans <|
        Nat.add_le_add card_support_one_le_one (ce h01)) (ce h01.symm)) (ce h0a.symm),
      (PC.degree_le_iff.mp hd_b _ hS3_m).trans (by omega)⟩
  have cax {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) :
      (zv (R := R) x k3 a - embEx Sum.inl x y * embEx Sum.inl x z).support.card ≤ 2 :=
    (card_and_deg_sub_mul_embEx hxz _ ⟨_, embEx_eq_X _ hxy⟩).1
  obtain ⟨ls_c, hsub_c, hpf_c, hm_c, hlen_c, hs_c, hd_c⟩ :=
    (((h0.subAx (hmem (by simp [z0, z1])) (cax h01 h0a)).subAx
      (hmem (by simp [z0, z1])) (cax h01.symm h1a)).subAx
      (hmem (by simp [z0, z1])) (cax h0a.symm h1a.symm)).toExistsEq (goal := Lpoly k3 a) (S := 30)
      (by
        rw [Lpoly, show lopPrefixSet n k3.val a = {z0, z1, a} from lopPrefixSet_three hn a,
          Finset.sum_insert (by simp [z0, z1, h01, h0a]), Finset.sum_pair h1a, embS3]
        ring) rfl (by omega)
  exact ⟨ls_c, hsub_b.trans hsub_c, hpf_c, hm_c, by omega, by omega, by omega⟩

/-- Helper deriving all base `k = 3` polynomials `Lpoly ⟨3, _⟩ a` for `E-LOP_n`. -/
private theorem elop_step1_base (hn : 3 ≤ n)
    {ls₀ : List (MvPolynomial (ELOPVar n) R)} (hpf₀ : PC.IsProof (elopAxioms n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) Sum.inl i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (elopAxioms n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls₁) ∧
      ls₁.length ≤ ls₀.length + 25 * (n - 2) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 116 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hlen₁, hs₁, hd₁⟩ := extend_for_finRange_ge (m := 2) (l := 25)
    (c := 116) (d := 3) (by omega) (fun a ls => Lpoly (R := R) ⟨3, by omega⟩ a ∈ ls)
    (fun hsub h => hsub h) hpf₀ fun a ha2 ls hsub hpf hd =>
      let ⟨ls', hsub', hpf', hm', hlen', hs', hd'⟩ :=
        elop_step1_base_one hn ha2 hpf (fun i j hij => hsub (ht₀ i j hij)) (by omega)
      ⟨ls', hsub', hpf', hm', hlen', hs', hd'.trans (le_max_right _ _)⟩
  exact ⟨ls₁, hsub₁, hpf₁, hm₁, by linarith, by linarith, by omega⟩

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
          ∑ k ∈ Finset.Ico 4 (m + 4), (n + 1 - k) * (9 + 25 * (k - 2)) ∧
        PC.size ls₂ ≤ PC.size ls₁ +
          ∑ k ∈ Finset.Ico 4 (m + 4),
            (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 87)) ∧
        PC.degree ls₂ ≤ 3 := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨ls₁, List.Subset.refl _, hpf₁, hL1, by simp, by simp, hd₁⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hLp, hlen_p, hs_p, hd_p⟩ := ihm (by omega)
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, hlen_n, hs_n, hd_n⟩ := extend_for_finRange_ge (m := m + 3)
      (l := 9 + 25 * (m + 4 - 2)) (c := (9 * (m + 4) + 25) + (m + 4 - 2) * (2 * (m + 4) + 87))
      (d := 3) (by omega) (fun a ls => Lpoly (R := R) ⟨m + 4, by omega⟩ a ∈ ls)
      (fun hsub h => hsub h) hpf_p fun a haK ls hsub hpf _ =>
        (extend_Lpoly_step (k := m + 4) (by omega) (by omega) haK hpf
          (fun i j hij => hsub (hsub_p (hsub₁ (ht₀ i j hij))))
          (hsub (hLp ⟨m + 2, by omega⟩ le_rfl)) (hsub (hLp a (by omega)))).elim
          fun ls' ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨ls', h1, h2, h3, by omega, by omega, h6⟩
    rw [show n - (m + 3) = n + 1 - (m + 4) by omega] at hlen_n hs_n
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4),
      Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4)]
    exact ⟨ls_n, hsub_p.trans hsub_n, hpf_n, fun a ha => hm_n a (by omega),
      by omega, by omega, by omega⟩

/-- Helper: arithmetic bounds `< 5 * n ^ 3` lines and `≤ n ^ 4 + 30 * n ^ 3` size for `E-LOP_n`. -/
private theorem elop_line_and_size_bounds {n L S : ℕ} (hn : 3 ≤ n)
    (hL : L ≤ n ^ 2 + 25 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * (9 + 25 * (k - 2))) + 2 * n)
    (hS : S ≤ 2 * n ^ 2 + 116 * (n - 2) +
      (∑ k ∈ Finset.Ico 4 (n + 1),
        (n + 1 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 87))) + n * (n + 2)) :
    L < 5 * n ^ 3 ∧ S ≤ n ^ 4 + 30 * n ^ 3 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 3 r] at hL hS ⊢
  rw [show r + 3 - 2 = r + 1 by omega] at hL hS
  have hstep (f : ℕ → ℕ) (m : ℕ) : ∑ k ∈ Finset.Ico 4 (m + 5), (m + 5 - k) * f k =
      (∑ k ∈ Finset.Ico 4 (m + 4), (m + 4 - k) * f k) + (∑ k ∈ Finset.Ico 4 (m + 4), f k) +
        f (m + 4) := by
    rw [Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4), show m + 5 - (m + 4) = 1 by omega,
      one_mul, ← Finset.sum_add_distrib]
    exact congrArg (· + f (m + 4)) <| Finset.sum_congr rfl fun k hk => by
      have := (Finset.mem_Ico.mp hk).2
      rw [show m + 5 - k = (m + 4 - k) + 1 by omega, add_mul, one_mul]
  have hFG : ∀ m, (2 * (∑ k ∈ Finset.Ico 4 (m + 4), (9 + 25 * (k - 2))) = m * (25 * m + 93)) ∧
      (6 * (∑ k ∈ Finset.Ico 4 (m + 4), (m + 4 - k) * (9 + 25 * (k - 2))) =
        m * (m + 1) * (25 * m + 152)) ∧
      (∑ k ∈ Finset.Ico 4 (m + 4), (m + 4 - k) * ((9 * k + 25) + (k - 2) * (2 * k + 87)) ≤
        m ^ 4 + 40 * m ^ 3 + 260 * m ^ 2 + 251 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hh := Finset.sum_le_card_nsmul (Finset.Ico 4 (m + 4))
        (fun k => 9 * k + 25 + (k - 2) * (2 * k + 87)) (2 * (m + 3) ^ 2 + 92 * (m + 3))
        fun k hk => by
          have := Finset.mem_Ico.mp hk
          nlinarith [Nat.sub_add_cancel (show 2 ≤ k by omega)]
      simp only [Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel] at hh
      exact ⟨by rw [Finset.sum_Ico_succ_top (by omega : 4 ≤ m + 4)]
                nlinarith [ihm.1, show m + 4 - 2 = m + 2 by omega],
             by rw [hstep]
                nlinarith [ihm.1, ihm.2.1, show m + 4 - 2 = m + 2 by omega],
             by rw [hstep]
                nlinarith [ihm.2.2, show m + 4 - 2 = m + 2 by omega]⟩
  obtain ⟨_, hFn, hGn⟩ := hFG r
  exact ⟨by nlinarith [Nat.zero_le (r ^ 3)], by nlinarith [Nat.zero_le (r ^ 4)]⟩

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
  let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let an : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨ls_f, _, hpf_f, h1_f, hlen_f, hs_f, hd_f⟩ := extend_cancel_sum (d := 1)
    (fun i : Fin n => zv (R := R) i kn an)
    (fun i => List.mem_append_right _ (by simpa [show 1 ≤ n by omega] using ⟨i, rfl⟩))
    (fun _ => card_support_X_le_one _) (fun _ => totalDegree_X_le _) (List.finRange n) hpf₂
    ((by
        rw [Lpoly, (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff (s := lopPrefixSet n kn.val an)
          fun i => by
            simp only [List.mem_finRange, mem_lopPrefixSet, kn, an, Fin.ext_iff, true_iff]
            omega] : Lpoly (R := R) kn an = 1 - ((List.finRange n).map fun i => zv i kn an).sum) ▸
      (Fin.ext (show n - 3 + 3 = n by omega) : (⟨n - 3 + 3, by omega⟩ : _) = kn) ▸
        hL₂ an (show n - 3 + 2 ≤ n - 1 by omega))
  rw [show n - 3 + 4 = n + 1 by omega] at hlen₂ hs₂
  rw [List.length_finRange] at hlen_f hs_f
  obtain ⟨hlen_lt, hsize_le⟩ :=
    elop_line_and_size_bounds (L := ls_f.length) (S := PC.size ls_f) hn (by omega) (by omega)
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm (by omega)
    (PC.elop_degree_ge_three R hn ⟨ls_f, hpf_f.mono (List.subset_append_left _ _), h1_f, le_rfl⟩),
    hlen_lt, hsize_le⟩

end ELOPSystem

end Cslib.Logic.PL
