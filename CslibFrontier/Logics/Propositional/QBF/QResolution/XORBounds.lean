/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.QBF.QResolution.Defs
import CslibFrontier.Computability.DecisionTree.InnerProduct
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Logics.Propositional.QBF.QResolution.Soundness
import CslibFrontier.Logics.Propositional.QBF.QResolution.Strategy

/-!
# Exponential `QU-Resolution` lower bounds on `QParity_n` and `QDotProduct_n`

Formalizes the unconditional `2 ^ Ω(n)` `QU-Resolution` lower bounds of
[BeyersdorffChewJanota2019]:

* `QParity_n` (`qParityPCNF`, `qParityPCNF_wellFormed`, `qParityPCNF_eval_false`,
  `qParity_quRes_lowerBound`): `2 ^ (n / 8) ≤ 9 * s` via `ClauseDecisionList` strategy extraction
  and a random-restriction counting argument against parity.
* `QDotProduct_n` (`qDotProductPCNF`, `qDotProductPCNF_wellFormed`, `qDotProductPCNF_eval_false`,
  `qDotProduct_quRes_lowerBound`): `2 ^ n ≤ (s + 1) ^ 2` via `ClauseDecisionList` extraction and
  compilation to `Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct`.

## Main definitions

* `Cslib.Logic.PL.QBF.QParityVar`, `Cslib.Logic.PL.QBF.qParityMatrix`,
  `Cslib.Logic.PL.QBF.qParityPCNF`: the `QParity_n` prenex CNF family.
* `Cslib.Logic.PL.QBF.QDotVar`, `Cslib.Logic.PL.QBF.qDotProductMatrix`,
  `Cslib.Logic.PL.QBF.qDotProductPCNF`: the `QDotProduct_n` prenex CNF family.

## Main results

* `Cslib.Logic.PL.QBF.qParity_quRes_lowerBound`: `2 ^ (n / 8) ≤ 9 * s` for `QU-Resolution` on
  `qParityPCNF n`.
* `Cslib.Logic.PL.QBF.qDotProduct_quRes_lowerBound`: `2 ^ n ≤ (s + 1) ^ 2` for `QU-Resolution` on
  `qDotProductPCNF n`.

## References

* [O. Beyersdorff, L. Chew, M. Janota, *New Resolution-Based QBF Calculi and Their Proof
  Complexity*][BeyersdorffChewJanota2019]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

/-! ### Shared Tseitin XOR-chain lemmas -/

private theorem xor_clauses_iff {V : Type*} (τ : V → Bool) (a b c : V) :
    CNF.eval τ
        [ [(a, false), (b, false), (c, false)], [(a, false), (b, true), (c, true)],
          [(a, true), (b, false), (c, true)], [(a, true), (b, true), (c, false)] ] = true ↔
      τ c = (τ a ^^ τ b) := by
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases τ a <;> cases τ b <;> cases τ c <;> decide

private theorem ne_clauses_iff {V : Type*} (τ : V → Bool) (a b : V) :
    CNF.eval τ [[(a, true), (b, true)], [(a, false), (b, false)]] = true ↔ τ b = !(τ a) := by
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases τ a <;> cases τ b <;> decide

private theorem prefixBitSum_succ {n : ℕ} (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1), f i) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i) ^^ f ⟨k, hk⟩) := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hs : Finset.univ.filter (fun i : Fin n => i.val < k + 1) = insert ⟨k, hk⟩ s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s]
    omega
  rw [hs, Finset.sum_insert (by simp [s] : (⟨k, hk⟩ : Fin n) ∉ s), Bool.add_eq_xor, Bool.xor_comm]

private theorem xorChain_clauses_eval_true {V : Type*} {n : ℕ} (τ : V → Bool)
    (t : Fin (n + 1) → V) (u : Fin n → V) (z : V) (f : Fin n → Bool)
    (ht : ∀ k : Fin (n + 1), τ (t k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), f i)
    (hu : ∀ i : Fin n, τ (u i) = f i)
    (hz : τ z = !(∑ i : Fin n, f i)) :
    CNF.eval τ [[(t 0, false)]] = true ∧
    (∀ i : Fin n, CNF.eval τ
      [ [(t i.castSucc, false), (u i, false), (t i.succ, false)],
        [(t i.castSucc, false), (u i, true), (t i.succ, true)],
        [(t i.castSucc, true), (u i, false), (t i.succ, true)],
        [(t i.castSucc, true), (u i, true), (t i.succ, false)] ] = true) ∧
    CNF.eval τ [[(t (Fin.last n), true), (z, true)], [(t (Fin.last n), false), (z, false)]] =
      true := by
  have hlast : τ (t (Fin.last n)) = ∑ i : Fin n, f i := by
    rw [ht (Fin.last n), Fin.val_last, Finset.filter_true_of_mem fun i _ => i.isLt]
  refine ⟨?_, fun i => (xor_clauses_iff τ _ _ _).2 ?_, (ne_clauses_iff τ _ _).2 (hlast.symm ▸ hz)⟩
  · have ht0 : τ (t 0) = false := by
      rw [ht 0, Fin.val_zero, Finset.filter_false_of_mem fun i _ => Nat.not_lt_zero i.val]
      rfl
    simp [ht0]
  · rw [ht i.succ, ht i.castSucc, hu i, Fin.val_succ, Fin.val_castSucc]
    exact prefixBitSum_succ f i.val i.isLt

private theorem xorChain_eval_last {V : Type*} {n : ℕ} (τ : V → Bool)
    (t : Fin (n + 1) → V) (u : Fin n → V) (z : V) (f : Fin n → Bool)
    (h0 : CNF.eval τ [[(t 0, false)]] = true)
    (hxor : ∀ i : Fin n, CNF.eval τ
      [ [(t i.castSucc, false), (u i, false), (t i.succ, false)],
        [(t i.castSucc, false), (u i, true), (t i.succ, true)],
        [(t i.castSucc, true), (u i, false), (t i.succ, true)],
        [(t i.castSucc, true), (u i, true), (t i.succ, false)] ] = true)
    (hz : CNF.eval τ [[(t (Fin.last n), true), (z, true)], [(t (Fin.last n), false), (z, false)]] =
      true)
    (hu : ∀ i : Fin n, τ (u i) = f i) :
    τ (t (Fin.last n)) = (∑ i : Fin n, f i) ∧ τ z = !(∑ i : Fin n, f i) := by
  have ht0 : τ (t 0) = false := by simpa using h0
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      τ (t ⟨k, Nat.lt_succ_of_le hk⟩) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.filter_false_of_mem fun i _ => Nat.not_lt_zero i.val]
      exact ht0
    | succ k ih =>
      intro hk
      have hs := (xor_clauses_iff τ _ _ _).1 (hxor ⟨k, hk⟩)
      simp only [Fin.succ_mk, Fin.castSucc_mk, hu] at hs
      rw [hs, ih (Nat.le_of_lt hk), prefixBitSum_succ]
  have hlast : τ (t (Fin.last n)) = ∑ i : Fin n, f i := by
    simpa [Fin.last, Finset.filter_true_of_mem fun (i : Fin n) _ => i.isLt] using hind n le_rfl
  exact ⟨hlast, hlast ▸ (ne_clauses_iff τ _ _).1 hz⟩

/-! ### `QParity_n` -/

section QParity

/-- Variables of the `QParity_n` PCNF formula: inputs `x i`, universal bit `z`, and Tseitin parity
wires `t 0, ..., t n`. -/
inductive QParityVar (n : ℕ) : Type
  | x (i : Fin n)
  | z
  | t (i : Fin (n + 1))
  deriving DecidableEq

/-- Tseitin clauses enforcing `t (i + 1) = t i ^^ x i` and `t 0 = false`, `t n ≠ z`. -/
@[expose] def qParityMatrix (n : ℕ) : CNF (QParityVar n) :=
  [[(QParityVar.t 0, false)]] ++
    ((List.finRange n).flatMap fun i =>
    ( [ [(QParityVar.t i.castSucc, false), (QParityVar.x i, false), (QParityVar.t i.succ, false)],
        [(QParityVar.t i.castSucc, false), (QParityVar.x i, true), (QParityVar.t i.succ, true)],
        [(QParityVar.t i.castSucc, true), (QParityVar.x i, false), (QParityVar.t i.succ, true)],
        [(QParityVar.t i.castSucc, true), (QParityVar.x i, true), (QParityVar.t i.succ, false)] ] :
        CNF (QParityVar n))) ++
    [ [(QParityVar.t (Fin.last n), true), (QParityVar.z, true)],
      [(QParityVar.t (Fin.last n), false), (QParityVar.z, false)] ]

/-- `QParity_n`: `∃ x₁ ... xₙ ∀ z ∃ t₀ ... tₙ` asserting that `z ≠ ⨁ᵢ xᵢ`. False for every `n`,
yet requires `2 ^ Ω(n)` lines in `QU-Resolution`. -/
@[expose] def qParityPCNF (n : ℕ) : PCNF (QParityVar n) where
  pref := [(true, List.ofFn QParityVar.x), (false, [.z]), (true, List.ofFn QParityVar.t)]
  matrix := qParityMatrix n

/-- `qParityPCNF n` is well-formed for every `n`. -/
theorem qParityPCNF_wellFormed (n : ℕ) : (qParityPCNF n).WellFormed := by
  constructor
  · simp only [PCNF.prefVars, qParityPCNF, PCNF.prefVarsList_cons, PCNF.prefVarsList_nil,
      List.append_nil, List.singleton_append]
    refine List.Nodup.append (List.nodup_ofFn_ofInjective fun _ _ h => by injection h)
      (List.Nodup.cons (by simp [List.mem_ofFn])
        (List.nodup_ofFn_ofInjective fun _ _ h => by injection h)) fun _ ha hb => ?_
    obtain ⟨_, rfl⟩ := List.mem_ofFn.1 ha
    rcases List.mem_cons.1 hb with h | h
    · cases h
    · obtain ⟨_, h⟩ := List.mem_ofFn.1 h
      cases h
  · intro v _
    simp only [PCNF.prefVars, qParityPCNF, PCNF.prefVarsList_cons, PCNF.prefVarsList_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn]
    cases v <;> simp

private def parityAssign {n : ℕ} (x : Fin n → Bool) : QParityVar n → Bool
  | .x i => x i
  | _ => false

private def parityCanon {n : ℕ} (x : Fin n → Bool) : QParityVar n → Bool
  | .x i => x i
  | .z => !(Cslib.parity n x)
  | .t k => Cslib.parityOn (Finset.univ.filter fun i : Fin n => i.val < k.val) x

private theorem qParityMatrix_eval_canonical (n : ℕ) (x : Fin n → Bool) :
    (qParityMatrix n).eval (parityCanon x) = true := by
  obtain ⟨h0, hsteps, hlast⟩ := xorChain_clauses_eval_true (parityCanon x) QParityVar.t QParityVar.x
    QParityVar.z x (fun _ => by simp only [parityCanon, Cslib.parityOn_eq_sum]) (fun _ => rfl)
    (by simp only [parityCanon, Cslib.parity, Cslib.parityOn_eq_sum])
  simp only [qParityMatrix, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, forall_true_left]
  exact ⟨⟨h0, hsteps⟩, hlast⟩

private theorem qParityMatrix_eval_eq_true_iff_last (n : ℕ) (τ : QParityVar n → Bool) :
    (qParityMatrix n).eval τ = true →
    τ (QParityVar.t (Fin.last n)) = Cslib.parity n (fun i => τ (QParityVar.x i)) ∧
      τ (QParityVar.z) = !(Cslib.parity n (fun i => τ (QParityVar.x i))) := by
  intro heval
  simp only [qParityMatrix, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, forall_true_left] at heval
  simpa only [Cslib.parity, Cslib.parityOn_eq_sum] using
    xorChain_eval_last τ QParityVar.t QParityVar.x QParityVar.z (fun i => τ (.x i))
      heval.1.1 heval.1.2 heval.2 (fun _ => rfl)

/-- `qParityPCNF n` evaluates to `false` for every `n`. -/
theorem qParityPCNF_eval_false (n : ℕ) : (qParityPCNF n).toQBF.eval (fun _ => false) = false :=
  PCNF.eval_toQBF_eq_false_of_threeBlock rfl (qParityPCNF_wellFormed n).1
    (fun σ => Cslib.parity n fun i => σ (.x i))
    (fun _ _ h => congrArg (Cslib.parity n) (funext fun i => h _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
    fun τ hmat => by
      rw [(qParityMatrix_eval_eq_true_iff_last n τ hmat).2]
      exact Bool.not_ne_self _

private def rhoFree {n : ℕ} (ρ : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = 0

private def rhoFixed {n : ℕ} (ρ : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i ≠ 0

private def clauseXVars {n : ℕ} (c : Clause (QParityVar n)) : Finset (Fin n) :=
  (c.filterMap fun l => match l.1 with | .x i => some i | _ => none).toFinset

private def clauseKilledByRho {n : ℕ} (ρ : Fin n → Fin 3) (c : Clause (QParityVar n)) : Bool :=
  c.any fun l =>
    match l.1 with
    | .x i => ρ i == (if l.2 then 2 else 1)
    | _ => false

private theorem clauseKilledByRho_eq_true_iff {n : ℕ} (ρ : Fin n → Fin 3)
    (c : Clause (QParityVar n)) :
    clauseKilledByRho ρ c = true ↔
      ∃ (i : Fin n) (b : Bool), (QParityVar.x i, b) ∈ c ∧ ρ i = (if b then 2 else 1) := by
  simp only [clauseKilledByRho, List.any_eq_true]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hval⟩
    cases v with
    | x i => exact ⟨i, b, hmem, beq_iff_eq.1 hval⟩
    | z | t _ => simp at hval
  · rintro ⟨i, b, hmem, hval⟩
    exact ⟨(QParityVar.x i, b), hmem, beq_iff_eq.2 hval⟩

private def extendsRho {n : ℕ} (ρ : Fin n → Fin 3) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, (ρ i = 1 → x i = false) ∧ (ρ i = 2 → x i = true)

private theorem card_fin3_ne (a : Fin 3) : Fintype.card {v : Fin 3 // v ≠ a} = 2 := by
  fin_cases a <;> decide

private theorem card_fin3_forbid {n : ℕ} (S : Finset (Fin n)) (forbid : Fin n → Fin 3) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 => ∀ i ∈ S, ρ i ≠ forbid i).card =
      2 ^ S.card * 3 ^ (n - S.card) := by
  classical
  let e : {ρ : Fin n → Fin 3 // ∀ i ∈ S, ρ i ≠ forbid i} ≃
      ((i : S) → {v : Fin 3 // v ≠ forbid i.val}) × ((j : {j : Fin n // j ∉ S}) → Fin 3) :=
    { toFun := fun ⟨ρ, hρ⟩ => (fun i => ⟨ρ i.val, hρ i.val i.property⟩, fun j => ρ j.val)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).val else g ⟨i, hi⟩,
          fun i hi => by
            simp only [hi, ↓reduceDIte]
            exact (f ⟨i, hi⟩).property⟩
      left_inv := fun ⟨ρ, _⟩ => by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f, g⟩ => by
        ext i <;> simp [i.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
  have hprod : (∏ i : S, Fintype.card {v : Fin 3 // v ≠ forbid i.val}) = 2 ^ S.card := by
    simp only [card_fin3_ne, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hcompl := Fintype.card_subtype_compl (fun j : Fin n => j ∈ S)
  rw [Fintype.card_fin, Fintype.card_coe] at hcompl
  rw [hprod, hcompl]

private theorem three_mul_sum_rhoFixed (n : ℕ) (hn : 1 ≤ n) :
    3 * ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card = 2 * n * 3 ^ n := by
  have hsum : ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card = n * (2 * 3 ^ (n - 1)) := by
    calc ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card
        = ∑ ρ : Fin n → Fin 3, ∑ i : Fin n, if ρ i ≠ 0 then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => by simp [rhoFixed, Finset.card_filter]
      _ = ∑ i : Fin n, (Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i ≠ 0).card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by simp [Finset.card_filter]
      _ = ∑ _i : Fin n, 2 * 3 ^ (n - 1) := Finset.sum_congr rfl fun i _ => by
          simpa [Finset.card_singleton] using card_fin3_forbid ({i} : Finset (Fin n)) (fun _ => 0)
      _ = n * (2 * 3 ^ (n - 1)) := by simp
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hsum]
  calc 3 * (n * (2 * 3 ^ (n - 1))) = 2 * n * (3 * 3 ^ (n - 1)) := by ring
    _ = 2 * n * 3 ^ n := by rw [hpow]

private theorem card_goodFree_bound {n : ℕ} (hn : 8 ≤ n) :
    3 ^ n ≤ 9 * (Finset.univ.filter fun ρ : Fin n → Fin 3 =>
      2 * (n / 8) < (rhoFree ρ).card).card := by
  let r := 2 * (n / 8)
  let goodFree := Finset.univ.filter fun ρ : Fin n → Fin 3 => r < (rhoFree ρ).card
  let badFree := Finset.univ \ goodFree
  have hsum_bad : (n - r) * badFree.card ≤ ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card := by
    calc (n - r) * badFree.card = ∑ _ρ ∈ badFree, (n - r) := by simp [Nat.mul_comm]
      _ ≤ ∑ ρ ∈ badFree, (rhoFixed ρ).card := Finset.sum_le_sum fun ρ hρ => by
          simp only [badFree, Finset.mem_sdiff, Finset.mem_univ, true_and, goodFree,
            Finset.mem_filter, not_lt] at hρ
          have htot : (rhoFree ρ).card + (rhoFixed ρ).card = n := by
            simpa only [rhoFree, rhoFixed, Finset.card_univ, Fintype.card_fin] using
              Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
                (p := fun i => ρ i = 0)
          omega
      _ ≤ ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsub : goodFree ⊆ Finset.univ := Finset.filter_subset _ _
  have hbad_card : badFree.card = 3 ^ n - goodFree.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hmark : 9 * n * badFree.card ≤ 8 * n * 3 ^ n :=
    (Nat.mul_le_mul_right badFree.card (by omega : 9 * n ≤ 12 * (n - r))).trans <|
      calc 12 * (n - r) * badFree.card = 4 * (3 * ((n - r) * badFree.card)) := by ring
        _ ≤ 4 * (3 * ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 3 hsum_bad)
        _ = 8 * n * 3 ^ n := by
            rw [three_mul_sum_rhoFixed n (by omega)]
            ring
  have h9bad : 9 * badFree.card ≤ 8 * 3 ^ n :=
    Nat.le_of_mul_le_mul_right (by nlinarith) (by omega : 0 < n)
  have hgood_le : goodFree.card ≤ 3 ^ n := by
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using Finset.card_le_card hsub
  rw [hbad_card, Nat.mul_sub_left_distrib] at h9bad
  exact (by omega : 3 ^ n ≤ 9 * goodFree.card)

private theorem card_not_killed_le {n r : ℕ} (c : Clause (QParityVar n))
    (hc : r ≤ (clauseXVars c).card) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ c = false).card ≤
      2 ^ r * 3 ^ (n - r) := by
  classical
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hc
  let forbid (i : Fin n) : Fin 3 :=
    if h : ∃ b : Bool, (QParityVar.x i, b) ∈ c then if Classical.choose h then 2 else 1 else 0
  have hsub : (Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ c = false) ⊆
      (Finset.univ.filter fun ρ : Fin n → Fin 3 => ∀ i ∈ S, ρ i ≠ forbid i) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro i hiS heq
    have hi_c := hS_sub hiS
    simp only [clauseXVars, List.mem_toFinset, List.mem_filterMap] at hi_c
    rcases hi_c with ⟨⟨v, b⟩, hmem, hsome⟩
    cases v with
    | x i' =>
      obtain rfl : i' = i := Option.some.inj hsome
      have hex : ∃ b' : Bool, (QParityVar.x i', b') ∈ c := ⟨b, hmem⟩
      exact Bool.noConfusion (((clauseKilledByRho_eq_true_iff ρ c).2
        ⟨i', Classical.choose hex, Classical.choose_spec hex,
          by simpa only [forbid, hex, ↓reduceDIte] using heq⟩).symm.trans hρ)
    | z | t _ => simp at hsome
  exact (Finset.card_le_card hsub).trans (hS_card ▸ (card_fin3_forbid S forbid).le)

private theorem extendsRho_update_free {n : ℕ} {ρ : Fin n → Fin 3} {x : Fin n → Bool}
    {j : Fin n} (hx : extendsRho ρ x) (hj : j ∈ rhoFree ρ) :
    extendsRho ρ (Function.update x j (!x j)) := fun i => by
  by_cases hij : i = j
  · subst hij
    simp only [rhoFree, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · simpa [hij] using hx i

private theorem parity_const_update_false {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b : Bool)
    (h0 : b = Cslib.parity n x) (h1 : b = Cslib.parity n (Function.update x j (!x j))) : False := by
  have hpar := Cslib.parity_update_not x j
  rw [← h0, ← h1] at hpar
  cases b <;> simp at hpar

private theorem clauseDL_ne_parity_of_rho {n : ℕ} (ρ : Fin n → Fin 3)
    (hfree : 0 < (rhoFree ρ).card) :
    ∀ (rs : List (Clause (QParityVar n) × Bool)) (d₀ : Bool),
      (∀ rule ∈ rs,
        (clauseXVars rule.1).card < (rhoFree ρ).card ∨ clauseKilledByRho ρ rule.1 = true) →
      (∀ rule ∈ rs, ∀ l ∈ rule.1, ∃ i : Fin n, l.1 = QParityVar.x i) →
      (∀ x : Fin n → Bool, extendsRho ρ x →
        evalClauseDL ⟨rs, d₀⟩ (parityAssign x) = Cslib.parity n x) →
      False
  | [], d₀, _, _, heq => by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hfree
    let x₀ : Fin n → Bool := fun i => decide (ρ i = 2)
    have hx₀ : extendsRho ρ x₀ := fun i => ⟨fun h1 => by simp [x₀, h1], fun h2 => by simp [x₀, h2]⟩
    exact parity_const_update_false x₀ j d₀
      (by simpa [evalClauseDL] using heq x₀ hx₀)
      (by simpa [evalClauseDL] using heq _ (extendsRho_update_free hx₀ hj))
  | rule :: rest, d₀, hprops, hxvars, heq => by
    have hdead (x : Fin n → Bool) (hx : extendsRho ρ x) :
        rule.1.eval (parityAssign x) = true := by_contra fun hnf => by
      have hfalse := Bool.eq_false_of_not_eq_true hnf
      rcases hprops rule List.mem_cons_self with hlt_v | hkill
      · obtain ⟨j, hj⟩ : (rhoFree ρ \ clauseXVars rule.1).Nonempty :=
          Finset.nonempty_of_ne_empty fun hem => by
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hem)
            omega
        obtain ⟨hj_free, hj_not_in⟩ := Finset.mem_sdiff.1 hj
        let x' := Function.update x j (!x j)
        have heval_x' : rule.1.eval (parityAssign x') = false := Bool.eq_false_iff.2 fun ht => by
          obtain ⟨⟨lv, lb⟩, hl_mem, hl_eval⟩ := List.any_eq_true.1 ht
          obtain ⟨i, rfl⟩ := hxvars rule List.mem_cons_self (lv, lb) hl_mem
          have hij : i ≠ j := fun h => hj_not_in (h ▸ List.mem_toFinset.2
            (List.mem_filterMap.2 ⟨(.x i, lb), hl_mem, rfl⟩))
          exact Bool.noConfusion ((List.any_eq_true.2 ⟨(.x i, lb), hl_mem,
            by simpa [parityAssign, Literal.eval, x', hij] using hl_eval⟩).symm.trans hfalse)
        exact parity_const_update_false x j rule.2
          (by simpa [evalClauseDL, hfalse] using heq x hx)
          (by simpa [evalClauseDL, heval_x'] using heq x' (extendsRho_update_free hx hj_free))
      · obtain ⟨i, b, hmem, hρi⟩ := (clauseKilledByRho_eq_true_iff ρ rule.1).1 hkill
        have hxb : x i = b := by cases b <;> [exact (hx i).1 hρi; exact (hx i).2 hρi]
        exact Bool.noConfusion ((List.any_eq_true.2
          ⟨(.x i, b), hmem, by simp [parityAssign, Literal.eval, hxb]⟩).symm.trans hfalse)
    exact clauseDL_ne_parity_of_rho ρ hfree rest d₀
      (fun r' hr' => hprops r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hxvars r' (List.mem_cons_of_mem _ hr'))
      fun x hx => by simpa [evalClauseDL, hdead x hx] using heq x hx

private theorem card_badUnion_le {n r : ℕ} (rules : List (Clause (QParityVar n) × Bool)) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 =>
      ∃ rule ∈ rules, r ≤ (clauseXVars rule.1).card ∧ clauseKilledByRho ρ rule.1 = false).card ≤
      rules.length * (2 ^ r * 3 ^ (n - r)) := by
  induction rules with
  | nil => simp
  | cons rule rest ih =>
    let headSet := if r ≤ (clauseXVars rule.1).card then
      Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ rule.1 = false else ∅
    have hsub : (Finset.univ.filter fun ρ : Fin n → Fin 3 =>
        ∃ r' ∈ rule :: rest, r ≤ (clauseXVars r'.1).card ∧ clauseKilledByRho ρ r'.1 = false) ⊆
        headSet ∪ (Finset.univ.filter fun ρ : Fin n → Fin 3 =>
          ∃ r' ∈ rest, r ≤ (clauseXVars r'.1).card ∧ clauseKilledByRho ρ r'.1 = false) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hρ
      rcases hρ with ⟨r', rfl | hr', hc', hnk⟩
      · exact Finset.mem_union_left _ (by simp [headSet, hc', hnk])
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, r', hr', hc', hnk⟩)
    have hhead : headSet.card ≤ 2 ^ r * 3 ^ (n - r) := by
      by_cases hr : r ≤ (clauseXVars rule.1).card
      · simpa [headSet, hr] using card_not_killed_le rule.1 hr
      · simp [headSet, hr]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 ^ r * 3 ^ (n - r) + rest.length * (2 ^ r * 3 ^ (n - r)) := Nat.add_le_add hhead ih
      _ = (rule :: rest).length * (2 ^ r * 3 ^ (n - r)) := by
          rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **Exponential `QU-Resolution` lower bound on `QParity_n`** ([BeyersdorffChewJanota2019]):
every `QU-Resolution` refutation of `qParityPCNF n` has size at least `2 ^ (n / 8) / 9`
(written division-free as `2 ^ (n / 8) ≤ 9 * s`). -/
theorem qParity_quRes_lowerBound (n s : ℕ) (h : (qParityPCNF n).RefutableInSize true s) :
    2 ^ (n / 8) ≤ 9 * s := by
  classical
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  by_cases hn8 : n < 8
  · have hls_pos : 1 ≤ ls.length := List.length_pos_of_mem hnil
    rw [Nat.div_eq_of_lt hn8, pow_zero]
    omega
  have hn : 8 ≤ n := Nat.le_of_not_lt hn8
  by_contra hlt
  have hlt' : 9 * s < 2 ^ (n / 8) := Nat.lt_of_not_le hlt
  obtain ⟨dl, hdl_len, hdl_vars, hdl_eval⟩ :=
    strategyExtraction_quRes_clauseDL (Φ := qParityPCNF n)
      (xs := List.ofFn QParityVar.x) (ts := List.ofFn QParityVar.t) (z := .z)
      rfl (qParityPCNF_wellFormed n) hpf hnil
  have hdl_parity (x : Fin n → Bool) :
      evalClauseDL dl (parityAssign x) = Cslib.parity n x := by
    have hne := hdl_eval (parityAssign x) (parityCanon x)
      (fun _ hv => (List.mem_ofFn.1 hv).elim fun _ h => h ▸ rfl)
      (qParityMatrix_eval_canonical n x)
    cases he : evalClauseDL dl (parityAssign x) <;> cases hp : Cslib.parity n x <;>
      simp_all [parityCanon]
  let k := n / 8
  let r := 2 * k
  let badUnion := Finset.univ.filter fun ρ : Fin n → Fin 3 =>
    ∃ rule ∈ dl.rules, r ≤ (clauseXVars rule.1).card ∧ clauseKilledByRho ρ rule.1 = false
  let goodFree := Finset.univ.filter fun ρ : Fin n → Fin 3 => r < (rhoFree ρ).card
  have h9bad : 9 * badUnion.card < 9 * goodFree.card := by
    calc 9 * badUnion.card
        ≤ (9 * dl.rules.length) * (2 ^ r * 3 ^ (n - r)) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 9 (card_badUnion_le dl.rules)
      _ ≤ (9 * s) * (2 ^ r * 3 ^ (n - r)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (hdl_len.trans hlen))
      _ < 2 ^ k * (2 ^ r * 3 ^ (n - r)) := Nat.mul_lt_mul_of_pos_right hlt' (by positivity)
      _ = 8 ^ k * 3 ^ (n - r) := by
          rw [show r = 2 * k from rfl, pow_mul, show (2 ^ 2 : ℕ) = 4 from rfl, ← Nat.mul_assoc,
            ← Nat.mul_pow]
      _ ≤ 9 ^ k * 3 ^ (n - r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
      _ = 3 ^ n := by
          rw [show 9 ^ k = 3 ^ r from (pow_mul 3 2 k).symm, ← pow_add,
            Nat.add_sub_of_le (by omega)]
      _ ≤ 9 * goodFree.card := card_goodFree_bound hn
  obtain ⟨ρ, hρ⟩ : (goodFree \ badUnion).Nonempty :=
    Finset.nonempty_of_ne_empty fun hem => by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hem)
      have := Nat.lt_of_mul_lt_mul_left h9bad
      omega
  obtain ⟨hρ_good, hρ_not_bad⟩ := Finset.mem_sdiff.1 hρ
  simp only [goodFree, badUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and] at hρ_good hρ_not_bad
  exact clauseDL_ne_parity_of_rho ρ (by omega) dl.rules dl.default
    (fun rule hrule => if hrc : r ≤ (clauseXVars rule.1).card then
      Or.inr (Bool.eq_true_of_not_eq_false (hρ_not_bad rule hrule hrc)) else Or.inl (by omega))
    (fun r hr l hl => by simpa [List.mem_ofFn, eq_comm] using hdl_vars r hr l hl)
    (fun x _ => hdl_parity x)

end QParity

/-! ### `QDotProduct_n` -/

section QDotProduct

/-- Variables of `QDotProduct_n`: input vectors `x, y`, universal bit `z`, AND-gate wires `a`, and
running XOR-prefix wires `p`. -/
inductive QDotVar (n : ℕ) : Type
  | x (i : Fin n)
  | y (i : Fin n)
  | z
  | a (i : Fin n)
  | p (i : Fin (n + 1))
  deriving DecidableEq

/-- Tseitin clauses encoding `a i = (x i && y i)`, `p 0 = false`, `p (i + 1) = p i ^^ a i`,
and `p n ≠ z`. -/
@[expose] def qDotProductMatrix (n : ℕ) : CNF (QDotVar n) :=
  [[(QDotVar.p 0, false)]] ++
    ((List.finRange n).flatMap fun i =>
      [ [(QDotVar.x i, false), (QDotVar.y i, false), (QDotVar.a i, true)],
        [(QDotVar.x i, true), (QDotVar.a i, false)],
        [(QDotVar.y i, true), (QDotVar.a i, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, false), (QDotVar.p i.succ, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, true), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, false), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, true), (QDotVar.p i.succ, false)] ]) ++
    [ [(QDotVar.p (Fin.last n), true), (QDotVar.z, true)],
      [(QDotVar.p (Fin.last n), false), (QDotVar.z, false)] ]

/-- `QDotProduct_n`: `∃ x₁..xₙ y₁..yₙ ∀ z ∃ a₁..aₙ p₀..pₙ` asserting `z ≠ x ⬝ᵥ y`. False for every
`n`, yet requires `QU-Resolution` size `2 ^ (n / 2) - 1`. -/
@[expose] def qDotProductPCNF (n : ℕ) : PCNF (QDotVar n) where
  pref := [(true, List.ofFn QDotVar.x ++ List.ofFn QDotVar.y), (false, [.z]),
    (true, List.ofFn QDotVar.a ++ List.ofFn QDotVar.p)]
  matrix := qDotProductMatrix n

/-- `qDotProductPCNF n` is well-formed for every `n`. -/
theorem qDotProductPCNF_wellFormed (n : ℕ) : (qDotProductPCNF n).WellFormed := by
  have nodupPair {k m : ℕ} {f : Fin k → QDotVar n} {g : Fin m → QDotVar n}
      (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ a b, f a ≠ g b) :
      (List.ofFn f ++ List.ofFn g).Nodup :=
    List.Nodup.append (List.nodup_ofFn_ofInjective hf) (List.nodup_ofFn_ofInjective hg)
      fun _ h1 h2 => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 h1
        obtain ⟨b, hb⟩ := List.mem_ofFn.1 h2
        exact hd a b hb.symm
  constructor
  · simp only [PCNF.prefVars, qDotProductPCNF, PCNF.prefVarsList_cons, PCNF.prefVarsList_nil,
      List.append_nil, List.singleton_append]
    refine List.Nodup.append
      (nodupPair (fun _ _ h => by injection h) (fun _ _ h => by injection h) (by simp))
      (List.Nodup.cons (by simp [List.mem_ofFn])
        (nodupPair (fun _ _ h => by injection h) (fun _ _ h => by injection h) (by simp)))
      fun _ h1 h2 => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at h1 h2
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro v _
    simp only [PCNF.prefVars, qDotProductPCNF, PCNF.prefVarsList_cons, PCNF.prefVarsList_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn]
    cases v <;> simp

private theorem and_clauses_iff {V : Type*} (τ : V → Bool) (x y a : V) :
    CNF.eval τ [[(x, false), (y, false), (a, true)], [(x, true), (a, false)],
      [(y, true), (a, false)]] = true ↔ τ a = (τ x && τ y) := by
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases τ x <;> cases τ y <;> cases τ a <;> decide

private def dotCanon {n : ℕ} (x y : Fin n → Bool) : QDotVar n → Bool
  | .x i => x i
  | .y i => y i
  | .z => !(x ⬝ᵥ y)
  | .a i => x i && y i
  | .p k => ∑ j ∈ Finset.univ.filter fun i : Fin n => i.val < k.val, (x j && y j)

private theorem qDotProductMatrix_eval_canonical (n : ℕ) (x y : Fin n → Bool) :
    (qDotProductMatrix n).eval (dotCanon x y) = true := by
  obtain ⟨h0, hsteps, hlast⟩ := xorChain_clauses_eval_true (dotCanon x y) QDotVar.p QDotVar.a
    QDotVar.z (fun i => x i && y i) (fun _ => rfl) (fun _ => rfl) rfl
  simp only [qDotProductMatrix, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, forall_true_left]
  refine ⟨⟨h0, fun i => ?_⟩, hlast⟩
  have hand := (and_clauses_iff (dotCanon x y) (.x i) (.y i) (.a i)).2 rfl
  have hxor := hsteps i
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hand hxor ⊢
  exact ⟨hand.1, hand.2.1, hand.2.2, hxor⟩

private theorem qDotProductMatrix_eval_eq_true_iff_last (n : ℕ) (τ : QDotVar n → Bool) :
    (qDotProductMatrix n).eval τ = true →
    τ (QDotVar.p (Fin.last n)) = ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) ∧
      τ (QDotVar.z) = !((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) := by
  intro heval
  simp only [qDotProductMatrix, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, forall_true_left] at heval
  have ha_eq (i : Fin n) : τ (QDotVar.a i) = (τ (QDotVar.x i) && τ (QDotVar.y i)) :=
    (and_clauses_iff τ (.x i) (.y i) (.a i)).1 (by
      have hi := heval.1.2 i
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hi ⊢
      exact ⟨hi.1, hi.2.1, hi.2.2.1⟩)
  exact xorChain_eval_last τ QDotVar.p QDotVar.a QDotVar.z (fun i => τ (.x i) && τ (.y i))
    heval.1.1
    (fun i => by
      have hi := heval.1.2 i
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hi ⊢
      exact hi.2.2.2)
    heval.2 ha_eq

/-- `qDotProductPCNF n` evaluates to `false` for every `n`. -/
theorem qDotProductPCNF_eval_false (n : ℕ) :
    (qDotProductPCNF n).toQBF.eval (fun _ => false) = false :=
  PCNF.eval_toQBF_eq_false_of_threeBlock rfl (qDotProductPCNF_wellFormed n).1
    (fun σ => (fun i => σ (.x i)) ⬝ᵥ (fun i => σ (.y i)))
    (fun σ₁ σ₂ h => by
      have hx : (fun i => σ₁ (.x i)) = fun i => σ₂ (.x i) :=
        funext fun i => h _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      have hy : (fun i => σ₁ (.y i)) = fun i => σ₂ (.y i) :=
        funext fun i => h _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      rw [hx, hy])
    fun τ hmat => by
      rw [(qDotProductMatrix_eval_eq_true_iff_last n τ hmat).2]
      exact Bool.not_ne_self _

/-- **Exponential `QU-Resolution` lower bound on `QDotProduct_n`** ([BeyersdorffChewJanota2019]):
every `QU-Resolution` refutation of `qDotProductPCNF n` has size `s` satisfying
`2 ^ n ≤ (s + 1) ^ 2` (i.e., `s ≥ 2 ^ (n / 2) - 1`), proven via canonical separable decision-list
reduction to `Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct`. -/
theorem qDotProduct_quRes_lowerBound (n s : ℕ) (h : (qDotProductPCNF n).RefutableInSize true s) :
    2 ^ n ≤ (s + 1) ^ 2 := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨dl, hdl_len, _, hdl_eval⟩ :=
    strategyExtraction_quRes_clauseDL (Φ := qDotProductPCNF n)
      (xs := List.ofFn QDotVar.x ++ List.ofFn QDotVar.y)
      (ts := List.ofFn QDotVar.a ++ List.ofFn QDotVar.p) (z := .z)
      rfl (qDotProductPCNF_wellFormed n) hpf hnil
  let part : QDotVar n → Option (Fin n ⊕ Fin n) := fun v =>
    match v with | .x i => some (.inl i) | .y i => some (.inr i) | _ => none
  obtain ⟨t, ht_dl, ht_depth, ht_eval⟩ := exists_isDecisionList_separable_of_clauseDL part dl
  have hdl_eq (x y : Fin n → Bool) : (t.eval fun q => q.eval x y) = x ⬝ᵥ y := by
    rw [ht_eval x y]
    have hne := hdl_eval (partAssign part x y) (dotCanon x y)
      (fun v hv => by
        simp only [List.mem_append, List.mem_ofFn] at hv
        rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [partAssign, part, dotCanon])
      (qDotProductMatrix_eval_canonical n x y)
    cases he : evalClauseDL dl (partAssign part x y) <;> cases hd : x ⬝ᵥ y <;>
      simp_all [dotCanon]
  have hpow := Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct
    t ht_dl hdl_eq
  rw [Fintype.card_fin] at hpow
  exact hpow.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (ht_depth.trans (hdl_len.trans hlen))) 2)

end QDotProduct

end Cslib.Logic.PL.QBF
