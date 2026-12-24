/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Pinning
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Internal.Concentration
import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# GSTS Randomized Split-Coin `5 / 48` `SAT` Defeater

Formalizes Theorem 4.3 of Gutfreund, Shaltiel, and Ta-Shma (CCC 2005; *Computational Complexity*
16(3), 2007): assuming `SAT ∉ BPP encCNF`, every polynomial-time randomized verifier `V` admits a
polynomial-time sampler `S` outputting formulas of encoded length in `[m, s(m)]` such that at
every length `m` where `V` has error at least `1 / 3` on some formula of length `m` (and hence
infinitely often), at least a `5 / 48` fraction of the sampler's coin strings yield a formula on
which `V` has error strictly greater than `1 / 6`.

## Main results

* `Cslib.Complexity.gsts_randomized_sat_defeater_of_SAT_notMem_BPP`: split-coin `5 / 48`
  randomized `SAT` defeater (GSTS 2007, Theorem 4.3).
-/

public section

namespace Cslib.Complexity

open Finset Filter Cslib.Logic.PL Turing.MultiTapeTM GSTSDefeaters.Internal
open scoped GSTSDefeaters.Internal

/-! ### Infinitely-often `BPP` error existence and coin-splitting combinatorics -/

private theorem card_filter_add_compl_bitString {n : ℕ} {P Q : BitString n → Prop}
    [DecidablePred P] [DecidablePred Q] (hiff : ∀ x, ¬ P x ↔ Q x) :
    ((univ : Finset (BitString n)).filter P).card +
      ((univ : Finset (BitString n)).filter Q).card = 2 ^ n := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n))) P
  have hneg : ((univ : Finset (BitString n)).filter fun x => ¬ P x).card =
      ((univ : Finset (BitString n)).filter Q).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ => hiff x)
  rw [← hneg]
  simpa only [Finset.card_univ, Cslib.BitString.card] using hpart

open scoped Classical in
private theorem frequently_exists_bpp_err_of_SAT_notMem_BPP (hSAT : SAT ∉ BPP encCNF)
    (p : Polynomial ℕ) (V : CNF ℕ × List Bool → Bool)
    (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ᶠ m in atTop, ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
      2 ^ (p.eval m) ≤ 3 * errCount V p ψ := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨M, hM⟩ := hnot
  obtain ⟨T, hT_poly, hT_spec⟩ := exists_polyTime_sat_table_lt M
  let V' (x : CNF ℕ × List Bool) : Bool :=
    if decide ((encCNF x.1).length < M) then T x.1 else V x
  refine hSAT ⟨p, V', by polytime [V'], fun ψ => ?_⟩
  by_cases hlt : (encCNF ψ).length < M
  · have hV' : ∀ r : BitString (p.eval (encCNF ψ).length),
        V' (ψ, List.ofFn r) = decide (ψ ∈ SAT) := fun _ => by
      simp only [V', hlt, decide_true, ↓reduceIte]
      exact Bool.eq_iff_iff.2 (by simpa using hT_spec ψ hlt)
    exact ⟨fun hsat => by simp [BoundedErrorAt, hV', show ψ ∈ SAT from hsat],
      fun hnsat => by simp [BoundedErrorAt, hV', show ψ ∉ SAT from hnsat]⟩
  · have hge : 3 * errCount V p ψ < 2 ^ (p.eval (encCNF ψ).length) := by
      by_contra hle
      exact hM (encCNF ψ).length (Nat.le_of_not_lt hlt) ⟨ψ, rfl, Nat.le_of_not_lt hle⟩
    have hV'eq : ∀ r : BitString (p.eval (encCNF ψ).length),
        V' (ψ, List.ofFn r) = V (ψ, List.ofFn r) := fun _ => by simp [V', hlt]
    refine ⟨fun hsat => ?_, fun hnsat => ?_⟩
    · have hsum := accCount_add_errCount_of_mem_SAT V p hsat
      simpa only [BoundedErrorAt, accCount, hV'eq] using
        (show 2 * 2 ^ (p.eval (encCNF ψ).length) ≤ 3 * accCount V p ψ by omega)
    · have herr := errCount_eq_accCount_of_notMem_SAT V p hnsat
      have htot := card_filter_add_compl_bitString (n := p.eval (encCNF ψ).length)
        (P := fun rV => V (ψ, List.ofFn rV) = true) (Q := fun rV => V (ψ, List.ofFn rV) = false)
        (fun _ => by simp)
      change accCount V p ψ + ((univ : Finset (BitString (p.eval (encCNF ψ).length))).filter
          fun rV => V (ψ, List.ofFn rV) = false).card = 2 ^ (p.eval (encCNF ψ).length) at htot
      simpa only [BoundedErrorAt, hV'eq] using (show 2 * 2 ^ (p.eval (encCNF ψ).length) ≤
        3 * ((univ : Finset (BitString (p.eval (encCNF ψ).length))).filter fun rV =>
          V (ψ, List.ofFn rV) = false).card by omega)

private def coinSplitEquiv (a c : ℕ) :
    BitString (1 + a + c + 2) ≃ Bool × BitString a × BitString c × (Bool × Bool) where
  toFun r :=
    (r ⟨0, by omega⟩, fun i => r ⟨1 + i.val, by omega⟩, fun j => r ⟨1 + a + j.val, by omega⟩,
      (r ⟨1 + a + c, by omega⟩, r ⟨1 + a + c + 1, by omega⟩))
  invFun q idx :=
    if h0 : idx.val = 0 then q.1
    else if h1 : idx.val < 1 + a then q.2.1 ⟨idx.val - 1, by omega⟩
    else if h2 : idx.val < 1 + a + c then q.2.2.1 ⟨idx.val - (1 + a), by omega⟩
    else if idx.val = 1 + a + c then q.2.2.2.1
    else q.2.2.2.2
  left_inv r := by
    funext idx
    have hlt := idx.isLt
    dsimp only
    split_ifs <;>
      exact congrArg r (Fin.ext (by
        dsimp only
        omega))
  right_inv q := by
    rcases q with ⟨b, r1, r2, s0, s1⟩
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext i
      simp [show 1 + i.val < 1 + a by omega]
    · funext j
      simp [show ¬ 1 + a + j.val < 1 + a by omega, show 1 + a + j.val < 1 + a + c by omega]
    · simp [show ¬ 1 + a + c < 1 + a by omega]
    · simp [show ¬ 1 + a + c + 1 < 1 + a by omega, show ¬ 1 + a + c + 1 < 1 + a + c by omega]

private theorem drop_take_ofFn_eq {n off len : ℕ} (h : off + len ≤ n) (r : BitString n) :
    ((List.ofFn r).drop off).take len =
      List.ofFn (fun i : Fin len => r ⟨off + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private def selectSlot (s0 s1 : Bool) (t : CNF ℕ × (CNF ℕ × CNF ℕ)) : CNF ℕ :=
  if s0 then (if s1 then t.1 else t.2.2) else (if s1 then t.2.1 else t.1)

private theorem card_selectSlot_ge_one {P : CNF ℕ → Prop} [DecidablePred P]
    {t : CNF ℕ × (CNF ℕ × CNF ℕ)} (ht : P t.1 ∨ P t.2.1 ∨ P t.2.2) :
    1 ≤ ((univ : Finset (Bool × Bool)).filter fun s => P (selectSlot s.1 s.2 t)).card := by
  rcases ht with h1 | h2 | h3
  · exact Finset.card_pos.2 ⟨(false, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  · exact Finset.card_pos.2 ⟨(false, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
  · exact Finset.card_pos.2 ⟨(true, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩⟩

private theorem selectSlot_lengths {s0 s1 : Bool} {t : CNF ℕ × (CNF ℕ × CNF ℕ)} {lo hi : ℕ}
    (h : TripleLenIn encCNF lo hi t) :
    lo ≤ (encCNF (selectSlot s0 s1 t)).length ∧ (encCNF (selectSlot s0 s1 t)).length ≤ hi := by
  cases s0 <;> cases s1 <;> simp only [selectSlot, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.2.1, h.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact ⟨h.1, h.2.1⟩

/-! ### Stage-2 randomized triple extractor -/

section RandomizedDefeater

variable (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)

private def randFindBranch (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) : Option ℕ :=
  let β := randWalk V p b k₂ p₂ R₂ φ
  (List.range φ.distinctVars.length).find? fun i =>
    let α := β.take i
    !estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * i + 1))
      (pinCNF φ (α ++ [true])) &&
    !estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * i + 2))
      (pinCNF φ (α ++ [false]))

open scoped Classical in
private theorem randTripleOf_good_branch {k₂ p₂ L : ℕ} {bstar : Bool}
    {R₂ : BitString ((2 * L + 1) * (k₂ * p₂))} {φ : CNF ℕ}
    (hφ_le : (encCNF φ).length ≤ L)
    (hd0 : estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) 0) φ = true)
    (hR₂ : ∀ t : Fin (2 * L + 1),
      GoodEst V p k₂ p₂ (List.ofFn (Cslib.BitString.blocksEquiv R₂ t))
        (stage2Query V p bstar L k₂ p₂ φ (Cslib.BitString.blocksEquiv R₂) t))
    {i : ℕ} (hfind : randFindBranch V p bstar k₂ p₂ (List.ofFn R₂) φ = some i) :
    let α := (randWalk V p bstar k₂ p₂ (List.ofFn R₂) φ).take i
    2 ^ (p.eval (encCNF (pinCNF φ α)).length) < 6 * errCount V p (pinCNF φ α) ∨
    2 ^ (p.eval (encCNF (pinCNF φ (α ++ [false]))).length) <
      6 * errCount V p (pinCNF φ (α ++ [false])) ∨
    2 ^ (p.eval (encCNF (pinCNF φ (α ++ [true]))).length) <
      6 * errCount V p (pinCNF φ (α ++ [true])) := by
  obtain ⟨hpred, hmem, hlt_none⟩ := List.find?_range_eq_some.1 hfind
  have hi : i < φ.distinctVars.length := List.mem_range.1 hmem
  have hiL : i < L := lt_of_lt_of_le hi ((length_distinctVars_le_encCNF φ).trans hφ_le)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
  have htake_eq : (randWalk V p bstar k₂ p₂ (List.ofFn R₂) φ).take i =
      randWalkPrefix V p bstar k₂ p₂ (List.ofFn R₂) φ i := take_bitWalkPrefix _ hi.le
  obtain ⟨tcur, hqcur, hcurT⟩ := stage2_accept_pool_good V p bstar L k₂ p₂ hφ_le R₂ hd0 i hi.le
    fun j hj => by
      have hlt := hlt_none j hj
      rw [randWalk, randWalkPrefix, take_bitWalkPrefix _ (lt_trans hj hi).le] at hlt
      simpa only [randWalkPrefix, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.not_eq_false'] using hlt
  rw [← htake_eq] at hqcur hcurT
  have hgood_ch (bit : Bool) :
      GoodEst V p k₂ p₂
        (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) (cond bit (2 * i + 1) (2 * i + 2)))
        (pinCNF φ ((randWalk V p bstar k₂ p₂ (List.ofFn R₂) φ).take i ++ [bit])) := by
    have hidx : cond bit (2 * i + 1) (2 * i + 2) < 2 * L + 1 := by
      cases bit <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
    have h := hR₂ ⟨cond bit (2 * i + 1) (2 * i + 2), hidx⟩
    rw [stage2Query_child V p bstar L k₂ p₂ φ _ i bit hidx,
      Equiv.symm_apply_apply, ← htake_eq] at h
    rwa [Cslib.BitString.listBlock_ofFn R₂ ⟨cond bit (2 * i + 1) (2 * i + 2), hidx⟩]
  rcases pinCNF_branch_defeats hcurT hpred.2 hpred.1 with h0 | hf | ht
  · exact Or.inl (err_gt_sixth_of_goodEst_ne V p (hqcur ▸ hR₂ tcur) h0)
  · exact Or.inr (Or.inl (err_gt_sixth_of_goodEst_ne V p (hgood_ch false) hf))
  · exact Or.inr (Or.inr (err_gt_sixth_of_goodEst_ne V p (hgood_ch true) ht))

section WithReduction

variable (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
  (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)

private def randTripleOf (k₁ p₁ k₂ p₂ m : ℕ) (b : Bool) (R₁ R₂ : List Bool) :
    CNF ℕ × (CNF ℕ × CNF ℕ) :=
  let x := (m, b, R₁)
  let φ := padToLen m (F₂₀ x)
  let β := randWalk V p b k₂ p₂ R₂ φ
  match directRefuteTriple φ β
      (estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ 0) φ)
      (randFindBranch V p b k₂ p₂ R₂ φ) with
  | some t => t
  | none =>
    extractTriple (estV V p b k₁ p₁ R₁) φ m (decodeWit m (backWit (x, pinPadCert (F₂₀ x) φ β)))

private theorem randTripleOf_lengths {k₁ p₁ k₂ p₂ m L : ℕ} {b : Bool} {R₁ R₂ : List Bool}
    (hhiF : (encCNF (padToLen m (F₂₀ (m, b, R₁)))).length ≤ L) :
    TripleLenIn encCNF m (pinBound L) (randTripleOf V p F₂₀ backWit k₁ p₁ k₂ p₂ m b R₁ R₂) := by
  have hloF := le_length_encCNF_padToLen m (F₂₀ (m, b, R₁))
  dsimp only [randTripleOf]
  cases hdir : directRefuteTriple _ _ _ _ with
  | some t => exact directRefuteTriple_lengths hdir hloF hhiF
  | none => exact extractTriple_lengths _ _ hloF hhiF _

open scoped Classical in
private theorem randTripleOf_good {k₁ p₁ k₂ p₂ m L : ℕ}
    {bstar : Bool} {R₁ : BitString (k₁ * p₁)} {R₂ : BitString ((2 * L + 1) * (k₂ * p₂))}
    (hφ_le : (encCNF (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))).length ≤ L)
    (hF₂₀_sat : F₂₀ (m, bstar, List.ofFn R₁) ∈ SAT)
    (hback : ∀ cert, SAT.npRelation.IsWitness (F₂₀ (m, bstar, List.ofFn R₁)) cert →
      witCheck (estV V p bstar k₁ p₁ (List.ofFn R₁)) m
        (decodeWit m (backWit ((m, bstar, List.ofFn R₁), cert))) = true)
    (hR₁ : ∀ θ : CNF ℕ, (encCNF θ).length ≤ pinBound m → GoodEst V p k₁ p₁ (List.ofFn R₁) θ)
    (hR₂ : ∀ t : Fin (2 * L + 1),
      GoodEst V p k₂ p₂ (List.ofFn (Cslib.BitString.blocksEquiv R₂ t))
        (stage2Query V p bstar L k₂ p₂ (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))
          (Cslib.BitString.blocksEquiv R₂) t)) :
    let t := randTripleOf V p F₂₀ backWit k₁ p₁ k₂ p₂ m bstar (List.ofFn R₁) (List.ofFn R₂)
    2 ^ (p.eval (encCNF t.1).length) < 6 * errCount V p t.1 ∨
    2 ^ (p.eval (encCNF t.2.1).length) < 6 * errCount V p t.2.1 ∨
    2 ^ (p.eval (encCNF t.2.2).length) < 6 * errCount V p t.2.2 := by
  let x := (m, bstar, List.ofFn R₁)
  let φ := padToLen m (F₂₀ x)
  let β := randWalk V p bstar k₂ p₂ (List.ofFn R₂) φ
  have hF₂_sat : φ ∈ SAT := by simpa [φ] using hF₂₀_sat
  dsimp only [randTripleOf, directRefuteTriple]
  cases hd0 : estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) 0) φ
  · simp only [Bool.not_false, ite_true]
    have hg0 := hR₂ ⟨0, by omega⟩
    simp only [stage2Query, ↓reduceIte] at hg0
    rw [Cslib.BitString.blocksEquiv_apply,
      ← Cslib.BitString.listBlock_ofFn R₂ ⟨0, by omega⟩] at hg0
    exact Or.inl (err_gt_sixth_of_goodEst_ne V p (b := bstar) hg0
      (by simp only [φ, x, hd0, decide_eq_true hF₂_sat, ne_eq, Bool.false_eq_true,
        not_false_eq_true]))
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hfind : randFindBranch V p bstar k₂ p₂ (List.ofFn R₂) φ with
    | some i => exact randTripleOf_good_branch V p hφ_le hd0 hR₂ hfind
    | none =>
      cases hev : pinEval (φ, β)
      · simp only [Bool.not_false, ite_true]
        obtain ⟨tcur, hqcur, hcurT⟩ := stage2_accept_pool_good V p bstar L k₂ p₂ hφ_le R₂ hd0
          φ.distinctVars.length le_rfl fun j hj => by
            have hnone := Bool.eq_false_iff.2 (List.find?_eq_none.1 hfind j (List.mem_range.2 hj))
            rw [randWalk, randWalkPrefix, take_bitWalkPrefix _ hj.le] at hnone
            simpa only [randWalkPrefix, Bool.and_eq_false_iff, Bool.not_eq_false'] using hnone
        have hnsat : pinCNF φ β ∉ SAT := by
          rw [pinCNF_mem_SAT_iff_pinEval (by simp [β, randWalk, randWalkPrefix])]
          simp [hev]
        exact Or.inl (err_gt_sixth_of_goodEst_ne V p (b := bstar) (hqcur ▸ hR₂ tcur)
          fun h => hnsat (of_decide_eq_true (hcurT.symm.trans h).symm))
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hF₂₀_eval : (F₂₀ x).eval (pinAssign φ β) = true := by
          rwa [← eval_padToLen _ m (F₂₀ x)]
        have hwit := hback (pinPadCert (F₂₀ x) φ β) (SAT.isWitness_padCertificate hF₂₀_eval)
        have hlen3 := extractTriple_mem_pinBound (estV V p bstar k₁ p₁ (List.ofFn R₁)) φ hwit
        rcases extractTriple_defeats (estV V p bstar k₁ p₁ (List.ofFn R₁)) φ hwit with
          hd1 | hd2 | hd3
        · exact Or.inl (err_gt_sixth_of_goodEst_ne V p (hR₁ _ hlen3.2.1) hd1)
        · exact Or.inr (Or.inl (err_gt_sixth_of_goodEst_ne V p (hR₁ _ hlen3.2.2.2.1) hd2))
        · exact Or.inr (Or.inr (err_gt_sixth_of_goodEst_ne V p (hR₁ _ hlen3.2.2.2.2.2) hd3))

/-! ### Split-coin counting bound and polynomial-time sampler -/

open scoped Classical in
private theorem randSampler_count_bound {a c qm : ℕ} (hq : qm = 1 + a + c + 2)
    (bstar : Bool) (P_err : CNF ℕ → Prop)
    (triple : Bool → List Bool → List Bool → CNF ℕ × (CNF ℕ × CNF ℕ))
    (S_at : List Bool → CNF ℕ)
    (hS : ∀ (r : BitString (1 + a + c + 2)),
      let pr := coinSplitEquiv a c r
      S_at (List.ofFn r) = selectSlot pr.2.2.2.1 pr.2.2.2.2
        (triple pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
    (G₁ : Finset (BitString a)) (G₂ : BitString a → Finset (BitString c))
    (hG₁ : 23 * 2 ^ a ≤ 24 * G₁.card) (hG₂ : ∀ R₁, 23 * 2 ^ c ≤ 24 * (G₂ R₁).card)
    (hgood : ∀ R₁ ∈ G₁, ∀ R₂ ∈ G₂ R₁,
      let t := triple bstar (List.ofFn R₁) (List.ofFn R₂)
      P_err t.1 ∨ P_err t.2.1 ∨ P_err t.2.2) :
    5 * 2 ^ qm ≤
      48 * ((univ : Finset (BitString qm)).filter fun r => P_err (S_at (List.ofFn r))).card := by
  subst hq
  let goodProd := (univ : Finset (Bool × BitString a × BitString c × (Bool × Bool))).filter
    fun pr =>
      P_err (selectSlot pr.2.2.2.1 pr.2.2.2.2 (triple pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
  have hcard_eq : ((univ : Finset (BitString (1 + a + c + 2))).filter fun r =>
      P_err (S_at (List.ofFn r))).card = goodProd.card :=
    Finset.card_equiv (coinSplitEquiv a c) fun r => by
      simp only [goodProd, Finset.mem_filter, Finset.mem_univ, true_and, hS r]
  have hcard_ge : (G₁.sigma G₂).card ≤ goodProd.card :=
    Finset.card_le_card_of_surjOn
      (f := fun pr : Bool × BitString a × BitString c × (Bool × Bool) =>
        (⟨pr.2.1, pr.2.2.1⟩ : Σ _ : BitString a, BitString c)) fun x hx => by
      obtain ⟨hR₁, hR₂⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (card_selectSlot_ge_one (ht := hgood x.1 hR₁ x.2 hR₂))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨(bstar, x.1, x.2, s), by simp [goodProd, hs], rfl⟩
  have h1 : 23 * 2 ^ c * G₁.card ≤ 24 * (G₁.sigma G₂).card := by
    rw [Finset.card_sigma, Finset.mul_sum]
    calc 23 * 2 ^ c * G₁.card = ∑ _R₁ ∈ G₁, 23 * 2 ^ c := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R₁ ∈ G₁, 24 * (G₂ R₁).card := Finset.sum_le_sum fun R₁ _ => hG₂ R₁
  have h2 : 23 * 2 ^ a * (23 * 2 ^ c) ≤ 24 * G₁.card * (23 * 2 ^ c) :=
    Nat.mul_le_mul_right _ hG₁
  have h2q : 2 ^ (1 + a + c + 2) = 8 * (2 ^ a * 2 ^ c) := by
    rw [pow_add, pow_add, pow_add]
    ring
  rw [h2q, hcard_eq]
  nlinarith

private def randSamplerOf (LPoly : Polynomial ℕ) (mr : ℕ × List Bool) : CNF ℕ :=
  let m := mr.1
  let r := mr.2
  let L := LPoly.eval m
  let l1 := stage1Bits p m
  let l2 := stage2Bits p L
  selectSlot (r.getD (1 + l1 + l2) false) (r.getD (1 + l1 + l2 + 1) false)
    (randTripleOf V p F₂₀ backWit (stage1K m) (p.eval (pinBound m))
      (stage2K L) (p.eval (pinBound L)) m (r.getD 0 false)
      ((r.drop 1).take l1) ((r.drop (1 + l1)).take l2))

private theorem computableInPolyTime_randSamplerOf (hV : ComputableInPolyTime V encPSAT encBool)
    (hF₂₀ : ComputableInPolyTime F₂₀ (encProd encUnary (encProd encBool encBits)) encCNF)
    (hback : ComputableInPolyTime backWit
      (encProd (encProd encUnary (encProd encBool encBits)) encBits) encBits)
    (LPoly : Polynomial ℕ) :
    ComputableInPolyTime (randSamplerOf V p F₂₀ backWit LPoly)
      (encProd encUnary encBits) encCNF := by
  let encMR := encProd encUnary encBits
  let encT := encProd encCNF (encProd encCNF encCNF)
  let inst (mr : ℕ × List Bool) : ℕ × Bool × List Bool :=
    (mr.1, mr.2.getD 0 false, (mr.2.drop 1).take (stage1Bits p mr.1))
  let k₂ (mr : ℕ × List Bool) : ℕ := stage2K (LPoly.eval mr.1)
  let p₂ (mr : ℕ × List Bool) : ℕ := p.eval (pinBound (LPoly.eval mr.1))
  let R₂ (mr : ℕ × List Bool) : List Bool :=
    (mr.2.drop (1 + stage1Bits p mr.1)).take (stage2Bits p (LPoly.eval mr.1))
  let φ (mr : ℕ × List Bool) : CNF ℕ := padToLen mr.1 (F₂₀ (inst mr))
  let β (mr : ℕ × List Bool) : List Bool :=
    randWalk V p (mr.2.getD 0 false) (k₂ mr) (p₂ mr) (R₂ mr) (φ mr)
  have _ := SAT.computableInPolyTime_distinctVars
  have _ : ComputableInPolyTime inst encMR (encProd encUnary (encProd encBool encBits)) := by
    polytime [inst]
  have hφ : ComputableInPolyTime φ encMR encCNF := by polytime [φ]
  have hβ : ComputableInPolyTime β encMR encBits :=
    computableInPolyTime_randWalk V p hV (by polytime) (by polytime [k₂]) (by polytime [p₂])
      (by polytime [R₂]) hφ
  have hfind : ComputableInPolyTime (fun mr =>
      randFindBranch V p (mr.2.getD 0 false) (k₂ mr) (p₂ mr) (R₂ mr) (φ mr))
      encMR (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (by polytime) ?_
    have _ := hφ.comp (ComputableInPolyTime.fst encMR encUnary)
    have _ := hβ.comp (ComputableInPolyTime.fst encMR encUnary)
    polytime [Cslib.BitString.listBlock, k₂, p₂, R₂]
  have hdir : ComputableInPolyTime (fun mr =>
      directRefuteTriple (φ mr) (β mr)
        (estV V p (mr.2.getD 0 false) (k₂ mr) (p₂ mr)
          (Cslib.BitString.listBlock (k₂ mr * p₂ mr) (R₂ mr) 0) (φ mr))
        (randFindBranch V p (mr.2.getD 0 false) (k₂ mr) (p₂ mr) (R₂ mr) (φ mr)))
      encMR (encOption encT) := by polytime [Cslib.BitString.listBlock, k₂, p₂, R₂]
  have hnone : ComputableInPolyTime (fun mr : ℕ × List Bool =>
      extractTriple (estV V p (mr.2.getD 0 false) (stage1K mr.1) (p.eval (pinBound mr.1))
          ((mr.2.drop 1).take (stage1Bits p mr.1))) (φ mr) mr.1
        (decodeWit mr.1 (backWit (inst mr, pinPadCert (F₂₀ (inst mr)) (φ mr) (β mr)))))
      encMR encT :=
    computableInPolyTime_extractTriple (D := fun mr θ =>
        estV V p (mr.2.getD 0 false) (stage1K mr.1) (p.eval (pinBound mr.1))
          ((mr.2.drop 1).take (stage1Bits p mr.1)) θ)
      (by polytime) hφ (by polytime) (by polytime)
  have htriple : ComputableInPolyTime (fun mr : ℕ × List Bool =>
      randTripleOf V p F₂₀ backWit (stage1K mr.1) (p.eval (pinBound mr.1))
        (k₂ mr) (p₂ mr) mr.1 (mr.2.getD 0 false)
        ((mr.2.drop 1).take (stage1Bits p mr.1)) (R₂ mr)) encMR encT := by
    refine (hdir.optionElimWithInput (body := fun _ t => t) hnone
      (ComputableInPolyTime.snd encMR encT)).of_enc_eq fun mr => ?_
    dsimp only [randTripleOf, φ, β, inst, k₂, p₂, R₂]
    cases directRefuteTriple _ _ _ _ <;> rfl
  have hsel : ComputableInPolyTime
      (fun q : (CNF ℕ × CNF ℕ × CNF ℕ) × (Bool × Bool) => selectSlot q.2.1 q.2.2 q.1)
      (encProd encT (encProd encBool encBool)) encCNF := by polytime [selectSlot]
  have hslots : ComputableInPolyTime (fun mr : ℕ × List Bool =>
      (mr.2.getD (1 + stage1Bits p mr.1 + stage2Bits p (LPoly.eval mr.1)) false,
        mr.2.getD (1 + stage1Bits p mr.1 + stage2Bits p (LPoly.eval mr.1) + 1) false))
      encMR (encProd encBool encBool) := by polytime
  exact (hsel.comp (htriple.prod hslots)).of_enc_eq fun _ => rfl

open scoped Classical in
private theorem randSampler_transfer_at {m L qm : ℕ} (S_at : List Bool → CNF ℕ)
    (hF₂_le : ∀ (b : Bool) (R₁ : List Bool), R₁.length = stage1Bits p m →
      (encCNF (padToLen m (F₂₀ (m, b, R₁)))).length ≤ L)
    (hF₂₀_sat_of : ∀ (b : Bool) (R₁ : List Bool) (ψ : CNF ℕ) (α : List Bool),
      (encCNF ψ).length = m → α.length ≤ m →
      witCheck (estV V p b (stage1K m) (p.eval (pinBound m)) R₁) m (ψ, α) = true →
      F₂₀ (m, b, R₁) ∈ SAT)
    (hback_of : ∀ (b : Bool) (R₁ cert : List Bool),
      SAT.npRelation.IsWitness (F₂₀ (m, b, R₁)) cert →
      witCheck (estV V p b (stage1K m) (p.eval (pinBound m)) R₁) m
        (decodeWit m (backWit ((m, b, R₁), cert))) = true)
    (hq : qm = 1 + stage1Bits p m + stage2Bits p L + 2)
    (hS : ∀ r : BitString (1 + stage1Bits p m + stage2Bits p L + 2),
      let pr := coinSplitEquiv (stage1Bits p m) (stage2Bits p L) r
      S_at (List.ofFn r) = selectSlot pr.2.2.2.1 pr.2.2.2.2
        (randTripleOf V p F₂₀ backWit (stage1K m) (p.eval (pinBound m))
          (stage2K L) (p.eval (pinBound L)) m pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
    (hex : ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ 2 ^ (p.eval m) ≤ 3 * errCount V p ψ) :
    5 * 2 ^ qm ≤ 48 * ((univ : Finset (BitString qm)).filter fun r =>
      let θ := S_at (List.ofFn r)
      2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ).card := by
  obtain ⟨ψ, hψlen, hψerr⟩ := hex
  let bstar : Bool := decide (ψ ∈ SAT)
  let G₁ : Finset (BitString (stage1Bits p m)) :=
    univ.filter fun R₁ => ∀ θ : CNF ℕ, (encCNF θ).length ≤ pinBound m →
      GoodEst V p (stage1K m) (p.eval (pinBound m)) (List.ofFn R₁) θ
  let G₂ (R₁ : BitString (stage1Bits p m)) : Finset (BitString (stage2Bits p L)) :=
    univ.filter fun R₂ => ∀ t : Fin (2 * L + 1),
      GoodEst V p (stage2K L) (p.eval (pinBound L))
        (List.ofFn (Cslib.BitString.blocksEquiv R₂ t))
        (stage2Query V p bstar L (stage2K L) (p.eval (pinBound L))
          (padToLen m (F₂₀ (m, bstar, List.ofFn R₁))) (Cslib.BitString.blocksEquiv R₂) t)
  have hcompl : ∀ {n : ℕ} {P Q : BitString n → Prop} [DecidablePred P] [DecidablePred Q],
      (∀ x, ¬ P x ↔ Q x) → 24 * ((univ : Finset (BitString n)).filter Q).card ≤ 2 ^ n →
      23 * 2 ^ n ≤ 24 * ((univ : Finset (BitString n)).filter P).card := by
    intro n P Q _ _ hiff hbad
    have htot := card_filter_add_compl_bitString hiff
    omega
  have hG₁ : 23 * 2 ^ stage1Bits p m ≤ 24 * G₁.card :=
    hcompl (fun _ => by simp only [not_forall, exists_prop]) (card_bad_R1_le V p m)
  have hG₂ : ∀ R₁, 23 * 2 ^ stage2Bits p L ≤ 24 * (G₂ R₁).card := fun R₁ =>
    hcompl (fun _ => by simp only [not_forall])
      (card_bad_R2_le V p bstar L (hF₂_le bstar (List.ofFn R₁) List.length_ofFn))
  exact (randSampler_count_bound hq bstar
    (fun θ => 2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ)
    (fun b R₁ R₂ => randTripleOf V p F₂₀ backWit (stage1K m) (p.eval (pinBound m))
      (stage2K L) (p.eval (pinBound L)) m b R₁ R₂)
    S_at hS G₁ G₂ hG₁ hG₂ fun R₁ hR₁ R₂ hR₂ => by
      simp only [G₁, G₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ hR₂
      have hD₁_err := estV_ne_of_goodEst_of_err_ge_third V p
        (hR₁ ψ (hψlen.symm ▸ le_pinBound m)) (hψlen.symm ▸ hψerr)
      obtain ⟨α, hαlen, hwit⟩ :=
        exists_witCheck_of_err (estV V p bstar (stage1K m) (p.eval (pinBound m)) (List.ofFn R₁))
          hψlen hD₁_err
      exact randTripleOf_good V p F₂₀ backWit
        (hF₂_le bstar (List.ofFn R₁) List.length_ofFn)
        (hF₂₀_sat_of bstar (List.ofFn R₁) ψ α hψlen hαlen hwit)
        (hback_of bstar (List.ofFn R₁)) hR₁ hR₂).trans_eq
    (congrArg (48 * ·) (congrArg Finset.card (by
      ext r
      simp)))

end WithReduction

/-! ### Stage-2 Levin reduction and main theorem -/

private noncomputable def stage1BitsPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 128 * (pinBoundPoly + Polynomial.C 6)) * (p.comp pinBoundPoly)

private theorem stage1BitsPoly_eval (p : Polynomial ℕ) (m : ℕ) :
    (stage1BitsPoly p).eval m = stage1Bits p m := by
  simp only [stage1BitsPoly, stage1Bits, stage1K, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_comp, ← pinBound_eq_eval]

private theorem exists_stage2_levin_reduction (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
      (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
      (LPoly : Polynomial ℕ),
      ComputableInPolyTime F₂₀ (encProd encUnary (encProd encBool encBits)) encCNF ∧
      ComputableInPolyTime backWit
        (encProd (encProd encUnary (encProd encBool encBits)) encBits) encBits ∧
      (∀ (m : ℕ) (b : Bool) (R₁ : List Bool), R₁.length ≤ stage1Bits p m →
        (encCNF (padToLen m (F₂₀ (m, b, R₁)))).length ≤ LPoly.eval m) ∧
      (∀ (m : ℕ) (b : Bool) (R₁ : List Bool) (ψ : CNF ℕ) (α : List Bool),
        (encCNF ψ).length = m → α.length ≤ m →
        witCheck (estV V p b (stage1K m) (p.eval (pinBound m)) R₁) m (ψ, α) = true →
        F₂₀ (m, b, R₁) ∈ SAT) ∧
      (∀ (m : ℕ) (b : Bool) (R₁ cert : List Bool),
        SAT.npRelation.IsWitness (F₂₀ (m, b, R₁)) cert →
        witCheck (estV V p b (stage1K m) (p.eval (pinBound m)) R₁) m
          (decodeWit m (backWit ((m, b, R₁), cert))) = true) := by
  let encInst : ℕ × Bool × List Bool ↪ List Bool := encProd encUnary (encProd encBool encBits)
  let D₁ (x : ℕ × Bool × List Bool) (θ : CNF ℕ) : Bool :=
    estV V p x.2.1 (stage1K x.1) (p.eval (pinBound x.1)) x.2.2 θ
  have hD₁_poly : ComputableInPolyTime (fun q : (ℕ × Bool × List Bool) × CNF ℕ => D₁ q.1 q.2)
      (encProd encInst encCNF) encBool := by polytime [D₁]
  let R2 : NPRelation encInst :=
    { certLength := Polynomial.C 3 * Polynomial.X
      verifier := fun q => witCheck (D₁ q.1) q.1.1 (decodeWit q.1.1 q.2)
      computableInPolyTime_verifier := computableInPolyTime_witCheck
        (D := fun q : (ℕ × Bool × List Bool) × List Bool => D₁ q.1)
        (hD₁_poly.comp (g := fun r : ((ℕ × Bool × List Bool) × List Bool) × CNF ℕ =>
          (r.1.1, r.2)) (by polytime)) (by polytime) (by polytime) }
  obtain ⟨red2⟩ := CookLevin.SAT_levinHard encInst R2
  have hF₂ : ComputableInPolyTime (fun x : ℕ × Bool × List Bool => padToLen x.1 (red2.toFun x))
      encInst encCNF := by
    have _ := red2.computableInPolyTime_toFun
    polytime
  obtain ⟨PF, hPF⟩ := hF₂.exists_polynomial_eval_length_le Polynomial.X
  let LPoly : Polynomial ℕ :=
    PF.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + stage1BitsPoly p)
  refine ⟨red2.toFun, red2.backwardWitness, LPoly,
    red2.computableInPolyTime_toFun, red2.computableInPolyTime_backwardWitness,
    fun m b R₁ hR₁ => ?_, fun m b R₁ ψ α hψlen hαlen hwit => ?_, fun m b R₁ cert hcert => ?_⟩
  · have h1 := hPF (m, b, R₁)
    simp only [Polynomial.eval_X] at h1
    have hlen : (encInst (m, b, R₁)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + stage1BitsPoly p).eval m := by
      enc_len [encInst, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, stage1BitsPoly_eval]
    simpa only [LPoly, Polynomial.eval_comp] using h1.trans (Polynomial.eval_mono PF hlen)
  · have hlen_enc : m ≤ (encInst (m, b, R₁)).length := by enc_len [encInst]
    have hx : (m, b, R₁) ∈ R2.language := by
      refine ⟨encodeWit m ψ α ++ List.replicate (3 * (encInst (m, b, R₁)).length - 3 * m) false,
        ?_, ?_⟩
      · simp only [R2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_append, List.length_replicate, length_encodePairWit hαlen, hψlen]
        omega
      · simpa only [R2, decodeWit, decodePairWit_encodePairWit_append cnfDecoder hψlen hαlen]
          using hwit
    rw [← SAT.language_npRelation]
    exact (red2.mem_language_iff _).1 hx
  · exact (red2.isWitness_backwardWitness (m, b, R₁) cert hcert).2

end RandomizedDefeater

open scoped Classical in
/-- Split-coin `5 / 48` randomized `SAT` defeater (Gutfreund, Shaltiel, and Ta-Shma, CCC 2005 /
*Comput. Complexity* 2007, Theorem 4.3): assuming `SAT ∉ BPP encCNF`, every polynomial-time
randomized verifier `V` with coin polynomial `p` admits a polynomial-time sampler `S` outputting
formulas of encoded length in `[m, s(m)]` such that at every length `m` where `V` has error at
least `1 / 3` on some formula of encoded length `m` (and hence at infinitely many lengths `m`),
at least a `5 / 48` fraction of coin strings yield a formula on which `V` has error strictly
greater than `1 / 6`. -/
theorem gsts_randomized_sat_defeater_of_SAT_notMem_BPP (hSAT : SAT ∉ BPP encCNF)
    (p : Polynomial ℕ) (V : CNF ℕ × List Bool → Bool)
    (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ (q s : Polynomial ℕ) (S : ℕ × List Bool → CNF ℕ),
      ComputableInPolyTime S (encProd encUnary Turing.MultiTapeTM.encBits) encCNF ∧
      (∀ m r, r.length = q.eval m →
        m ≤ (encCNF (S (m, r))).length ∧ (encCNF (S (m, r))).length ≤ s.eval m) ∧
      (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
          2 ^ (p.eval m) ≤ 3 * ((univ : Finset (BitString (p.eval m))).filter fun rV =>
            V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT)).card) →
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card) ∧
      ∃ᶠ m in atTop,
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card := by
  obtain ⟨F₂₀, backWit, LPoly, hF₂₀, hback, hF₂_le, hF₂₀_sat, hback_of⟩ :=
    exists_stage2_levin_reduction V p hV
  let s : Polynomial ℕ := pinBoundPoly.comp LPoly
  let q : Polynomial ℕ := Polynomial.C 1 + stage1BitsPoly p +
    (Polynomial.C 2 * LPoly + Polynomial.C 1) *
      ((Polynomial.C 128 * (LPoly + Polynomial.C 6)) * (p.comp s)) + Polynomial.C 2
  let S := randSamplerOf V p F₂₀ backWit LPoly
  have hs_eq : ∀ m, s.eval m = pinBound (LPoly.eval m) := fun m => by
    simp only [s, Polynomial.eval_comp, ← pinBound_eq_eval]
  have hS_transfer : ∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
      2 ^ (p.eval m) ≤ 3 * errCount V p ψ) →
      5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
        let θ := S (m, List.ofFn r)
        2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ).card := fun m hex =>
    randSampler_transfer_at V p F₂₀ backWit (L := LPoly.eval m) (fun r => S (m, r))
      (fun b R₁ hlen => hF₂_le m b R₁ hlen.le) (hF₂₀_sat m) (hback_of m)
      (by
        simp only [q, stage1BitsPoly_eval, stage2Bits, stage2K, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eq])
      (fun r => by
        let a := stage1Bits p m
        let c := stage2Bits p (LPoly.eval m)
        dsimp only [S, randSamplerOf]
        rw [List.getD_ofFn_of_lt r (by omega : 0 < 1 + a + c + 2) false,
          List.getD_ofFn_of_lt r (by omega : 1 + a + c < 1 + a + c + 2) false,
          List.getD_ofFn_of_lt r (by omega : 1 + a + c + 1 < 1 + a + c + 2) false,
          drop_take_ofFn_eq (by omega : 1 + a ≤ 1 + a + c + 2),
          drop_take_ofFn_eq (by omega : (1 + a) + c ≤ 1 + a + c + 2)]
        rfl)
      hex
  refine ⟨q, s, S,
    computableInPolyTime_randSamplerOf V p F₂₀ backWit hV hF₂₀ hback LPoly,
    fun m r _ => hs_eq m ▸ selectSlot_lengths (randTripleOf_lengths V p F₂₀ backWit
      (hF₂_le m _ _ (List.length_take_le _ _))),
    fun m ⟨ψ, hψlen, hψerr⟩ => hS_transfer m ⟨ψ, hψlen, hψlen ▸ hψerr⟩,
    (frequently_exists_bpp_err_of_SAT_notMem_BPP hSAT p V hV).mono hS_transfer⟩

end Cslib.Complexity

end
