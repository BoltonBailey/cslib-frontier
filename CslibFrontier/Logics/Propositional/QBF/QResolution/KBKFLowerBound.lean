/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.QBF.QResolution.KBKF
import Mathlib.Data.Fintype.BigOperators

/-!
# Exponential `Q-Resolution` lower bound on `KBKF_n` and `Q-Res ⊊ QU-Res` separation

Proves that every `Q-Resolution` refutation of `KBKF_n` requires at least `2 ^ (n - 1)` lines
(`kbkf_qRes_lowerBound`, [KleineBuningKarpinskiFlogel1995]) via structural invariants on existential
positive literals and universal frontier tails, yielding the strict exponential separation
`Q-Res ⊊ QU-Res` for all `n ≥ 8` (`qRes_lt_quRes_kbkf`, [VanGelder2012]).

## Main results

* `Cslib.Logic.PL.QBF.kbkf_qRes_lowerBound`: `2 ^ (n - 1) ≤ s` for every `Q-Resolution` refutation
  of `kbkfPCNF n`.
* `Cslib.Logic.PL.QBF.qRes_lt_quRes_kbkf`: for `n ≥ 8`, `kbkfPCNF n` has a `≤ 13 * n`-line
  `QU-Resolution` refutation while every `Q-Resolution` refutation needs strictly more than
  `13 * n` lines.

## References

* [H. Kleine Büning, M. Karpinski, A. Flögel, *Resolution for Quantified Boolean Formulas*]
  [KleineBuningKarpinskiFlogel1995]
* [A. Van Gelder, *Contributions to the Theory of Practical Quantified Boolean Formula Solving*]
  [VanGelder2012]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

private abbrev kbkfLast {n : ℕ} (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

private def kbkfExIdx {n : ℕ} : KBKFVar n → Option ℕ
  | .d i => some i.val
  | .e i => some i.val
  | .f _ => some n
  | .x _ => none

@[local simp] private theorem kbkfExIdx_de {n : ℕ} (pol : Bool) (i : Fin n) :
    kbkfExIdx (kbkfDE pol i) = some i.val := by
  cases pol <;> rfl

private theorem kbkfExIdx_eq_some_iff_isEx {n : ℕ} (v : KBKFVar n) :
    (kbkfExIdx v).isSome ↔ (kbkfPCNF n).isEx v = true := by
  cases v <;> simp [kbkfExIdx]

private theorem kbkf_level_of_exIdx {n : ℕ} {v : KBKFVar n} {r : ℕ}
    (h : kbkfExIdx v = some r) : (kbkfPCNF n).level v = 2 * r := by
  cases v with
  | d _ | e _ | f _ =>
    simp only [kbkfExIdx, Option.some.injEq] at h
    subst h
    simp
  | x _ => simp [kbkfExIdx] at h

@[local simp] private theorem mem_kbkfRoot {n : ℕ} (hn : 0 < n) {l : Literal (KBKFVar n)} :
    l ∈ kbkfRoot n ↔ l = (.d ⟨0, hn⟩, false) ∨ l = (.e ⟨0, hn⟩, false) := by
  simp [kbkfRoot, hn]

@[local simp] private theorem mem_kbkfTrans {n : ℕ} {pol : Bool} {i : Fin (n - 1)}
    {l : Literal (KBKFVar n)} :
    l ∈ kbkfTrans pol i ↔
      l = (kbkfDE pol ⟨i.val, by omega⟩, true) ∨ l = (.x ⟨i.val, by omega⟩, pol) ∨
      l = (.d ⟨i.val + 1, by omega⟩, false) ∨ l = (.e ⟨i.val + 1, by omega⟩, false) := by
  simp [kbkfTrans]

@[local simp] private theorem mem_kbkfBottom {n : ℕ} {pol : Bool} {hn : 0 < n}
    {l : Literal (KBKFVar n)} :
    l ∈ kbkfBottom pol hn ↔
      l = (kbkfDE pol (kbkfLast hn), true) ∨ l = (.x (kbkfLast hn), pol) ∨
      ∃ j : Fin n, l = (.f j, false) := by
  simp [kbkfBottom, eq_comm]

@[local simp] private theorem mem_kbkfFClause {n : ℕ} {pol : Bool} {j : Fin n}
    {l : Literal (KBKFVar n)} :
    l ∈ kbkfFClause pol j ↔ l = (.f j, true) ∨ l = (.x j, pol) := by
  simp [kbkfFClause]

private theorem kbkf_mem_resolvent_of_ne_var {n : ℕ} {c₁ c₂ : Clause (KBKFVar n)}
    {p : KBKFVar n} {l : Literal (KBKFVar n)} (hne : l.1 ≠ p) :
    (l ∈ c₁ → l ∈ c₁.resolvent c₂ p) ∧ (l ∈ c₂ → l ∈ c₁.resolvent c₂ p) :=
  ⟨fun h => Clause.mem_resolvent.2 (Or.inl ⟨h, fun heq => hne (congrArg Prod.fst heq)⟩),
   fun h => Clause.mem_resolvent.2 (Or.inr ⟨h, fun heq => hne (congrArg Prod.fst heq)⟩)⟩

private theorem kbkf_mem_resolvent_x {n : ℕ} {c₁ c₂ : Clause (KBKFVar n)} {p : KBKFVar n}
    (hpex : (kbkfPCNF n).isEx p = true) {k : Fin n} {b : Bool} :
    ((.x k, b) ∈ c₁ → (.x k, b) ∈ c₁.resolvent c₂ p) ∧
    ((.x k, b) ∈ c₂ → (.x k, b) ∈ c₁.resolvent c₂ p) :=
  kbkf_mem_resolvent_of_ne_var fun h => by
    subst h
    simp at hpex

private theorem kbkf_invA {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) {c : Clause (KBKFVar n)} (hc : c ∈ ls) :
    ∀ (m : Fin n), (.f m, true) ∈ c → c = kbkfFClause true m ∨ c = kbkfFClause false m :=
  hpf.forall_mem
    (P := fun d => ∀ m : Fin n, (.f m, true) ∈ d → d = kbkfFClause true m ∨ d = kbkfFClause false m)
    (fun hc_mat _ m hm => by
      rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
        ⟨pol, j, rfl⟩
      · simp [hn] at hm
      · cases pol <;> simp [kbkfDE] at hm
      · cases pol <;> simp [kbkfDE] at hm
      · simp only [mem_kbkfFClause, Prod.mk.injEq, and_true, KBKFVar.f.injEq, reduceCtorEq,
          false_and, or_false] at hm
        subst hm
        cases pol <;> simp)
    (fun v _ _ _ _ _ hv hv₁ hv₂ _ ih₁ ih₂ m hm => by
      have hex : (kbkfPCNF n).isEx v = true := hv.resolve_right (by simp)
      have hmemF {pol : Bool} {b : Bool} (hvb : (v, b) ∈ kbkfFClause pol m) :
          v = .f m ∧ b = true := by
        rcases mem_kbkfFClause.1 hvb with h | h
        · exact Prod.mk.inj h
        · rw [(Prod.mk.inj h).1] at hex
          simp at hex
      rcases Clause.mem_resolvent.1 hm with ⟨hm1, hne1⟩ | ⟨hm2, _⟩
      · rcases ih₁ m hm1 with rfl | rfl <;>
          exact absurd (congrArg (·, true) (hmemF hv₁).1.symm) hne1
      · rcases ih₂ m hm2 with rfl | rfl <;> exact Bool.noConfusion (hmemF hv₂).2)
    (fun u _ _ hu hred ih m hm => by
      obtain ⟨_, rfl⟩ := kbkf_exists_x_of_isAll hu
      rcases ih m (List.mem_filter.1 hm).1 with rfl | rfl <;>
      · have hlev := hred (.f m, true) (by simp) (kbkf_isEx_f m)
        simp only [kbkf_level_f, kbkf_level_x] at hlev
        omega)
    hc

private theorem kbkf_uniquePosEx_of_pos {n : ℕ} {c : Clause (KBKFVar n)} {v₀ : KBKFVar n} {r₀ : ℕ}
    (hv₀ : kbkfExIdx v₀ = some r₀)
    (hpos : ∀ v, (kbkfExIdx v).isSome → (v, true) ∈ c → v = v₀)
    (hneg : ∀ v b, kbkfExIdx v = some b → (v, false) ∈ c → r₀ < b) :
    (∀ v₁ v₂, (kbkfExIdx v₁).isSome → (kbkfExIdx v₂).isSome →
      (v₁, true) ∈ c → (v₂, true) ∈ c → v₁ = v₂) ∧
    (∀ v₁ v₂ a b, kbkfExIdx v₁ = some a → kbkfExIdx v₂ = some b →
      (v₁, true) ∈ c → (v₂, false) ∈ c → a < b) :=
  ⟨fun v₁ v₂ h1 h2 m1 m2 => (hpos v₁ h1 m1).trans (hpos v₂ h2 m2).symm,
   fun v₁ v₂ a b ha hb m1 m2 => by
     rw [hpos v₁ (ha ▸ rfl) m1, hv₀] at ha
     exact Option.some.inj ha ▸ hneg v₂ b hb m2⟩

private theorem kbkf_uniquePosEx_axiom {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)}
    (hc_mat : c ∈ (kbkfPCNF n).matrix) :
    (∀ v₁ v₂, (kbkfExIdx v₁).isSome → (kbkfExIdx v₂).isSome →
      (v₁, true) ∈ c → (v₂, true) ∈ c → v₁ = v₂) ∧
    (∀ v₁ v₂ a b, kbkfExIdx v₁ = some a → kbkfExIdx v₂ = some b →
      (v₁, true) ∈ c → (v₂, false) ∈ c → a < b) := by
  rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, j, rfl⟩
  · exact ⟨fun _ _ _ _ h => by simp [hn] at h, fun _ _ _ _ _ _ h => by simp [hn] at h⟩
  · refine kbkf_uniquePosEx_of_pos (kbkfExIdx_de pol ⟨i.val, by omega⟩) (fun v hv hm => ?_)
      (fun v b hb hm => ?_)
    · simp only [mem_kbkfTrans, Prod.mk.injEq, and_true, Bool.true_eq_false, and_false,
        or_false] at hm
      exact hm.resolve_right fun ⟨h, _⟩ => by simp [h, kbkfExIdx] at hv
    · simp only [mem_kbkfTrans, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or,
        and_true] at hm
      rcases hm with ⟨rfl, _⟩ | rfl | rfl <;> simp [kbkfExIdx] at hb ⊢ <;> omega
  · refine kbkf_uniquePosEx_of_pos (kbkfExIdx_de pol (kbkfLast hn)) (fun v hv hm => ?_)
      (fun v b hb hm => ?_)
    · simp only [mem_kbkfBottom, Prod.mk.injEq, and_true, Bool.true_eq_false, and_false,
        exists_false, or_false] at hm
      exact hm.resolve_right fun ⟨h, _⟩ => by simp [h, kbkfExIdx] at hv
    · simp only [mem_kbkfBottom, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or,
        and_true] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · simp [kbkfExIdx] at hb
      · simp [kbkfExIdx] at hb
        omega
  · refine kbkf_uniquePosEx_of_pos (v₀ := .f j) (r₀ := n) rfl (fun v hv hm => ?_)
      (fun v b hb hm => ?_)
    · simp only [mem_kbkfFClause, Prod.mk.injEq, and_true] at hm
      exact hm.resolve_right fun ⟨h, _⟩ => by simp [h, kbkfExIdx] at hv
    · simp only [mem_kbkfFClause, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or] at hm
      simp [hm.1, kbkfExIdx] at hb

private theorem kbkf_uniquePosEx {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) {c : Clause (KBKFVar n)} (hc : c ∈ ls) :
    (∀ v₁ v₂, (kbkfExIdx v₁).isSome → (kbkfExIdx v₂).isSome →
      (v₁, true) ∈ c → (v₂, true) ∈ c → v₁ = v₂) ∧
    (∀ v₁ v₂ a b, kbkfExIdx v₁ = some a → kbkfExIdx v₂ = some b →
      (v₁, true) ∈ c → (v₂, false) ∈ c → a < b) :=
  hpf.forall_mem
    (fun hc_mat _ => kbkf_uniquePosEx_axiom hn hc_mat)
    (fun {_ c₁ c₂} p _ _ _ _ _ hp hv₁ hv₂ _ ⟨ih1u, ih1lt⟩ ⟨ih2u, ih2lt⟩ => by
      have hpsome := (kbkfExIdx_eq_some_iff_isEx p).2 (hp.resolve_right (by simp))
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.1 hpsome
      have hright {v : KBKFVar n} (hv : (kbkfExIdx v).isSome)
          (hm : (v, true) ∈ c₁.resolvent c₂ p) : (v, true) ∈ c₂ :=
        (Clause.mem_resolvent.1 hm).elim
          (fun ⟨hw1, hne⟩ => absurd (congrArg (·, true) (ih1u v p hv hpsome hw1 hv₁)) hne)
          And.left
      refine ⟨fun v₁ v₂ hv₁' hv₂' hm₁ hm₂ =>
          ih2u v₁ v₂ hv₁' hv₂' (hright hv₁' hm₁) (hright hv₂' hm₂),
        fun v₁ v₂ a b ha hb hm₁ hm₂ => ?_⟩
      have hm₁' := hright (ha ▸ rfl) hm₁
      rcases Clause.mem_resolvent.1 hm₂ with ⟨hm₂1, _⟩ | ⟨hm₂2, _⟩
      · exact lt_trans (ih2lt v₁ p a rp ha hrp hm₁' hv₂) (ih1lt p v₂ rp b hrp hb hv₁ hm₂1)
      · exact ih2lt v₁ v₂ a b ha hb hm₁' hm₂2)
    (fun _ _ _ _ _ ⟨ihu, ihlt⟩ =>
      ⟨fun v₁ v₂ h1 h2 m1 m2 => ihu v₁ v₂ h1 h2 (List.mem_filter.1 m1).1 (List.mem_filter.1 m2).1,
       fun v₁ v₂ a b ha hb m1 m2 =>
         ihlt v₁ v₂ a b ha hb (List.mem_filter.1 m1).1 (List.mem_filter.1 m2).1⟩)
    hc

private theorem kbkf_mem_resolvent_posEx_right {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {c₁ c₂ : Clause (KBKFVar n)} {p v : KBKFVar n} (h₁ : c₁ ∈ ls)
    (hpex : (kbkfPCNF n).isEx p = true) (hv₁ : (p, true) ∈ c₁)
    (hv : (kbkfExIdx v).isSome) (hm : (v, true) ∈ c₁.resolvent c₂ p) :
    (v, true) ∈ c₂ :=
  (Clause.mem_resolvent.1 hm).elim
    (fun ⟨h1, hne⟩ => absurd (congrArg (·, true)
      ((kbkf_uniquePosEx hn hpf h₁).1 v p hv ((kbkfExIdx_eq_some_iff_isEx p).2 hpex) h1 hv₁)) hne)
    And.left

private theorem kbkf_hasX_of_posDE {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) {c : Clause (KBKFVar n)} (hc : c ∈ ls) :
    ∀ (pol : Bool) (i : Fin n),
      (kbkfDE pol i, true) ∈ c →
      (∃ w b rw, (w, b) ∈ c ∧ kbkfExIdx w = some rw ∧ i.val < rw) →
      (.x i, pol) ∈ c :=
  hpf.forall_mem
    (P := fun d => ∀ (pol : Bool) (i : Fin n), (kbkfDE pol i, true) ∈ d →
      (∃ w b rw, (w, b) ∈ d ∧ kbkfExIdx w = some rw ∧ i.val < rw) → (KBKFVar.x i, pol) ∈ d)
    (fun hc_mat _ pol i hde _ => by
      rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol', k, rfl⟩ | ⟨pol', rfl⟩ |
        ⟨pol', j, rfl⟩
      · simp [hn] at hde
      · simp only [mem_kbkfTrans, Prod.mk.injEq, kbkfDE_eq_iff, and_true, kbkfDE_ne_x, false_and,
          Bool.true_eq_false, and_false, or_false] at hde
        obtain ⟨rfl, rfl⟩ := hde
        simp
      · simp only [mem_kbkfBottom, Prod.mk.injEq, kbkfDE_eq_iff, and_true, kbkfDE_ne_x, false_and,
          kbkfDE_ne_f, Bool.true_eq_false, and_false, exists_false, or_false] at hde
        obtain ⟨rfl, rfl⟩ := hde
        simp
      · simp at hde)
    (fun p h0 _ h₁ h₂ _ hp hv₁ hv₂ _ _ ih₂ pol i hde _ => by
      have hpex : (kbkfPCNF n).isEx p = true := hp.resolve_right (by simp)
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.1 ((kbkfExIdx_eq_some_iff_isEx p).2 hpex)
      have hde2 := kbkf_mem_resolvent_posEx_right hn h0 h₁ hpex hv₁ (by simp) hde
      have hlt := (kbkf_uniquePosEx hn h0 h₂).2 _ p i.val rp (kbkfExIdx_de pol i) hrp hde2 hv₂
      exact (kbkf_mem_resolvent_x hpex).2 (ih₂ pol i hde2 ⟨p, false, rp, hv₂, hrp, hlt⟩))
    (fun u _ _ _ hred ih pol i hde ⟨w, b, rw, hw_mem, hrw, hlt⟩ =>
      List.mem_filter.2 ⟨ih pol i (List.mem_filter.1 hde).1
        ⟨w, b, rw, (List.mem_filter.1 hw_mem).1, hrw, hlt⟩, decide_eq_true fun hux => by
          change KBKFVar.x i = u at hux
          subst hux
          have hlev := hred (w, b) (List.mem_filter.1 hw_mem).1
            ((kbkfExIdx_eq_some_iff_isEx w).1 (Option.isSome_iff_exists.2 ⟨rw, hrw⟩))
          rw [kbkf_level_of_exIdx hrw, kbkf_level_x] at hlev
          omega⟩)
    hc

private def KBKFInvBCond {n : ℕ} (hn : 0 < n) (c : Clause (KBKFVar n)) : Prop :=
  (.d (kbkfLast hn), true) ∈ c ∨ (.e (kbkfLast hn), true) ∈ c ∨ ∃ m : Fin n, (.f m, false) ∈ c

private def KBKFInvBOut {n : ℕ} (j : Fin (n - 1)) (c : Clause (KBKFVar n)) : Prop :=
  (.f ⟨j.val, by omega⟩, false) ∈ c ∨
  (.x ⟨j.val, by omega⟩, true) ∈ c ∨
  (.x ⟨j.val, by omega⟩, false) ∈ c

private theorem kbkf_invB_axiom {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)}
    (hc : c ∈ (kbkfPCNF n).matrix) (hcond : KBKFInvBCond hn c) (j : Fin (n - 1)) :
    KBKFInvBOut j c := by
  rcases (kbkf_mem_matrix_pos_iff hn).1 hc with rfl | ⟨pol, k, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, m, rfl⟩
  · rcases hcond with h | h | ⟨_, h⟩ <;> simp [hn] at h
  · have hde_ne (pol₀ : Bool) (h : (kbkfDE pol₀ (kbkfLast hn), true) ∈ kbkfTrans pol k) :
        False := by
      simp only [mem_kbkfTrans, Prod.mk.injEq, kbkfDE_eq_iff, and_true, kbkfDE_ne_x, false_and,
        Bool.true_eq_false, and_false, or_false] at h
      have hval := congrArg Fin.val h.2
      dsimp only [kbkfLast] at hval
      have := k.isLt
      omega
    rcases hcond with h | h | ⟨_, h⟩
    · exact (hde_ne true h).elim
    · exact (hde_ne false h).elim
    · simp at h
  · exact Or.inl (by simp)
  · rcases hcond with h | h | ⟨_, h⟩ <;> simp at h

private theorem kbkf_invB {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) {c : Clause (KBKFVar n)} (hc : c ∈ ls) :
    KBKFInvBCond hn c → (∀ m : Fin n, (.f m, true) ∉ c) → ∀ j : Fin (n - 1), KBKFInvBOut j c := by
  have impOut {j : Fin (n - 1)} {c₁ c₂ : Clause (KBKFVar n)} (h : KBKFInvBOut j c₁)
      (hf : ∀ {l}, l ∈ c₁ → (l.1 = .f ⟨j.val, by omega⟩ ∨ l.1 = .x ⟨j.val, by omega⟩) → l ∈ c₂) :
      KBKFInvBOut j c₂ :=
    h.imp (fun hm => hf hm (Or.inl rfl))
      (Or.imp (fun hm => hf hm (Or.inr rfl)) (fun hm => hf hm (Or.inr rfl)))
  refine hpf.forall_mem
    (P := fun d => KBKFInvBCond hn d → (∀ m : Fin n, (.f m, true) ∉ d) →
      ∀ j : Fin (n - 1), KBKFInvBOut j d)
    (fun hc_mat _ hcond _ j => kbkf_invB_axiom hn hc_mat hcond j) ?_ ?_ hc
  · intro ls' c₁ c₂ p h0 _ h₁ h₂ _ hp hv₁ hv₂ _ ih₁ ih₂ hcond hnoF j
    have hpex : (kbkfPCNF n).isEx p = true := hp.resolve_right (by simp)
    cases hpeq : p with
    | f m₀ =>
      subst hpeq
      have hc1F := kbkf_invA hn h0 h₁ m₀ hv₁
      by_cases hjm : (⟨j.val, by omega⟩ : Fin n) = m₀
      · rcases hc1F with rfl | rfl
        · exact Or.inr (Or.inl (Clause.mem_resolvent.2 (Or.inl ⟨by simp [hjm], by simp⟩)))
        · exact Or.inr (Or.inr (Clause.mem_resolvent.2 (Or.inl ⟨by simp [hjm], by simp⟩)))
      · exact impOut (ih₂ (Or.inr (Or.inr ⟨m₀, hv₂⟩))
          (fun m hm => hnoF m (Clause.mem_resolvent.2 (Or.inr ⟨hm, by simp⟩))) j)
          fun hm hv => (kbkf_mem_resolvent_of_ne_var (hv.elim (fun h => by simp [h, hjm])
            (fun h => by simp [h]))).2 hm
    | x _ => simp [hpeq] at hpex
    | d _ | e _ =>
      rw [← hpeq]
      have lift {c' : Clause (KBKFVar n)}
          (ihc : KBKFInvBCond hn c' → (∀ m, (.f m, true) ∉ c') → ∀ j, KBKFInvBOut j c')
          (hkeep : ∀ {l}, l ∈ c' → l.1 ≠ p → l ∈ c₁.resolvent c₂ p)
          (hcond' : KBKFInvBCond hn c') :=
        impOut (ihc hcond' (fun m hm => hnoF m (hkeep hm (by simp [hpeq]))) j)
          fun hm hv => hkeep hm (hv.elim (fun h => by simp [h, hpeq]) (fun h => by simp [h, hpeq]))
      rcases hcond with h | h | ⟨m, h⟩
      · exact lift ih₂ (fun hm hne => (kbkf_mem_resolvent_of_ne_var hne).2 hm)
          (Or.inl (kbkf_mem_resolvent_posEx_right hn h0 h₁ hpex hv₁ (by simp [kbkfExIdx]) h))
      · exact lift ih₂ (fun hm hne => (kbkf_mem_resolvent_of_ne_var hne).2 hm)
          (Or.inr (Or.inl (kbkf_mem_resolvent_posEx_right hn h0 h₁ hpex hv₁
            (by simp [kbkfExIdx]) h)))
      · exact (Clause.mem_resolvent.1 h).elim
          (fun ⟨h1, _⟩ => lift ih₁ (fun hm hne => (kbkf_mem_resolvent_of_ne_var hne).1 hm)
            (Or.inr (Or.inr ⟨m, h1⟩)))
          fun ⟨h2, _⟩ => lift ih₂ (fun hm hne => (kbkf_mem_resolvent_of_ne_var hne).2 hm)
            (Or.inr (Or.inr ⟨m, h2⟩))
  · intro _ c' u _ _ hu hred ih hcond hnoF j
    obtain ⟨k, rfl⟩ := kbkf_exists_x_of_isAll hu
    have hne_k : k ≠ ⟨j.val, by omega⟩ := fun hk => by
      subst hk
      have hbad {l : Literal (KBKFVar n)} {r : ℕ} (hl : l ∈ c') (hr : kbkfExIdx l.1 = some r)
          (hge : n - 1 ≤ r) : False := by
        have hlev := hred l hl ((kbkfExIdx_eq_some_iff_isEx l.1).1 (hr ▸ rfl))
        rw [kbkf_level_of_exIdx hr, kbkf_level_x] at hlev
        dsimp only at hlev
        have := j.isLt
        omega
      rcases hcond with h | h | ⟨_, h⟩
      · exact hbad (List.mem_filter.1 h).1 rfl le_rfl
      · exact hbad (List.mem_filter.1 h).1 rfl le_rfl
      · exact hbad (List.mem_filter.1 h).1 rfl (Nat.sub_le n 1)
    exact impOut (ih
        (hcond.imp (fun h => (List.mem_filter.1 h).1)
          (Or.imp (fun h => (List.mem_filter.1 h).1) fun ⟨m, h⟩ => ⟨m, (List.mem_filter.1 h).1⟩))
        (fun m hm => hnoF m (List.mem_filter.2 ⟨hm, by simp⟩)) j)
      fun hm hv => List.mem_filter.2 ⟨hm, decide_eq_true
        (hv.elim (fun h => by simp [h]) (fun h => by simp [h, hne_k.symm]))⟩

private def kbkfGoodDE {n : ℕ} (w : Fin (n - 1) → Bool) (i : Fin (n - 1)) : KBKFVar n :=
  kbkfDE (w i) ⟨i.val, by omega⟩

private def kbkfSegGood {n : ℕ} (w : Fin (n - 1) → Bool) (a b : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  ∀ j : Fin (n - 1), a ≤ j.val → j.val < b → (.x ⟨j.val, by omega⟩, w j) ∈ c

private def kbkfHasBadLT {n : ℕ} (w : Fin (n - 1) → Bool) (k : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  ∃ j : Fin (n - 1), j.val < k ∧ (.x ⟨j.val, by omega⟩, !(w j)) ∈ c

private def kbkfFrontierTail {n : ℕ} (hn : 0 < n) (w : Fin (n - 1) → Bool) (start : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  (∃ i : Fin (n - 1), start ≤ i.val ∧ (kbkfGoodDE w i, false) ∈ c ∧ kbkfSegGood w start i.val c) ∨
  ((.d (kbkfLast hn), false) ∈ c ∧ (.e (kbkfLast hn), false) ∈ c ∧ kbkfSegGood w start (n - 1) c) ∨
  (∃ pol : Bool, (kbkfDE pol (kbkfLast hn), false) ∈ c ∧ (.x (kbkfLast hn), !pol) ∈ c ∧
    (∃ m : Fin n, (.f m, false) ∈ c) ∧ kbkfSegGood w start (n - 1) c)

private theorem kbkfFrontierTail_mono {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {a b : ℕ} {c : Clause (KBKFVar n)} (hab : a ≤ b) (hseg : kbkfSegGood w a b c)
    (htail : kbkfFrontierTail hn w b c) : kbkfFrontierTail hn w a c := by
  have combine {m : ℕ} (hbm : kbkfSegGood w b m c) : kbkfSegGood w a m c :=
    fun j haj hjm => if hjb : j.val < b then hseg j haj hjb else hbm j (by omega) hjm
  rcases htail with ⟨i, hbi, hgi, hsi⟩ | ⟨hd, he, hs⟩ | ⟨pol, hde, hx, hf, hs⟩
  · exact Or.inl ⟨i, Nat.le_trans hab hbi, hgi, combine hsi⟩
  · exact Or.inr (Or.inl ⟨hd, he, combine hs⟩)
  · exact Or.inr (Or.inr ⟨pol, hde, hx, hf, combine hs⟩)

private theorem kbkfFrontierTail_univRed {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {start : ℕ} {c : Clause (KBKFVar n)} {u : KBKFVar n}
    (hu : (kbkfPCNF n).isAll u = true)
    (hred : ∀ l ∈ c, (kbkfPCNF n).isEx l.1 = true →
      (kbkfPCNF n).level l.1 < (kbkfPCNF n).level u)
    (htail : kbkfFrontierTail hn w start c) :
    kbkfFrontierTail hn w start (c.filter fun l => decide (l.1 ≠ u)) := by
  obtain ⟨k, rfl⟩ := kbkf_exists_x_of_isAll hu
  have keepSeg {b : ℕ} (hbk : b ≤ k.val) (hseg : kbkfSegGood w start b c) :
      kbkfSegGood w start b (c.filter fun l => decide (l.1 ≠ .x k)) := fun j haj hjb =>
    List.mem_filter.2 ⟨hseg j haj hjb, decide_eq_true fun h => by
      have := congrArg Fin.val (KBKFVar.x.inj h)
      dsimp at this
      omega⟩
  rcases htail with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨_, _, _, ⟨m, hm⟩, _⟩
  · have hlev := hred (kbkfGoodDE w i, false) hgi (kbkf_isEx_de (w i) ⟨i.val, by omega⟩)
    simp only [kbkfGoodDE, kbkf_level_de, kbkf_level_x] at hlev
    exact Or.inl ⟨i, hsi, List.mem_filter.2 ⟨hgi, decide_eq_true (kbkfDE_ne_x (w i) _ k)⟩,
      keepSeg (by omega) hseg⟩
  · have hlev := hred (.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) hd (kbkf_isEx_d _)
    simp only [kbkf_level_d, kbkf_level_x] at hlev
    exact Or.inr (Or.inl ⟨List.mem_filter.2 ⟨hd, by simp⟩, List.mem_filter.2 ⟨he, by simp⟩,
      keepSeg (by omega) hseg⟩)
  · have hlev := hred (.f m, false) hm (kbkf_isEx_f m)
    simp only [kbkf_level_f, kbkf_level_x] at hlev
    omega

private theorem kbkf_exhaustX_resolvent {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c : Clause (KBKFVar n)} (hc_mem : c ∈ ls)
    (hnt : CNF.isTautClause c = false)
    (hseg : kbkfSegGood w start (n - 1) c)
    (hallX : ∀ j : Fin (n - 1),
      (.x ⟨j.val, by omega⟩, true) ∈ c ∨ (.x ⟨j.val, by omega⟩, false) ∈ c) :
    kbkfHasBadLT w start c := by
  by_contra hnot
  apply hno
  refine ⟨c, hc_mem, fun j => ?_⟩
  have hbad (b : Bool) (hxb : (.x ⟨j.val, by omega⟩, b) ∈ c) (hwb : w j = !b) : False := by
    have hneg : (.x ⟨j.val, by omega⟩, !(w j)) ∈ c := by simpa [hwb] using hxb
    by_cases hjk : j.val < start
    · exact hnot ⟨j, hjk, hneg⟩
    · exact PCNF.isTautClause_eq_false_iff.1 hnt _ (hseg j (by omega) j.isLt) hneg
  rcases hallX j with h | h <;> cases hwj : w j <;>
    first | exact h | exact (hbad _ h hwj).elim

private theorem kbkf_frontier_resolvent_lastDE {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} (h₁ : c₁ ∈ ls) (pol : Bool)
    (hv₁ : (kbkfDE pol (kbkfLast hn), true) ∈ c₁)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ (kbkfDE pol (kbkfLast hn))) = false)
    (hmem : c₁.resolvent c₂ (kbkfDE pol (kbkfLast hn)) ∈ ls)
    (hseg : kbkfSegGood w start (n - 1) c₂)
    (htail₂ : ((.d (kbkfLast hn), false) ∈ c₂ ∧ (.e (kbkfLast hn), false) ∈ c₂) ∨
      ∃ pol₂ : Bool, (kbkfDE pol₂ (kbkfLast hn), false) ∈ c₂ ∧ (.x (kbkfLast hn), !pol₂) ∈ c₂) :
    kbkfFrontierTail hn w start (c₁.resolvent c₂ (kbkfDE pol (kbkfLast hn))) ∨
      kbkfHasBadLT w start (c₁.resolvent c₂ (kbkfDE pol (kbkfLast hn))) := by
  let p := kbkfDE pol (kbkfLast hn)
  let c := c₁.resolvent c₂ p
  have hpex : (kbkfPCNF n).isEx p = true := kbkf_isEx_de pol (kbkfLast hn)
  have seg2 : kbkfSegGood w start (n - 1) c :=
    fun j haj hjb => (kbkf_mem_resolvent_x hpex).2 (hseg j haj hjb)
  by_cases hexF : ∃ m : Fin n, (.f m, false) ∈ c₁
  · obtain ⟨m, hm⟩ := hexF
    have hx_c : (KBKFVar.x (kbkfLast hn), pol) ∈ c := (kbkf_mem_resolvent_x hpex).1
      (kbkf_hasX_of_posDE hn hpf h₁ pol (kbkfLast hn) hv₁
        ⟨.f m, false, n, hm, rfl, Nat.sub_lt hn one_pos⟩)
    have hf_c : (KBKFVar.f m, false) ∈ c :=
      (kbkf_mem_resolvent_of_ne_var (kbkfDE_ne_f pol _ m).symm).1 hm
    rcases htail₂ with ⟨hd, he⟩ | ⟨pol₂, hde₂, hx₂⟩
    · have hother : (kbkfDE (!pol) (kbkfLast hn), false) ∈ c₂ := by cases pol <;> assumption
      have hother_c : (kbkfDE (!pol) (kbkfLast hn), false) ∈ c :=
        (kbkf_mem_resolvent_of_ne_var fun h => by
          have hb := (kbkfDE_eq_iff.1 h).1
          cases pol <;> simp at hb).2 hother
      exact Or.inl (Or.inr (Or.inr ⟨!pol, hother_c, by cases pol <;> exact hx_c, ⟨m, hf_c⟩, seg2⟩))
    · by_cases hpol : pol₂ = pol
      · subst hpol
        exact (PCNF.isTautClause_eq_false_iff.1 hnt _ hx_c ((kbkf_mem_resolvent_x hpex).2 hx₂)).elim
      · exact Or.inl (Or.inr (Or.inr ⟨pol₂,
          (kbkf_mem_resolvent_of_ne_var fun h => hpol (kbkfDE_eq_iff.1 h).1).2 hde₂,
          (kbkf_mem_resolvent_x hpex).2 hx₂, ⟨m, hf_c⟩, seg2⟩))
  · push Not at hexF
    have hnoF₁ (m : Fin n) (hm : (.f m, true) ∈ c₁) : False :=
      kbkfDE_ne_f pol _ m
        ((kbkf_uniquePosEx hn hpf h₁).1 p (.f m) (by simp [p]) (by simp [kbkfExIdx]) hv₁ hm)
    have hcond1 : KBKFInvBCond hn c₁ := by
      cases pol <;> [exact Or.inr (Or.inl hv₁); exact Or.inl hv₁]
    exact Or.inr (kbkf_exhaustX_resolvent hn hno hmem hnt seg2 fun j =>
      (kbkf_invB hn hpf h₁ hcond1 hnoF₁ j).elim (fun hf => absurd hf (hexF _))
        (Or.imp (kbkf_mem_resolvent_x hpex).1 (kbkf_mem_resolvent_x hpex).1))

private theorem kbkf_frontier_resolvent_f {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
    (m₀ : Fin n) (hv₁ : (.f m₀, true) ∈ c₁) (hv₂ : (.f m₀, false) ∈ c₂)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ (.f m₀)) = false)
    (hmem : c₁.resolvent c₂ (.f m₀) ∈ ls)
    {pol : Bool} (hde : (kbkfDE pol (kbkfLast hn), false) ∈ c₂)
    (hx : (.x (kbkfLast hn), !pol) ∈ c₂) (hseg : kbkfSegGood w start (n - 1) c₂) :
    kbkfFrontierTail hn w start (c₁.resolvent c₂ (.f m₀)) ∨
      kbkfHasBadLT w start (c₁.resolvent c₂ (.f m₀)) := by
  let c := c₁.resolvent c₂ (.f m₀)
  have seg2 : kbkfSegGood w start (n - 1) c :=
    fun j haj hjb => (kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).2 (hseg j haj hjb)
  by_cases hexOther : ∃ m' : Fin n, m' ≠ m₀ ∧ (.f m', false) ∈ c₂
  · obtain ⟨m', hm'ne, hm'⟩ := hexOther
    exact Or.inl (Or.inr (Or.inr ⟨pol, (kbkf_mem_resolvent_of_ne_var (kbkfDE_ne_f _ _ _)).2 hde,
      (kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).2 hx,
      ⟨m', (kbkf_mem_resolvent_of_ne_var (by simp [hm'ne])).2 hm'⟩, seg2⟩))
  · push Not at hexOther
    have hnoF₂ (m' : Fin n) (hm' : (.f m', true) ∈ c₂) : False := by
      have := (kbkf_uniquePosEx hn hpf h₂).2 (.f m') (.f m₀) n n rfl rfl hm' hv₂
      omega
    have hinv2 := kbkf_invB hn hpf h₂ (Or.inr (Or.inr ⟨m₀, hv₂⟩)) hnoF₂
    have hc1F := kbkf_invA hn hpf h₁ m₀ hv₁
    refine Or.inr (kbkf_exhaustX_resolvent hn hno hmem hnt seg2 fun j => ?_)
    by_cases hjm : (⟨j.val, by omega⟩ : Fin n) = m₀
    · rcases hc1F with rfl | rfl
      · exact Or.inl ((kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).1 (by simp [hjm]))
      · exact Or.inr ((kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).1 (by simp [hjm]))
    · exact (hinv2 j).elim (fun hf => absurd hf (hexOther _ hjm))
        (Or.imp (kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).2
          (kbkf_mem_resolvent_x (kbkf_isEx_f m₀)).2)

private theorem kbkfFrontierTail_resolvent_c1 {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {t : ℕ} {c₁ c₂ : Clause (KBKFVar n)} {p : KBKFVar n}
    (hpex : (kbkfPCNF n).isEx p = true) (htail : kbkfFrontierTail hn w t c₁) :
    kbkfFrontierTail hn w t (c₁.resolvent c₂ p) := by
  have keepNeg {v : KBKFVar n} (hv : (v, false) ∈ c₁) : (v, false) ∈ c₁.resolvent c₂ p :=
    Clause.mem_resolvent.2 (Or.inl ⟨hv, by simp⟩)
  have seg1 {b : ℕ} (hs : kbkfSegGood w t b c₁) : kbkfSegGood w t b (c₁.resolvent c₂ p) :=
    fun j haj hjb => (kbkf_mem_resolvent_x hpex).1 (hs j haj hjb)
  rcases htail with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨pol, hde, hx, ⟨m, hm⟩, hseg⟩
  · exact Or.inl ⟨i, hsi, keepNeg hgi, seg1 hseg⟩
  · exact Or.inr (Or.inl ⟨keepNeg hd, keepNeg he, seg1 hseg⟩)
  · exact Or.inr (Or.inr ⟨pol, keepNeg hde, (kbkf_mem_resolvent_x hpex).1 hx, ⟨m, keepNeg hm⟩,
      seg1 hseg⟩)

private theorem kbkf_frontier_resolvent_step {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} {p : KBKFVar n}
    (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hpex : (kbkfPCNF n).isEx p = true)
    (hv₁ : (p, true) ∈ c₁) (hv₂ : (p, false) ∈ c₂)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ p) = false)
    (hmem : c₁.resolvent c₂ p ∈ ls)
    (htail₂ : kbkfFrontierTail hn w start c₂)
    (ih_gt : ∀ i : Fin (n - 1), start ≤ i.val → p = kbkfGoodDE w i →
      kbkfFrontierTail hn w i.val c₁ ∨ kbkfHasBadLT w i.val c₁) :
    kbkfFrontierTail hn w start (c₁.resolvent c₂ p) ∨
      kbkfHasBadLT w start (c₁.resolvent c₂ p) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have seg2 {b : ℕ} (hs : kbkfSegGood w start b c₂) : kbkfSegGood w start b (c₁.resolvent c₂ p) :=
    fun j haj hjb => (kbkf_mem_resolvent_x hpex).2 (hs j haj hjb)
  rcases htail₂ with ⟨i', hsi', hgi', hseg'⟩ | ⟨hd', he', hseg'⟩ |
      ⟨pol', hde', hx', ⟨m', hm'⟩, hseg'⟩
  · by_cases hpi : p = kbkfGoodDE w i'
    · rcases ih_gt i' hsi' hpi with htail1 | ⟨j, hji', hjbad1⟩
      · exact Or.inl (kbkfFrontierTail_mono hsi' (seg2 hseg')
          (kbkfFrontierTail_resolvent_c1 hpex htail1))
      · have hjbad_c : (.x ⟨j.val, by omega⟩, !(w j)) ∈ c₁.resolvent c₂ p :=
          (kbkf_mem_resolvent_x hpex).1 hjbad1
        by_cases hjk : j.val < start
        · exact Or.inr ⟨j, hjk, hjbad_c⟩
        · exact (PCNF.isTautClause_eq_false_iff.1 hnt _
            ((kbkf_mem_resolvent_x hpex).2 (hseg' j (by omega) hji')) hjbad_c).elim
    · exact Or.inl (Or.inl ⟨i', hsi', (kbkf_mem_resolvent_of_ne_var (Ne.symm hpi)).2 hgi',
        seg2 hseg'⟩)
  · by_cases hpd : p = .d last
    · subst hpd
      exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ true hv₁ hnt hmem hseg'
        (Or.inl ⟨hd', he'⟩)
    · by_cases hpe : p = .e last
      · subst hpe
        exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ false hv₁ hnt hmem hseg'
          (Or.inl ⟨hd', he'⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨(kbkf_mem_resolvent_of_ne_var (Ne.symm hpd)).2 hd',
          (kbkf_mem_resolvent_of_ne_var (Ne.symm hpe)).2 he', seg2 hseg'⟩))
  · by_cases hpde : p = kbkfDE pol' last
    · subst hpde
      exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ pol' hv₁ hnt hmem hseg'
        (Or.inr ⟨pol', hde', hx'⟩)
    · by_cases hpfm : p = .f m'
      · subst hpfm
        exact kbkf_frontier_resolvent_f hn hpf hno h₁ h₂ m' hv₁ hv₂ hnt hmem hde' hx' hseg'
      · exact Or.inl (Or.inr (Or.inr ⟨pol', (kbkf_mem_resolvent_of_ne_var (Ne.symm hpde)).2 hde',
          (kbkf_mem_resolvent_x hpex).2 hx',
          ⟨m', (kbkf_mem_resolvent_of_ne_var (Ne.symm hpfm)).2 hm'⟩, seg2 hseg'⟩))

private theorem kbkf_strongGood_axiom {n : ℕ} (hn : 0 < n) (w : Fin (n - 1) → Bool)
    (k : Fin (n - 1)) {c : Clause (KBKFVar n)} (hc_mat : c ∈ (kbkfPCNF n).matrix)
    (hgk : (kbkfGoodDE w k, true) ∈ c) :
    kbkfFrontierTail hn w k.val c ∨ kbkfHasBadLT w k.val c := by
  rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, j, rfl⟩
  · simp [hn] at hgk
  · simp only [kbkfGoodDE, mem_kbkfTrans, Prod.mk.injEq, kbkfDE_eq_iff, and_true, kbkfDE_ne_x,
      false_and, Bool.true_eq_false, and_false, or_false] at hgk
    obtain ⟨hpol, hi⟩ := hgk
    have hik : i = k := Fin.ext (Fin.ext_iff.1 hi).symm
    rw [hik]
    have hxn : (.x ⟨k.val, by omega⟩, w k) ∈ kbkfTrans pol k := by simp [hpol]
    by_cases hlast : k.val + 1 = n - 1
    · have hi1 : (⟨k.val + 1, by omega⟩ : Fin n) = kbkfLast hn := Fin.ext hlast
      exact Or.inl (Or.inr (Or.inl ⟨hi1 ▸ (by simp : (KBKFVar.d ⟨k.val + 1, by omega⟩, false) ∈ _),
        hi1 ▸ (by simp : (KBKFVar.e ⟨k.val + 1, by omega⟩, false) ∈ _),
        fun j hkj hjn => (Fin.ext (by omega) : j = k) ▸ hxn⟩))
    · let k1 : Fin (n - 1) := ⟨k.val + 1, by omega⟩
      have hk1_mem : (kbkfGoodDE w k1, false) ∈ kbkfTrans pol k := by
        cases hw1 : w k1 <;> simp [kbkfGoodDE, kbkfDE, hw1, k1]
      exact Or.inl (Or.inl ⟨k1, by simp [k1], hk1_mem,
        fun j hkj hjk1 => (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hjk1) hkj) : j = k) ▸ hxn⟩)
  · simp only [kbkfGoodDE, mem_kbkfBottom, Prod.mk.injEq, kbkfDE_eq_iff, and_true, kbkfDE_ne_x,
      false_and, kbkfDE_ne_f, Bool.true_eq_false, and_false, exists_false, or_false] at hgk
    have heq := congrArg Fin.val hgk.2
    have := k.isLt
    dsimp at heq
    omega
  · simp [kbkfGoodDE] at hgk

private theorem kbkf_strongGood_aux {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n - 1) → Bool) :
    ∀ d : ℕ, ∀ k : Fin (n - 1), n - 1 - k.val ≤ d →
      ∀ {ls : List (Clause (KBKFVar n))}, (kbkfPCNF n).IsProof false ls →
        (¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c) →
        ∀ {c}, c ∈ ls → (kbkfGoodDE w k, true) ∈ c →
          kbkfFrontierTail (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2) w k.val c ∨
            kbkfHasBadLT w k.val c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn2
  intro d
  induction d with
  | zero => exact fun k hk => by omega
  | succ d ih_d =>
    intro k hk ls hpf hno
    by_cases hkd : n - 1 - k.val ≤ d
    · exact fun hc hgk => ih_d k hkd hpf hno hc hgk
    refine hpf.forall_mem (fun hc_mat _ hgk => kbkf_strongGood_axiom hn w k hc_mat hgk) ?_ ?_
    · intro _ _ _ p h0 hsub h₁ h₂ hmem hp hv₁ hv₂ hnt _ ih₂ hgk
      have hpex : (kbkfPCNF n).isEx p = true := hp.resolve_right (by simp)
      have hg_val : kbkfExIdx (kbkfGoodDE w k) = some k.val := kbkfExIdx_de (w k) ⟨k.val, by omega⟩
      have hg2 := kbkf_mem_resolvent_posEx_right hn h0 h₁ hpex hv₁ (by simp [hg_val]) hgk
      rcases ih₂ hg2 with htail2 | ⟨j, hjk, hjbad⟩
      · refine kbkf_frontier_resolvent_step hn hpf hno (hsub _ h₁) (hsub _ h₂) hpex hv₁ hv₂ hnt
          hmem htail2 fun i _ hpi => ?_
        subst hpi
        have hlt := (kbkf_uniquePosEx hn h0 h₂).2 _ _ k.val i.val hg_val
          (kbkfExIdx_de (w i) ⟨i.val, by omega⟩) hg2 hv₂
        exact ih_d i (by omega) hpf hno (hsub _ h₁) hv₁
      · exact Or.inr ⟨j, hjk, (kbkf_mem_resolvent_x hpex).2 hjbad⟩
    · intro _ _ u _ _ hu hred ih hgk
      have hgk_in := (List.mem_filter.1 hgk).1
      rcases ih hgk_in with htail | ⟨j, hjk, hjbad⟩
      · exact Or.inl (kbkfFrontierTail_univRed hu hred htail)
      · refine Or.inr ⟨j, hjk, List.mem_filter.2 ⟨hjbad, decide_eq_true fun hu_eq => ?_⟩⟩
        rw [← hu_eq] at hred
        have hlev := hred (kbkfGoodDE w k, true) hgk_in (kbkf_isEx_de (w k) ⟨k.val, by omega⟩)
        simp only [kbkfGoodDE, kbkf_level_de, kbkf_level_x] at hlev
        omega

private theorem kbkf_rInv_aux {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n - 1) → Bool)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {c : Clause (KBKFVar n)} (hc : c ∈ ls) :
    (∀ v, (kbkfExIdx v).isSome → (v, true) ∉ c) →
      kbkfFrontierTail (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2) w 0 c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn2
  refine hpf.forall_mem
    (P := fun d => (∀ v, (kbkfExIdx v).isSome → (v, true) ∉ d) →
      kbkfFrontierTail hn w 0 d) ?_ ?_ ?_ hc
  · intro _ hc_mat _ hnopos
    rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
      ⟨pol, j, rfl⟩
    · let i0 : Fin (n - 1) := ⟨0, by omega⟩
      have hmem0 : (kbkfGoodDE w i0, false) ∈ kbkfRoot n := by
        cases hw0 : w i0 <;> simp [kbkfGoodDE, kbkfDE, hw0, hn, i0]
      exact Or.inl ⟨i0, le_rfl, hmem0, fun _ _ hj0 => absurd hj0 (Nat.not_lt_zero _)⟩
    · exact (hnopos (kbkfDE pol ⟨i.val, by omega⟩) (by simp) (by simp)).elim
    · exact (hnopos (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) (by simp) (by simp)).elim
    · exact (hnopos (.f j) (by simp [kbkfExIdx]) (by simp)).elim
  · intro _ _ _ p _ hsub h₁ h₂ hmem hp hv₁ hv₂ hnt _ ih₂ hnopos
    have hpex : (kbkfPCNF n).isEx p = true := hp.resolve_right (by simp)
    have hres := kbkf_frontier_resolvent_step hn hpf hno (hsub _ h₁) (hsub _ h₂) hpex hv₁ hv₂ hnt
      hmem (ih₂ fun v hv hv2 => hnopos v hv (Clause.mem_resolvent.2 (Or.inr ⟨hv2, by simp⟩)))
      fun i _ hpi => kbkf_strongGood_aux hn2 w (n - 1) i (Nat.sub_le _ _) hpf hno
        (hsub _ h₁) (hpi ▸ hv₁)
    exact hres.resolve_right fun ⟨_, hj0, _⟩ => Nat.not_lt_zero _ hj0
  · intro _ _ u _ _ hu hred ih hnopos
    obtain ⟨k, rfl⟩ := kbkf_exists_x_of_isAll hu
    exact kbkfFrontierTail_univRed hu hred (ih fun v hv hvc =>
      hnopos v hv (List.mem_filter.2 ⟨hvc, decide_eq_true fun hvu => by
        simp [show v = .x k from hvu, kbkfExIdx] at hv⟩))

/-- Every `Q-Resolution` refutation of `KBKF_n` has size at least `2 ^ (n - 1)`. -/
theorem kbkf_qRes_lowerBound (n s : ℕ)
    (h : (kbkfPCNF n).RefutableInSize false s) : 2 ^ (n - 1) ≤ s := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  by_cases hn2 : 2 ≤ n
  · have hpick (w : Fin (n - 1) → Bool) :
        ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c := by
      by_contra hno
      rcases kbkf_rInv_aux hn2 w hpf hno hnil (fun _ _ h => by simp at h) with
        ⟨_, _, hmem, _⟩ | ⟨hmem, _, _⟩ | ⟨_, hmem, _, _, _⟩ <;> simp at hmem
    classical
    let pick (w : Fin (n - 1) → Bool) := Classical.choose (hpick w)
    have hcard : Fintype.card (Fin (n - 1) → Bool) ≤ ls.toFinset.card :=
      Finset.card_le_card_of_injOn pick
        (fun w _ => List.mem_toFinset.2 (Classical.choose_spec (hpick w)).1)
        fun w₁ _ w₂ _ heq => funext fun j => by_contra fun hne => by
          have hw1 : (KBKFVar.x ⟨j.val, by omega⟩, !(w₂ j)) ∈ pick w₂ :=
            (show w₁ j = !(w₂ j) by cases h1 : w₁ j <;> cases h2 : w₂ j <;> simp_all) ▸
              heq ▸ (Classical.choose_spec (hpick w₁)).2 j
          exact PCNF.isTautClause_eq_false_iff.1
            (hpf.isTautClause_eq_false (Classical.choose_spec (hpick w₂)).1) _
            ((Classical.choose_spec (hpick w₂)).2 j) hw1
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact hcard.trans ((List.toFinset_card_le ls).trans hlen)
  · rw [show n - 1 = 0 by omega, pow_zero]
    exact (Nat.succ_le_of_lt (List.length_pos_of_mem hnil)).trans hlen

/-- For every `n ≥ 8`, `KBKF_n` witnesses the strict separation `Q-Res ⊊ QU-Res`: `KBKF_n` has
`QU-Resolution` refutations of size at most `13 * n`, while every `Q-Resolution` refutation
requires size strictly greater than `13 * n` (at least `2 ^ (n - 1)`). -/
theorem qRes_lt_quRes_kbkf (n : ℕ) (hn : 8 ≤ n) :
    (kbkfPCNF n).RefutableInSize true (13 * n) ∧
    ∀ s, (kbkfPCNF n).RefutableInSize false s → 13 * n < s := by
  refine ⟨kbkf_quRes_upperBound n (by omega), fun s hs => ?_⟩
  have hgap : ∀ m : ℕ, 8 ≤ m → 13 * m < 2 ^ (m - 1) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hpow : 128 ≤ 2 ^ (m - 1) :=
        (show 128 = 2 ^ (8 - 1) by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.pow_succ]
      omega
  exact lt_of_lt_of_le (hgap n hn) (kbkf_qRes_lowerBound n s hs)

end Cslib.Logic.PL.QBF
