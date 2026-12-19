/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.XorLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal `Res(k + 1)` proof-lifting machinery for `xorLiftCNF`

Implements the line-by-line simulation of canonical resolution (`Res(1)`) proofs of a `w`-CNF `φ`
inside `Res(k + 1)` on `xorLiftCNF k φ` (`lift_refutation_to_resK`), consumed by
`CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy`.
-/

public section

namespace Cslib.Logic.PL.ResKHierarchy.Internal

open Cslib.BitString

section ResKUpper

variable {V : Type*} [DecidableEq V]

/-- `ls'` extends `ls` to a valid `Res(k + 1)` proof from `φ` in at most `n` additional lines. -/
private def ProofExt {k : ℕ} (φ : CNF (V × Fin (k + 1)))
    (ls ls' : List (DNF (V × Fin (k + 1)))) (n : ℕ) : Prop :=
  ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧ ls'.length ≤ ls.length + n

private theorem ProofExt.refl {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {ls : List (DNF (V × Fin (k + 1)))} (hpf : ResK.IsProof (k + 1) φ ls) :
    ProofExt φ ls ls 0 :=
  ⟨hpf, fun _ h => h, le_rfl⟩

private theorem ProofExt.trans {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {ls ls₁ ls₂ : List (DNF (V × Fin (k + 1)))} {n₁ n₂ : ℕ}
    (h₁ : ProofExt φ ls ls₁ n₁) (h₂ : ProofExt φ ls₁ ls₂ n₂) :
    ProofExt φ ls ls₂ (n₁ + n₂) :=
  ⟨h₂.1, fun F hF => h₂.2.1 F (h₁.2.1 F hF),
    (h₂.2.2.trans (Nat.add_le_add_right h₁.2.2 n₂)).trans_eq (Nat.add_assoc _ _ _)⟩

private theorem ProofExt.mono {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {ls ls' : List (DNF (V × Fin (k + 1)))} {n m : ℕ}
    (h : ProofExt φ ls ls' n) (hle : n ≤ m) : ProofExt φ ls ls' m :=
  ⟨h.1, h.2.1, h.2.2.trans (Nat.add_le_add_left hle _)⟩

private theorem ProofExt.cons {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {ls ls' : List (DNF (V × Fin (k + 1)))} {F : DNF (V × Fin (k + 1))} {n : ℕ}
    (h : ProofExt φ ls ls' n) (hpf : ResK.IsProof (k + 1) φ (F :: ls')) :
    ProofExt φ ls (F :: ls') (n + 1) :=
  ⟨hpf, fun G hG => List.mem_cons_of_mem _ (h.2.1 G hG), Nat.succ_le_succ h.2.2⟩

/-- The `(k + 1)`-term asserting that block `v` takes bit-pattern `a` on coordinates `rs`. -/
private def coordsTerm {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) (rs : List (Fin (k + 1))) :
    Term (V × Fin (k + 1)) :=
  rs.map fun r => ((v, r), a r)

/-- The `1`-DNF of negated singleton literals for block `v` on coordinates `rs`. -/
private def coordsNegDNF {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) (rs : List (Fin (k + 1))) :
    DNF (V × Fin (k + 1)) :=
  rs.map fun r => [((v, r), !a r)]

/-- The `(k + 1)`-term asserting that block `v` takes bit-pattern `a`. -/
private def termOfVec {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) : Term (V × Fin (k + 1)) :=
  coordsTerm v a (List.finRange (k + 1))

/-- The `(k + 1)`-DNF representing literal `(v, pol)` under `(k + 1)`-ary XOR substitution. -/
private def xorLitDNF (k : ℕ) (l : Literal V) : DNF (V × Fin (k + 1)) :=
  (xorVecs k l.2).map (termOfVec l.1)

/-- The `(k + 1)`-DNF translating a clause `c : Clause V` under `(k + 1)`-ary XOR substitution. -/
private def xorClauseDNF (k : ℕ) (c : Clause V) : DNF (V × Fin (k + 1)) :=
  c.flatMap (xorLitDNF k)

@[local simp] private theorem termWidth_map_singleton_le_succ (k : ℕ)
    (c : Clause (V × Fin (k + 1))) : DNF.termWidth (c.map fun l => [l]) ≤ k + 1 :=
  (DNF.termWidth_map_singleton_le c).trans (Nat.le_add_left 1 k)

@[local simp] private theorem termWidth_coordsNegDNF_le {k : ℕ} (v : V) (a : Fin (k + 1) → Bool)
    (rs : List (Fin (k + 1))) : DNF.termWidth (coordsNegDNF v a rs) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
  simp

@[local simp] private theorem termWidth_xorLitDNF_le (k : ℕ) (l : Literal V) :
    DNF.termWidth (xorLitDNF k l) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
  exact (List.toFinset_card_le _).trans (by simp [termOfVec, coordsTerm])

@[local simp] private theorem termWidth_xorClauseDNF_le (k : ℕ) (c : Clause V) :
    DNF.termWidth (xorClauseDNF k c) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  obtain ⟨l, -, htl⟩ := List.mem_flatMap.1 ht
  exact (DNF.termWidth_le_iff.1 (termWidth_xorLitDNF_le k l)) t htl

private theorem weakenSubset {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {ls : List (DNF (V × Fin (k + 1)))} {A F : DNF (V × Fin (k + 1))}
    (hpf : ResK.IsProof (k + 1) φ ls) (hA : A ∈ ls) (hsub : ∀ t ∈ A, t ∈ F)
    (hF : DNF.termWidth F ≤ k + 1) : ResK.IsProof (k + 1) φ (F :: ls) :=
  hpf.weaken hA (fun t ht => ⟨t, hsub t ht, fun _ hl => hl⟩) hF

/-- Fold a proof-extending derivation over a list `xs`, adding at most `step` lines per element. -/
private theorem extend_for_list {α : Type*} {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    (step : ℕ) (P : α → DNF (V × Fin (k + 1))) :
    ∀ (xs : List α) {ls : List (DNF (V × Fin (k + 1)))},
      ResK.IsProof (k + 1) φ ls →
      (∀ x ∈ xs, ∀ {ls₁}, ResK.IsProof (k + 1) φ ls₁ → (∀ F ∈ ls, F ∈ ls₁) →
        ∃ ls', ProofExt φ ls₁ ls' step ∧ P x ∈ ls') →
      ∃ ls', ProofExt φ ls ls' (xs.length * step) ∧ ∀ x ∈ xs, P x ∈ ls'
  | [], ls, hpf, _ => ⟨ls, by simpa using ProofExt.refl hpf, by simp⟩
  | x :: xs, ls, hpf, hstep => by
    obtain ⟨ls1, h1, hmem1⟩ := extend_for_list step P xs hpf fun y hy {_} hpf' hsub' =>
      hstep y (List.mem_cons_of_mem x hy) hpf' hsub'
    obtain ⟨ls2, h2, hmem2⟩ := hstep x List.mem_cons_self h1.1 h1.2.1
    refine ⟨ls2, (h1.trans h2).mono (Nat.le_of_eq (Nat.succ_mul xs.length step).symm),
      fun y hy => (List.mem_cons.1 hy).elim (· ▸ hmem2) (fun h => h2.2.1 _ (hmem1 y h))⟩

private theorem derive_taut_ordered {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V)
    (r : Fin (k + 1)) (b : Bool) {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) φ ls) :
    ∃ ls', ProofExt φ ls ls' 2 ∧ [[((v, r), b)], [((v, r), !b)]] ∈ ls' := by
  have h1 := (ProofExt.refl hpf).cons (hpf.taut (v, r) (Nat.succ_pos k))
  cases b
  · refine ⟨_, h1.cons (weakenSubset h1.1 List.mem_cons_self (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      exact ht.symm) (by simp)), List.mem_cons_self⟩
  · exact ⟨_, h1.mono (by omega), List.mem_cons_self⟩

/-- Derive `coordsTerm v a rs :: coordsNegDNF v a rs` in `Res(k + 1)` in at most `3 * rs.length`
lines for nonempty `rs` with `rs.length ≤ k + 1`. -/
private theorem derive_coordsTerm {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V)
    (a : Fin (k + 1) → Bool) :
    ∀ (rs : List (Fin (k + 1))), rs ≠ [] → rs.length ≤ k + 1 →
      ∀ {ls : List (DNF (V × Fin (k + 1)))}, ResK.IsProof (k + 1) φ ls →
      ∃ ls', ProofExt φ ls ls' (3 * rs.length) ∧
        (coordsTerm v a rs :: coordsNegDNF v a rs) ∈ ls'
  | [], hne, _, _, _ => absurd rfl hne
  | [r], _, _, _, hpf => by
    obtain ⟨ls1, h1, hmem1⟩ := derive_taut_ordered v r (a r) hpf
    exact ⟨ls1, h1.mono (by simp), hmem1⟩
  | r :: s :: rest, _, hlen, _, hpf => by
    obtain ⟨ls1, h1, hmem1⟩ :=
      derive_coordsTerm v a (s :: rest) (List.cons_ne_nil _ _)
        ((Nat.le_succ _).trans hlen) hpf
    obtain ⟨ls2, h2, hmem2⟩ := derive_taut_ordered v r (a r) h1.1
    have hcard : ([((v, r), a r)] ++ coordsTerm v a (s :: rest)).toFinset.card ≤ k + 1 :=
      (List.toFinset_card_le _).trans (by simpa [coordsTerm] using hlen)
    refine ⟨_, ((h1.trans h2).cons (h2.1.andIntro hmem2 (h2.2.1 _ hmem1) hcard)).mono ?_,
      List.mem_cons_self⟩
    simp only [List.length_cons]
    omega

/-- Leaf of the binary coordinate cut tree when all `k + 1` coordinates lie in `pref`. -/
private theorem derive_xorLitDNF_leaf {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V) (pol : Bool)
    (R : DNF (V × Fin (k + 1))) (hRw : DNF.termWidth R ≤ k + 1)
    {pref : List (Fin (k + 1))} (hcov : ∀ r, r ∈ pref) (a : Fin (k + 1) → Bool)
    {ls : List (DNF (V × Fin (k + 1)))} (hpf : ResK.IsProof (k + 1) φ ls)
    (hax : ∀ a' : Fin (k + 1) → Bool, parity (k + 1) a' = !pol →
      ((forbidBlock v a').map (fun l => [l]) ++ R) ∈ ls) :
    ∃ ls', ProofExt φ ls ls' (3 * k + 4) ∧
      (coordsNegDNF v a pref ++ (xorLitDNF k (v, pol) ++ R)) ∈ ls' := by
  let target := coordsNegDNF v a pref ++ (xorLitDNF k (v, pol) ++ R)
  have htw : DNF.termWidth target ≤ k + 1 := by simp [target, DNF.termWidth_append, hRw]
  by_cases hv : parity (k + 1) a = pol
  · obtain ⟨ls1, h1, hmem1⟩ := derive_coordsTerm v a (List.finRange (k + 1))
      (List.ne_nil_of_length_eq_add_one List.length_finRange) (by simp) hpf
    have hsub :
        ∀ t ∈ (termOfVec v a :: coordsNegDNF v a (List.finRange (k + 1))), t ∈ target := by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | hneg
      · exact List.mem_append_right _
          (List.mem_append_left _ (List.mem_map.2 ⟨a, mem_xorVecs.2 hv, rfl⟩))
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hneg
        exact List.mem_append_left _ (List.mem_map.2 ⟨r, hcov r, rfl⟩)
    refine ⟨_, (h1.cons (weakenSubset h1.1 hmem1 hsub htw)).mono ?_, List.mem_cons_self⟩
    simp only [List.length_finRange]
    omega
  · have hfv : parity (k + 1) a = !pol := by
      cases h1 : parity (k + 1) a <;> cases pol <;> simp_all
    have hsub : ∀ t ∈ ((forbidBlock v a).map (fun l => [l]) ++ R), t ∈ target := by
      intro t ht
      rcases List.mem_append.1 ht with hfb | hR
      · simp only [forbidBlock, List.map_map, List.mem_map, Function.comp_apply] at hfb
        obtain ⟨r, -, rfl⟩ := hfb
        exact List.mem_append_left _ (List.mem_map.2 ⟨r, hcov r, rfl⟩)
      · exact List.mem_append_right _ (List.mem_append_right _ hR)
    exact ⟨_, ((ProofExt.refl hpf).cons (weakenSubset hpf (hax a hfv) hsub htw)).mono (by omega),
      List.mem_cons_self⟩

/-- Given `((forbidBlock v a').map ([·])) ++ R` already in `ls` for every falsifying vector
`a' ∈ xorVecs k (!pol)`, derive `coordsNegDNF v a pref ++ (xorLitDNF k (v, pol) ++ R)` via a
binary cut tree over `rem` in at most `(3 * k + 6) * 2 ^ rem.length - 2` lines. -/
private theorem derive_xorLitDNF_tree {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V) (pol : Bool)
    (R : DNF (V × Fin (k + 1))) (hRw : DNF.termWidth R ≤ k + 1) :
    ∀ (rem pref : List (Fin (k + 1))),
      (pref ++ rem).Nodup → (∀ r, r ∈ pref ++ rem) →
      ∀ (a : Fin (k + 1) → Bool) {ls : List (DNF (V × Fin (k + 1)))},
        ResK.IsProof (k + 1) φ ls →
        (∀ a' : Fin (k + 1) → Bool, parity (k + 1) a' = !pol →
          ((forbidBlock v a').map (fun l => [l]) ++ R) ∈ ls) →
        ∃ ls', ProofExt φ ls ls' ((3 * k + 6) * 2 ^ rem.length - 2) ∧
          (coordsNegDNF v a pref ++ (xorLitDNF k (v, pol) ++ R)) ∈ ls'
  | [], pref, _, hcov, a, _, hpf, hax => by
    obtain ⟨ls', h', hmem⟩ := derive_xorLitDNF_leaf v pol R hRw (by simpa using hcov) a hpf hax
    exact ⟨ls', h'.mono (by simp), hmem⟩
  | r :: rem', pref, hnd, hcov, a, _, hpf, hax => by
    have hperm : (pref ++ r :: rem').Perm ((r :: pref) ++ rem') := List.perm_middle
    have hnd' : ((r :: pref) ++ rem').Nodup := hperm.nodup_iff.1 hnd
    have hr_not : r ∉ pref := fun h => (List.nodup_cons.1 hnd').1 (List.mem_append_left _ h)
    have hcov' : ∀ s, s ∈ (r :: pref) ++ rem' := fun s => hperm.mem_iff.1 (hcov s)
    obtain ⟨ls1, h1, hmem0⟩ := derive_xorLitDNF_tree v pol R hRw rem' (r :: pref) hnd' hcov'
      (Function.update a r false) hpf hax
    obtain ⟨ls2, h2, hmem1⟩ := derive_xorLitDNF_tree v pol R hRw rem' (r :: pref) hnd' hcov'
      (Function.update a r true) h1.1 (fun a' ha' => h1.2.1 _ (hax a' ha'))
    let rest := coordsNegDNF v a pref ++ (xorLitDNF k (v, pol) ++ R)
    have hcons (b : Bool) :
        coordsNegDNF v (Function.update a r b) (r :: pref) ++ (xorLitDNF k (v, pol) ++ R) =
          [((v, r), !b)] :: rest := by
      have hupd : coordsNegDNF v (Function.update a r b) pref = coordsNegDNF v a pref :=
        List.map_congr_left fun s hs => by
          rw [Function.update_of_ne (fun h : s = r => hr_not (h ▸ hs))]
      change [((v, r), !Function.update a r b r)] ::
          (coordsNegDNF v (Function.update a r b) pref ++ (xorLitDNF k (v, pol) ++ R)) = _
      rw [Function.update_self, hupd]
    have hm0 : ([((v, r), true)] :: rest) ∈ ls2 := hcons false ▸ h2.2.1 _ hmem0
    have hm1 : ([((v, r), false)] :: rest) ∈ ls2 := hcons true ▸ hmem1
    have hpf3 : ResK.IsProof (k + 1) φ ((rest ++ rest) :: ls2) := h2.1.cut hm0 hm1
    have hpf4 : ResK.IsProof (k + 1) φ (rest :: (rest ++ rest) :: ls2) :=
      weakenSubset hpf3 List.mem_cons_self (fun _ ht => (List.mem_append.1 ht).elim id id)
        (by simp [rest, DNF.termWidth_append, hRw])
    refine ⟨_, (((h1.trans h2).cons hpf3).cons hpf4).mono ?_, List.mem_cons_self⟩
    have hge : 2 ≤ (3 * k + 6) * 2 ^ rem'.length :=
      (by omega : 2 ≤ 3 * k + 6).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hpow : (3 * k + 6) * 2 ^ (r :: rem').length =
        (3 * k + 6) * 2 ^ rem'.length + (3 * k + 6) * 2 ^ rem'.length := by
      simp only [List.length_cons, pow_succ']
      ring
    omega

/-- Upper-bound factor for deriving a single axiom clause `c` of length `≤ w` in `Res(k + 1)`. -/
private def resKAxiomSteps (k w : ℕ) : ℕ :=
  (4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w

/-- Upper-bound factor per `Res(1)` step when lifting to `Res(k + 1)` on `xorLiftCNF k φ`. -/
private def resKLiftFactor (k w : ℕ) : ℕ :=
  (4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w + 3 * 2 ^ k + 4

private theorem weaken_swap_front {k : ℕ} {φ : CNF (V × Fin (k + 1))}
    {A B C : DNF (V × Fin (k + 1))} {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) φ ls) (hmem : (A ++ B ++ C) ∈ ls)
    (hAw : DNF.termWidth A ≤ k + 1) (hBw : DNF.termWidth B ≤ k + 1)
    (hCw : DNF.termWidth C ≤ k + 1) :
    ResK.IsProof (k + 1) φ ((B ++ (A ++ C)) :: ls) :=
  weakenSubset hpf hmem (fun _ ht => by
    simp only [List.mem_append] at ht ⊢
    tauto) (by simp [DNF.termWidth_append, hAw, hBw, hCw])

/-- Derive `P ++ xorClauseDNF k c` in `Res(k + 1)` with exact geometric bound
`(4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ c.length` (valid for all `k : ℕ`, including `k = 0`). -/
private theorem derive_xorClauseDNF_geom {k : ℕ} {φ : CNF (V × Fin (k + 1))} :
    ∀ (c : Clause V) (P : DNF (V × Fin (k + 1))),
      DNF.termWidth P ≤ k + 1 →
      ∀ {ls : List (DNF (V × Fin (k + 1)))},
        ResK.IsProof (k + 1) φ ls →
        (∀ d ∈ xorLiftClause k c, (P ++ d.map (fun l => [l])) ∈ ls) →
        ∃ ls', ProofExt φ ls ls' ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ c.length) ∧
          (P ++ xorClauseDNF k c) ∈ ls'
  | [], P, _, ls, hpf, hax =>
    ⟨ls, (ProofExt.refl hpf).mono (Nat.zero_le _),
      by simpa [xorClauseDNF] using hax [] (by simp [xorLiftClause])⟩
  | (v, pol) :: rest, P, hPw, ls, hpf, hax => by
    let R := P ++ xorClauseDNF k rest
    have hRw : DNF.termWidth R ≤ k + 1 := by simp [R, DNF.termWidth_append, hPw]
    let step := (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1
    obtain ⟨ls1, h1, hmem_all⟩ :=
      extend_for_list step (fun a => (forbidBlock v a).map (fun l => [l]) ++ R)
        (xorVecs k (!pol)) hpf fun a ha {ls₁} hpf' hsub' => by
          let P' := P ++ (forbidBlock v a).map (fun l => [l])
          have hP'w : DNF.termWidth P' ≤ k + 1 := by simp [P', DNF.termWidth_append, hPw]
          have hmem_P' : ∀ d ∈ xorLiftClause k rest, (P' ++ d.map (fun l => [l])) ∈ ls₁ := by
            intro d hd
            have hmem := hsub' _ (hax (forbidBlock v a ++ d)
              (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨d, hd, rfl⟩⟩))
            simpa [P', List.map_append, List.append_assoc] using hmem
          obtain ⟨ls', h', hres⟩ := derive_xorClauseDNF_geom rest P' hP'w hpf' hmem_P'
          exact ⟨_, h'.cons (weaken_swap_front h'.1 hres hPw (termWidth_map_singleton_le_succ k _)
            (termWidth_xorClauseDNF_le k rest)), List.mem_cons_self⟩
    obtain ⟨ls2, h2, hmem_lit⟩ :=
      derive_xorLitDNF_tree v pol R hRw (List.finRange (k + 1)) []
        (by simpa using List.nodup_finRange (k + 1)) (fun r => by simp)
        (fun _ => false) h1.1 (fun a ha => hmem_all a (mem_xorVecs.2 ha))
    have hmem_assoc : (xorLitDNF k (v, pol) ++ P ++ xorClauseDNF k rest) ∈ ls2 := by
      simpa [coordsNegDNF, R, List.append_assoc] using hmem_lit
    have hpf3 : ResK.IsProof (k + 1) φ ((P ++ xorClauseDNF k ((v, pol) :: rest)) :: ls2) := by
      simpa only [xorClauseDNF, List.flatMap_cons] using
        weaken_swap_front h2.1 hmem_assoc (termWidth_xorLitDNF_le k (v, pol)) hPw
          (termWidth_xorClauseDNF_le k rest)
    refine ⟨_, ((h1.trans h2).cons hpf3).mono ?_, List.mem_cons_self⟩
    rw [length_xorVecs, List.length_finRange, List.length_cons, pow_succ' (2 ^ k + 1)]
    have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have h1pow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have htail : 2 ^ k + (3 * k + 6) * 2 ^ (k + 1) + 1 ≤
        (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length :=
      (by nlinarith : 2 ^ k + (3 * k + 6) * 2 ^ (k + 1) + 1 ≤ (4 * k + 14) * 2 ^ (k + 1)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow rest.length _ (Nat.succ_pos _)))
    dsimp only [step]
    nlinarith [Nat.sub_le ((3 * k + 6) * 2 ^ (k + 1)) 2]

/-- Derive `xorClauseDNF k c` in `Res(k + 1)` from `xorLiftCNF k φ` for any axiom `c ∈ φ` with
`c.length ≤ w`. -/
private theorem derive_xorClauseDNF {k w : ℕ} {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ) (hcw : c.length ≤ w) {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) (xorLiftCNF k φ) ls) :
    ∃ ls', ProofExt (xorLiftCNF k φ) ls ls' (resKAxiomSteps k w) ∧ xorClauseDNF k c ∈ ls' := by
  obtain ⟨ls1, h1, hmem1⟩ :=
    extend_for_list 1 (fun d : Clause (V × Fin (k + 1)) => d.map fun l => [l])
      (xorLiftClause k c) hpf fun d hd {_} hpf' _ =>
        ⟨_, (ProofExt.refl hpf').cons
          (hpf'.axiom_ (List.mem_flatMap.2 ⟨c, hc, hd⟩) (termWidth_map_singleton_le_succ k d)),
          List.mem_cons_self⟩
  obtain ⟨ls2, h2, hmem2⟩ :=
    derive_xorClauseDNF_geom c [] (by simp) h1.1 (fun d hd => by simpa using hmem1 d hd)
  refine ⟨ls2, (h1.trans h2).mono ?_, by simpa using hmem2⟩
  rw [length_xorLiftClause, mul_one]
  have hpow2 : (2 ^ k + 1) ^ c.length ≤ (2 ^ k + 1) ^ w := Nat.pow_le_pow_right (Nat.succ_pos _) hcw
  have h1' : (2 ^ k) ^ c.length ≤ 2 ^ (k + 1) * (2 ^ k + 1) ^ w :=
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans hpow2).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  have h2' := Nat.mul_le_mul_left ((4 * k + 14) * 2 ^ (k + 1)) hpow2
  unfold resKAxiomSteps
  nlinarith

/-- Clean loop eliminating `as.map (termOfVec v)` from `as.map (termOfVec v) ++ A` against
`xorLitDNF k (v, false) ++ B` in at most `2 * as.length` steps, accumulating `B` inside `A`. -/
private theorem cut_xorLit_accum {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V)
    (B : DNF (V × Fin (k + 1))) (hBw : DNF.termWidth B ≤ k + 1) :
    ∀ (as : List (Fin (k + 1) → Bool)) (A : DNF (V × Fin (k + 1))),
      (∀ a ∈ as, parity (k + 1) a = true) →
      ∀ {ls : List (DNF (V × Fin (k + 1)))},
        ResK.IsProof (k + 1) φ ls →
        (as.map (termOfVec v) ++ A) ∈ ls →
        (xorLitDNF k (v, false) ++ B) ∈ ls →
        ∃ ls', ProofExt φ ls ls' (2 * as.length) ∧ ∃ C ∈ ls', ∀ u ∈ C, u ∈ A ∨ u ∈ B
  | [], A, _, ls, hpf, hA, _ =>
    ⟨ls, ProofExt.refl hpf, A, by simpa using hA, fun _ hu => Or.inl hu⟩
  | a :: as, A, has, ls, hpf, hA, hB => by
    have ha : parity (k + 1) a = true := has a List.mem_cons_self
    let negT : DNF (V × Fin (k + 1)) := (termOfVec v a).negate.map fun l => [l]
    have hsub_neg : ∀ u ∈ (xorLitDNF k (v, false) ++ B),
        ∃ u' ∈ (negT ++ B), ∀ l ∈ u', l ∈ u := by
      intro u hu
      rcases List.mem_append.1 hu with hlit | hBu
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hlit
        have hne : a ≠ b := fun h => by
          rw [h, mem_xorVecs.1 hb] at ha
          exact Bool.noConfusion ha
        obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
        have hbr : b r = !a r := by cases h1 : a r <;> cases h2 : b r <;> simp_all
        refine ⟨[((v, r), !a r)], List.mem_append_left _ ?_, fun l hl => ?_⟩
        · simp only [negT, termOfVec, coordsTerm, Term.negate, List.map_map, List.mem_map,
            List.mem_finRange, true_and, Function.comp_apply]
          exact ⟨r, rfl⟩
        · rw [List.mem_singleton.1 hl]
          exact List.mem_map.2 ⟨r, List.mem_finRange r, by rw [hbr]⟩
      · exact ⟨u, List.mem_append_right _ hBu, fun _ h => h⟩
    let ls2 := ((as.map (termOfVec v) ++ A) ++ B) :: (negT ++ B) :: ls
    have h1 := (ProofExt.refl hpf).cons
      (hpf.weaken hB hsub_neg (by simp [negT, DNF.termWidth_append, hBw]))
    have h2 : ProofExt φ ls ls2 2 :=
      h1.cons (h1.1.cut (List.mem_cons_of_mem _ hA) List.mem_cons_self)
    have hnext : (as.map (termOfVec v) ++ (A ++ B)) ∈ ls2 :=
      List.append_assoc (as.map (termOfVec v)) A B ▸
        (List.mem_cons_self : ((as.map (termOfVec v) ++ A) ++ B) ∈ ls2)
    obtain ⟨ls3, h3, C, hCmem, hCsub⟩ := cut_xorLit_accum v B hBw as (A ++ B)
      (fun x hx => has x (List.mem_cons_of_mem a hx)) h2.1 hnext (h2.2.1 _ hB)
    refine ⟨ls3, (h2.trans h3).mono ?_,
      C, hCmem, fun u hu => (hCsub u hu).elim List.mem_append.1 Or.inr⟩
    simp only [List.length_cons]
    omega

private theorem weaken_splitLit {k : ℕ} {φ : CNF (V × Fin (k + 1))} (c : Clause V) (v : V)
    (pol : Bool) {ls : List (DNF (V × Fin (k + 1)))} (hpf : ResK.IsProof (k + 1) φ ls)
    (hc : xorClauseDNF k c ∈ ls) :
    ResK.IsProof (k + 1) φ
      ((xorLitDNF k (v, pol) ++ xorClauseDNF k (c.filter (· ≠ (v, pol)))) :: ls) := by
  refine weakenSubset hpf hc (fun t ht => ?_) (by simp [DNF.termWidth_append])
  obtain ⟨l, hlc, htl⟩ := List.mem_flatMap.1 ht
  by_cases hlv : l = (v, pol)
  · subst hlv
    exact List.mem_append_left _ htl
  · exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨l, List.mem_filter.2 ⟨hlc, by simp [hlv]⟩, htl⟩)

/-- Simulate a single canonical resolution step `c₁.resolvent c₂ v` in `Res(k + 1)` in at most
`3 * 2 ^ k + 3` lines. -/
private theorem derive_xorResolvent {k : ℕ} {φ : CNF (V × Fin (k + 1))} {c₁ c₂ : Clause V} {v : V}
    {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) φ ls)
    (h₁ : xorClauseDNF k c₁ ∈ ls) (h₂ : xorClauseDNF k c₂ ∈ ls) :
    ∃ ls', ProofExt φ ls ls' (3 * 2 ^ k + 3) ∧ xorClauseDNF k (c₁.resolvent c₂ v) ∈ ls' := by
  let A := xorClauseDNF k (c₁.filter (· ≠ (v, true)))
  let B := xorClauseDNF k (c₂.filter (· ≠ (v, false)))
  have h1 := (ProofExt.refl hpf).cons (weaken_splitLit c₁ v true hpf h₁)
  have h2 := h1.cons (weaken_splitLit c₂ v false h1.1 (List.mem_cons_of_mem _ h₂))
  obtain ⟨ls3, h3, C, hCmem, hCsub⟩ :=
    cut_xorLit_accum v B (termWidth_xorClauseDNF_le k _) (xorVecs k true) A
      (fun a ha => mem_xorVecs.1 ha) h2.1 (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self
  have hsub_res : ∀ u ∈ C, u ∈ xorClauseDNF k (c₁.resolvent c₂ v) := fun u hu => by
    rcases hCsub u hu with hAu | hBu
    · obtain ⟨l, hl, hlu⟩ := List.mem_flatMap.1 hAu
      obtain ⟨hlc, hne⟩ := List.mem_filter.1 hl
      exact List.mem_flatMap.2
        ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hlc, of_decide_eq_true hne⟩), hlu⟩
    · obtain ⟨l, hl, hlu⟩ := List.mem_flatMap.1 hBu
      obtain ⟨hlc, hne⟩ := List.mem_filter.1 hl
      exact List.mem_flatMap.2
        ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hlc, of_decide_eq_true hne⟩), hlu⟩
  refine ⟨_, ((h2.trans h3).cons (weakenSubset h3.1 hCmem hsub_res
    (termWidth_xorClauseDNF_le k _))).mono ?_, List.mem_cons_self⟩
  rw [length_xorVecs]
  omega

/-- Lift a canonical resolution proof `ls` of a `w`-CNF `φ` to a `Res(k + 1)` proof of
`xorLiftCNF k φ` with at most `resKLiftFactor k w * ls.length` lines. -/
private theorem lift_isProof_to_resK {k w : ℕ} {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ w)
    {ls : List (Clause V)} (hpf : φ.IsProof ls) :
    ∃ ls' : List (DNF (V × Fin (k + 1))),
      ResK.IsProof (k + 1) (xorLiftCNF k φ) ls' ∧
      ls'.length ≤ resKLiftFactor k w * ls.length ∧
      ∀ c ∈ ls, xorClauseDNF k c ∈ ls' := by
  induction hpf with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls₁ c _ hc ih =>
    obtain ⟨ls', hpf', hlen', hcov'⟩ := ih
    obtain ⟨ls'', h'', hmem''⟩ := derive_xorClauseDNF hc (hw c hc) hpf'
    refine ⟨ls'', h''.1, ?_,
      fun d hd => (List.mem_cons.1 hd).elim (· ▸ hmem'') (fun h => h''.2.1 _ (hcov' d h))⟩
    have := h''.2.2
    simp only [List.length_cons, Nat.mul_succ, resKLiftFactor, resKAxiomSteps] at hlen' this ⊢
    omega
  | @resolvent ls₁ c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨ls', hpf', hlen', hcov'⟩ := ih
    obtain ⟨ls'', h'', hmem''⟩ := derive_xorResolvent (v := v) hpf' (hcov' c₁ h₁) (hcov' c₂ h₂)
    refine ⟨ls'', h''.1, ?_,
      fun d hd => (List.mem_cons.1 hd).elim (· ▸ hmem'') (fun h => h''.2.1 _ (hcov' d h))⟩
    have := h''.2.2
    simp only [List.length_cons, Nat.mul_succ, resKLiftFactor] at hlen' this ⊢
    omega

/-- Lift a canonical resolution refutation `ls` of a `w`-CNF `φ` to a `Res(k + 1)` refutation of
`xorLiftCNF k φ` of size at most
`((4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w + 3 * 2 ^ k + 4) * ls.length`. -/
theorem lift_refutation_to_resK {k w : ℕ} {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ w)
    {ls : List (Clause V)} (hpf : φ.IsProof ls) (hnil : [] ∈ ls) :
    ResK.RefutableInSize (k + 1) (xorLiftCNF k φ)
      (((4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w + 3 * 2 ^ k + 4) * ls.length) := by
  obtain ⟨ls', hpf', hlen', hcov'⟩ := lift_isProof_to_resK hw hpf
  exact ⟨ls', hpf', hcov' [] hnil, hlen'⟩

end ResKUpper

end Cslib.Logic.PL.ResKHierarchy.Internal
