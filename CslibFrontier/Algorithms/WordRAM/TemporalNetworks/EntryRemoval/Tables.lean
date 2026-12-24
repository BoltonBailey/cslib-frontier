/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Steps
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# The tables of the entry-removal program

Each round finishes a time-point whose negative entries lead to finished ones only. A dispatchable
network always has one, so after `n` rounds the tables are `ExtendedSTNU.worstDist` and
`ExtendedSTNU.waitDist` (`rounds_loop`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-! ### One row of each table -/

private theorem row_eq_update {p q : ℕ} {α : Type*} (A : Fin p → Fin q → α) (F : Fin q → α)
    (x : Fin p) :
    (fun i (j : Fin q) => if i = x ∧ j.val < q then F j else A i j) = Function.update A x F := by
  funext i j
  by_cases hi : i = x
  · subst hi; simp
  · simp [hi]

/-- What the rows of `x` and the matrix `P` have to be for a new row of the tables. -/
private structure Ready (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (σ : St n m) (x : Fin n)
    (M b : ℕ) : Prop where
  net : σ.net = N
  P : σ.P = N.nonnegDist (List.finRange n)
  rN : σ.rN = N.negPart x
  self : N.negPart x x = ⊤
  act k : N.wait x k ≠ ⊤ → N.act k ≠ x
  bd : NetBd N M
  le : n * M ≤ M + b

private theorem Ready.bdP {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {x : Fin n} (h : Ready N σ x M b)
    (i j) :
    Bd (M + b) (σ.P i j) := by
  rw [h.P, ← fw_eq_nonnegDist]; exact (bd_fw h.bd le_rfl i j).mono h.le

private theorem fillT_loop {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {x : Fin n} (h : Holds w ws σ s)
    (hw : Room w (M + b)) (hR : Ready N σ x M b) (hT : ∀ i j, Bd b (σ.T i j)) :
    HT w s (forRangeProg fillT (⟨n, m, ws⟩, x) n) ((5 * n + 8 * m + 2) * n) fun _ t =>
      Holds w ws { σ with T := Function.update σ.T x (nextT N σ.T x) } t := by
  obtain rfl := hR.net
  refine loop (fun k t => Holds w ws { σ with
    T := fun i j => if i = x ∧ j.val < k then nextT σ.net σ.T x j else σ.T i j } t)
    (by simpa using h) (fun y t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  have hneg : ∀ z, Bd M (σ.rN z) := fun z => by rw [hR.rN]; exact bd_negPart hR.bd
  have hne : ∀ z, z ≠ x →
      (if z = x ∧ y.val < y.val then nextT σ.net σ.T x y else σ.T z y) = σ.T z y :=
    fun z _ => by simp
  unfold fillT
  refine rd (ht.lt_P x y) (ht.P x y) ?_
  refine cl (ht.wr_T x y (hw.code (hR.bdP x y))) fun _ _ h₁ => ?_
  refine cl (stepT_loop h₁ hw x y (f := fun z => σ.T z y)
    (fun z hz => (set2_ne _ _ _ _ hz).trans (hne z hz)) (by simp [hR.rN, hR.self])
    hneg (fun z => hT z y) (by simpa using hR.bdP x y)) fun _ _ h₂ => ?_
  have hb₁ : Bd (M + b) (σ.P x y ⊓ Finset.univ.inf fun z => σ.rN z + σ.T z y) :=
    (hR.bdP x y).inf (bd_finset_inf _ fun z _ => (hneg z).add (hT z y))
  refine (stepW_loop h₂ hw x y (f := fun z => σ.T z y)
    (fun z hz =>
      (set2_ne _ _ _ _ hz).trans ((set2_ne _ _ _ _ hz).trans (hne z hz))) hR.act
    (hR.bd.wait x) (fun z => hT z y) (fun z => hR.bdP z y)
    (by simpa using hb₁)).mono (by omega) fun _ _ h₃ => h₃.cast ?_
  simp only [set2_self, set2_set2]
  congr 1
  rw [← set2_row σ.T (nextT σ.net σ.T x) x y]
  congr 1
  rw [nextT, hR.P, hR.rN]

private theorem fillQ_loop {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {x : Fin n} (h : Holds w ws σ s)
    (hw : Room w (M + b)) (hR : Ready N σ x M b) (hQ : ∀ i k, Bd b (σ.Q i k)) :
    HT w s (forRangeProg fillQ (⟨n, m, ws⟩, x) m) ((5 * n + 5) * m) fun _ t =>
      Holds w ws { σ with Q := Function.update σ.Q x (nextQ N σ.Q x) } t := by
  obtain rfl := hR.net
  refine loop (fun k t => Holds w ws { σ with
    Q := fun i j => if i = x ∧ j.val < k then nextQ σ.net σ.Q x j else σ.Q i j } t)
    (by simpa using h) (fun k t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  have hneg : ∀ z, Bd M (σ.rN z) := fun z => by rw [hR.rN]; exact bd_negPart hR.bd
  have hw' : ∀ {v}, Bd M v → Bd (M + b) v := fun h => h.mono (by omega)
  have hu := bd_neg (hR.bd.upper k)
  set c : WithTop ℤ := σ.net.wait x k ⊓
    if σ.net.tgt k = x then ((-σ.net.upper k : ℤ) : WithTop ℤ) else ⊤ with hc
  have hcb : Bd M c := (hR.bd.wait x k).inf (by split_ifs; exacts [hu, bd_top])
  have hcode : (if (σ.net.tgt k : ℕ) = x then
      encodeDist (σ.net.wait x k ⊓ ((-σ.net.upper k : ℤ) : WithTop ℤ))
      else encodeDist (σ.net.wait x k)) = encodeDist c := by
    simp only [Fin.val_inj, hc]; split_ifs <;> simp
  unfold fillQ
  refine rd (ht.lt_wait x k) (ht.wait x k) <| rd (ht.lt_tgt k) (ht.tgt k) <|
    rd (ht.lt_upp k) (ht.upp k) ?_
  refine cl (ht.negT (hw.succ (hw' (hR.bd.upper k)))) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (minT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  dsimp only
  rw [hcode]
  refine cl (h₁.wr_Q x k (hw.code (hw' hcb))) fun _ _ h₂ => ?_
  refine (stepQ_loop h₂ hw x k (f := fun z => σ.Q z k)
    (fun z hz => (set2_ne _ _ _ _ hz).trans (by simp [hz])) (by simp [hR.rN, hR.self])
    hneg (fun z => hQ z k) (by simpa using hw' hcb)).mono (by omega) fun _ _ h₃ => h₃.cast ?_
  simp only [set2_self, set2_set2]
  congr 1
  rw [← set2_row σ.Q (nextQ σ.net σ.Q x) x k]
  congr 1
  rw [nextQ, hR.rN]

/-! ### The next time-point -/

private theorem readyStep_loop (h : Holds w ws σ s) (x : ℕ) :
    HT w s (forRangeFoldProg readyStep (⟨n, m, ws⟩, x) n 1) (2 * n) fun r t =>
      (r = if ∀ z, σ.rN z ≠ ⊤ → σ.done z = true then 1 else 0) ∧ Holds w ws σ t := by
  refine foldLoop (fun k r t => (r = if ∀ z : Fin n, z.val < k → σ.rN z ≠ ⊤ → σ.done z = true
    then 1 else 0) ∧ Holds w ws σ t) ⟨by simp, h⟩ (fun z r t ⟨hr, ht⟩ => ?_)
    fun r t ⟨hr, ht⟩ => ⟨by simpa using hr, ht⟩
  have key : (∀ i : Fin n, i.val < z.val + 1 → σ.rN i ≠ ⊤ → σ.done i = true) ↔
      (∀ i : Fin n, i.val < z.val → σ.rN i ≠ ⊤ → σ.done i = true) ∧
        (σ.rN z ≠ ⊤ → σ.done z = true) := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h z (by omega)⟩
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hz : i = z
      · subst hz; exact h₂
      · exact h₁ i (by have : i.val ≠ z.val := fun h => hz (Fin.ext h)
                       omega)
  unfold readyStep
  refine rd (ht.lt_rN z) (ht.rN z) <| rd (ht.lt_done z) (ht.done z) ?_
  simp only [BellmanFord.encodeDist_eq_one_iff, key]
  by_cases h₁ : σ.rN z = ⊤
  · rw [ite_eq_left h₁]
    exact .pure ⟨by rw [hr]; simp [h₁], ht⟩
  · rw [ite_eq_right h₁]
    cases h₂ : σ.done z
    · exact .pure ⟨by simp [h₁], ht⟩
    · exact .pure ⟨by rw [hr]; simp, ht⟩

/-- `r` is a time-point that is not finished but whose negative entries lead to finished ones, or
`n` if there is none below `k`. -/
private def Found (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (dn : Fin n → Bool) (k r : ℕ) : Prop :=
  (r = n ∧ ∀ x : Fin n, x.val < k → dn x = false → ∃ z, N.negPart x z ≠ ⊤ ∧ dn z = false) ∨
    ∃ x : Fin n, r = x ∧ dn x = false ∧ ∀ z, N.negPart x z ≠ ⊤ → dn z = true

private theorem findStep_loop (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M) :
    HT w s (forRangeFoldProg findStep ⟨n, m, ws⟩ n n) ((9 * n + 21 * m + 2) * n) fun r t =>
      Found σ.net σ.done n r ∧ ∃ rN rP, Holds w ws { σ with rN := rN, rP := rP } t := by
  refine foldLoop (fun k r t => Found σ.net σ.done k r ∧
    ∃ rN rP, Holds w ws { σ with rN := rN, rP := rP } t)
    ⟨.inl ⟨rfl, by simp⟩, σ.rN, σ.rP, h⟩ (fun x r t ⟨hr, rN, rP, ht⟩ => ?_) fun _ _ h => h
  have keep (hx : σ.done x = false → ∃ z, σ.net.negPart x z ≠ ⊤ ∧ σ.done z = false) :
      Found σ.net σ.done (x + 1) r := hr.imp_left fun ⟨h₁, h₂⟩ => ⟨h₁, fun i hi => by
    by_cases hix : i = x
    · subst hix; exact hx
    · exact h₂ i (by have : i.val ≠ x.val := fun h => hix (Fin.ext h)
                     omega)⟩
  unfold findStep
  refine rd (ht.lt_done x) (ht.done x) ?_
  cases hd : σ.done x
  · simp only [Bool.toNat_false, ite_true]
    refine cl (rowProg_triple ht hw hN x) fun _ _ h₁ => ?_
    refine cl (readyStep_loop h₁ x) fun _ _ h₂ => ?_
    obtain ⟨rfl, h₂⟩ := h₂
    by_cases hc : ∀ z, σ.net.negPart x z ≠ ⊤ → σ.done z = true
    · rw [ite_eq_left (show (if ∀ z, σ.net.negPart x z ≠ ⊤ → σ.done z = true then 1 else 0) = 1 from
        ite_eq_left hc)]
      exact Memory.FramedTriple.pure ⟨.inr ⟨x, rfl, hd, hc⟩, _, _, h₂⟩
    · have hc' : ¬ ∀ z, σ.net.negPart x z ≠ ⊤ → σ.done z = true := hc
      simp only [hc', ite_false, zero_ne_one]
      push Not at hc
      obtain ⟨z, hz₁, hz₂⟩ := hc
      exact Memory.FramedTriple.pure ⟨keep fun _ => ⟨z, hz₁, by simpa using hz₂⟩, _, _, h₂⟩
  · simp only [Bool.toNat_true, one_ne_zero, ite_false]
    exact .pure ⟨keep fun h => by simp [hd] at h, _, _, ht⟩

/-! ### All rounds -/

private theorem Rounds.mono {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {S : Finset (Fin n)}
    {T : Fin n → Fin n → WithTop ℤ} {Q : Fin n → Fin m → WithTop ℤ} {c : ℕ}
    (h : Rounds N S T Q b) (hbc : b ≤ c) : Rounds N S T Q c :=
  ⟨h.dist, h.wait, fun x y => (h.bdT x y).mono hbc, fun x k => (h.bdQ x k).mono hbc⟩

/-- After `r` rounds at least `r` time-points are finished. -/
private def Tables (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (M r : ℕ) (σ : St n m) : Prop :=
  σ.net = N ∧ σ.P = N.nonnegDist (List.finRange n) ∧ ∃ S : Finset (Fin n),
    (∀ z, σ.done z = decide (z ∈ S)) ∧ Rounds N S σ.T σ.Q (n * M + r * M) ∧ r ≤ S.card

private theorem round_triple {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {r : ℕ} (h : Holds w ws σ s)
    (hw : Room w (2 * (n * M) + M)) (hbd : NetBd N M) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hσ : Tables N M r σ) (hr : r < n) (i : ℕ) :
    HT w s (round (⟨n, m, ws⟩, i)) ((9 * n + 21 * m + 2) * n + (5 * n + 8 * m + 2) * n +
      (5 * n + 5) * m + 7 * n + 21 * m + 3) fun _ t => ∃ σ', Tables N M (r + 1) σ' ∧
        Holds w ws σ' t := by
  obtain ⟨rfl, hP, S, hS, hR, hcard⟩ := hσ
  have hrM : (r + 1) * M ≤ n * M := Nat.mul_le_mul_right M hr
  have hrM' : (r + 1) * M = r * M + M := by ring
  have hwM : Room w M := hw.mono (by omega)
  unfold round
  refine rd h.pos rfl ?_
  refine cl (findStep_loop h hwM hbd) fun x t ⟨hx, rN, rP, ht⟩ => ?_
  rcases hx with ⟨rfl, hx⟩ | ⟨x, rfl, hxd, hx⟩
  · have huniv : S = Finset.univ := by
      by_contra hne
      obtain ⟨x, hxS, hxt⟩ := hD.exists_negPart_eq_top hN Sᶜ
        (Finset.ne_empty_iff_nonempty.mp fun h => hne (by simpa using h))
      obtain ⟨z, hz, hzd⟩ := hx x x.isLt (by simpa [hS] using hxS)
      exact hz (hxt z (by simpa [hS] using hzd))
    simp only [ite_true]
    refine .pure ⟨{ σ with rN := rN, rP := rP }, ⟨rfl, hP, S, hS, hR.mono (by omega), ?_⟩, ht⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]; exact hr
  · have hxn : ¬ x.val = n := x.isLt.ne
    have hxS : x ∉ S := by simpa [hS] using hxd
    have htop : ∀ z, z ∉ S → σ.net.negPart x z = ⊤ := fun z hz => by
      by_contra hne; exact hz (by simpa [hS] using hx z hne)
    simp only [hxn, ite_false]
    refine cl (rowProg_triple ht hwM hbd x) fun _ _ h₁ => ?_
    have hrdy : Ready σ.net { σ with rN := σ.net.negPart x, rP := σ.net.nonnegPart x } x M
        (n * M + r * M) :=
      { net := rfl, P := hP, rN := rfl, self := htop x hxS
        act := fun k hk he => negPart_act_ne_top hN hk (he ▸ htop x hxS)
        bd := hbd, le := by omega }
    have hw' : Room w (M + (n * M + r * M)) := hw.mono (by omega)
    refine cl (fillT_loop h₁ hw' hrdy hR.bdT) fun _ _ h₂ => ?_
    refine cl (fillQ_loop h₂ hw' { hrdy with } hR.bdQ) fun _ _ h₃ => ?_
    refine (h₃.wr_done x (v := true) (hw.fits.of_le (by simp))).mono (by omega)
      fun _ _ h₄ => ⟨{ σ with
        T := Function.update σ.T x (nextT σ.net σ.T x), Q :=
          Function.update σ.Q x (nextQ σ.net σ.Q x)
        done := Function.update σ.done x true, rN := σ.net.negPart x, rP := σ.net.nonnegPart x },
        ⟨rfl, hP, insert x S, fun z => ?_,
        (hR.next hD hN hbd (by omega) htop).mono (by omega), ?_⟩, h₄⟩
    · by_cases hz : z = x
      · subst hz; simp
      · simp [hz, hS]
    · rw [Finset.card_insert_of_notMem hxS]; omega

theorem rounds_loop {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (h : Holds w ws σ s)
    (hw : Room w (2 * (n * M) + M)) (hbd : NetBd N M) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hnet : σ.net = N) (hP : σ.P = N.nonnegDist (List.finRange n)) (hdone : ∀ z, σ.done z = false)
    (hT : ∀ i j, Bd (n * M) (σ.T i j)) (hQ : ∀ i k, Bd (n * M) (σ.Q i k)) :
    HT w s (forRangeProg round ⟨n, m, ws⟩ n) (((9 * n + 21 * m + 2) * n +
      (5 * n + 8 * m + 2) * n + (5 * n + 5) * m + 7 * n + 21 * m + 3) * n) fun _ t =>
        ∃ σ', σ'.net = N ∧ σ'.T = N.worstDist (List.finRange n) ∧
          σ'.Q = N.waitDist (List.finRange n) ∧ (∀ i j, Bd (2 * (n * M)) (σ'.T i j)) ∧
          (∀ i k, Bd (2 * (n * M)) (σ'.Q i k)) ∧ Holds w ws σ' t := by
  have hσ : Tables N M 0 σ := ⟨hnet, hP, ∅, by simpa using hdone,
    ⟨by simp, by simp, by simpa using hT, by simpa using hQ⟩, by simp⟩
  refine loop (fun r t => ∃ σ', Tables N M r σ' ∧ Holds w ws σ' t) ⟨σ, hσ, h⟩
    (fun r t ⟨σ', hσ', ht⟩ => round_triple ht hw hbd hD hN hσ' r.isLt r) ?_
  rintro t ⟨σ', ⟨hnet, -, S, -, hR, hcard⟩, ht⟩
  have huniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hcard))
  subst huniv
  exact ⟨σ', hnet, funext₂ fun x y => hR.dist x (Finset.mem_univ x) y,
    funext₂ fun x k => hR.wait x (Finset.mem_univ x) k, fun i j => (hR.bdT i j).mono (by omega),
    fun i k => (hR.bdQ i k).mono (by omega), ht⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
