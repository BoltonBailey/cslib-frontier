/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Phase2Attractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermEval
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 3a: Sign-Magnitude Matrix Representation and Initialization

Defines the canonical sign-magnitude integer encoding invariant (`IsCanonSM`), the row-major
matrix memory invariant (`MatCanonSM`), the raw reduced system entry (`rawPermEntry`), and Stage 1
(`buildMatProg`) of Phase 3 of the LP-free permutation-order Simple Stochastic Game solver:
initializing `[2I - A_π | b_π]` in `[matSignBase, nextSignBase)` and seeding initial active
reachability flags in `[reachBase, escBase)` in `O((r + 1) ^ 2)` Word-RAM operations.

## Main definitions

* `IsCanonSM`: canonical sign-magnitude representation (`sign ∈ {0, 1}`, zero uses sign `0`).
* `rawPermEntry`: entry `(i, j)` of the unreduced `[2I - A_π | b_π]` table for permutation `π`.
* `MatCanonSM`: memory invariant stating that `[matSignBase, nextSignBase)` holds a matrix in
  canonical sign-magnitude form.
* `buildMatProg`, `BuildMatSafe`: Stage 1 Word-RAM matrix-initialization program and safety
  precondition.

## Main results

* `IsCanonSM.natAbs_eq`, `IsCanonSM.of_nonneg`, `IsCanonSM.neg_iff`: sign-magnitude arithmetic
  characterizations shared across Phase 3 stages.
* `MatCanonSM.of_modifies`: frame preservation for `MatCanonSM` outside
  `[matSignBase, nextSignBase)`.
* `realizes_buildMatProg`: `Basis.exact` realization certificate for `buildMatProg`.
* `buildMatProg_spec`: functional correctness and `(2 * r + 20) * r` memory-cost bound for
  `buildMatProg`.

## Implementation notes

* All inner step programs (`zeroRowStep`, `decMatEntry`, `maybeDecMat`, `buildMatRowStep`),
  their structured argument records (`RowInitArgs`, `MatCellArgs`), their `Prop`-structure safety
  predicates, and their `realize` / `FramedTriple` lemmas remain `private`; only the Stage 1
  entry point `buildMatProg` and the shared sign-magnitude invariants are exported.
* Row-major index bounds and distinctness use `stride_omega` and `List.fin_mul_add_inj`, and
  `buildMatRowStep_spec` drives the `do`-block directly with `framed_triple`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-! ## Canonical sign-magnitude representation and matrix memory invariant -/

/-- Canonical sign-magnitude representation of an integer `z` (`sg ∈ {0, 1}`, `0` uses `sg = 0`). -/
structure IsCanonSM (sg mg : ℕ) (z : ℤ) : Prop where
  /-- The sign word is either `0` (nonnegative) or `1` (strictly negative). -/
  sign_bits : sg = 0 ∨ sg = 1
  /-- Negative sign implies a strictly positive magnitude (no `-0`). -/
  mag_pos : sg = 1 → 0 < mg
  /-- Decoding `(sg, mg)` recovers `z`. -/
  decode_eq : decodeSM sg mg = z

/-- Any natural number is canonically represented with sign `0`. -/
theorem IsCanonSM.ofNat (m : ℕ) : IsCanonSM 0 m (m : ℤ) where
  sign_bits := Or.inl rfl
  mag_pos h := absurd h (by decide)
  decode_eq := rfl

section CanonSM

variable {sg mg : ℕ} {z : ℤ}

/-- The magnitude of a canonical sign-magnitude representation equals `z.natAbs`. -/
theorem IsCanonSM.natAbs_eq (h : IsCanonSM sg mg z) : mg = z.natAbs := by
  obtain ⟨rfl | rfl, _, rfl⟩ := h <;> simp [decodeSM]

/-- A canonical sign-magnitude representation of a nonnegative integer has sign `0`. -/
theorem IsCanonSM.of_nonneg (h : IsCanonSM sg mg z) (hz : 0 ≤ z) :
    sg = 0 ∧ (mg : ℤ) = z := by
  obtain ⟨rfl | rfl, hpos, rfl⟩ := h
  · exact ⟨rfl, rfl⟩
  · exact absurd hz (by simp [decodeSM, (hpos rfl).ne'])

/-- A canonical sign-magnitude pair encodes a strictly negative integer iff `sg = 1 ∧ 0 < mg`. -/
theorem IsCanonSM.neg_iff (h : IsCanonSM sg mg z) : (sg = 1 ∧ 0 < mg) ↔ z < 0 := by
  obtain ⟨rfl | rfl, hpos, rfl⟩ := h
  · simp [decodeSM]
  · simp [decodeSM, hpos rfl]

end CanonSM

/-- Unreduced `[2I - A_π | b_π]` table entry at row `i` and column `j` before zeroing inactive
rows and columns. -/
@[expose] def rawPermEntry (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) (j : Fin (G.r + 1)) : ℤ :=
  if hj : j.val < G.r then halfAvgMMatrix (G.permMatrix π) i ⟨j.val, hj⟩ else G.permRhs π i

/-- Memory invariant stating that the row-major matrix buffers `[matSignBase p, nextSignBase p)`
store the `r × (r + 1)` integer matrix `f` in canonical sign-magnitude representation. -/
@[expose] def MatCanonSM (p : SSGParams) (f : Fin p.r → Fin (p.r + 1) → ℤ)
    (s : Memory.State) : Prop :=
  ∀ (a : Fin p.r) (b : Fin (p.r + 1)),
    IsCanonSM (s.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
      (s.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (f a b)

/-- Frame preservation for `MatCanonSM` across modifications outside
`[matSignBase p, nextSignBase p)`. -/
theorem MatCanonSM.of_modifies {p : SSGParams} {S : Set ℕ} {s t : Memory.State}
    {f : Fin p.r → Fin (p.r + 1) → ℤ} (hfr : memEnd p ≤ s.frontier)
    (hmod : Memory.Modifies S s t)
    (hdisj : ∀ a ∈ S, a < matSignBase p ∨ nextSignBase p ≤ a)
    (hm : MatCanonSM p f s) :
    MatCanonSM p f t := fun a b => by
  have hmul : a.val * (p.r + 1) + b.val < p.r * (p.r + 1) := by stride_omega [a.isLt, b.isLt]
  have heq (addr : ℕ) (hlo : matSignBase p ≤ addr) (hhi : addr < nextSignBase p) :
      t.mem addr = s.mem addr :=
    hmod.2 addr (by wram_omega) fun h => (hdisj addr h).elim (by omega) (by omega)
  rw [heq _ (by wram_omega) (by wram_omega), heq _ (by wram_omega) (by wram_omega)]
  exact hm a b

/-! ## Stage 1 program and Word-RAM realization -/

private structure RowInitArgs where
  params : SSGParams
  row : ℕ

private word_enc_structure rowInitArgsWords : RowInitArgs where
  params : ssgParamsWords, row : wordWords

private instance : WordEncoding RowInitArgs := ⟨5, rowInitArgsWords⟩

private structure MatCellArgs where
  params : SSGParams
  row : ℕ
  col : ℕ

private word_enc_structure matCellArgsWords : MatCellArgs where
  params : ssgParamsWords, row : wordWords, col : wordWords

private instance : WordEncoding MatCellArgs := ⟨6, matCellArgsWords⟩

private def zeroRowStep (d : RowInitArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let i := d.1.row
  let j := d.2
  let idx := i * (p.r + 1) + j
  Memory.write (matSignBase p + idx) 0
  Memory.write (matMagBase p + idx) 0
  pure (j + 1)

private def decMatEntry (d : MatCellArgs) : Memory.Prog Unit := do
  let p := d.params
  let i := d.row
  let j := d.col
  let idx := i * (p.r + 1) + j
  let s ← Memory.read (matSignBase p + idx)
  let m ← Memory.read (matMagBase p + idx)
  if s = 0 then
    if m = 0 then
      Memory.write (matSignBase p + idx) 1
      Memory.write (matMagBase p + idx) 1
    else
      Memory.write (matMagBase p + idx) (m - 1)
  else
    Memory.write (matMagBase p + idx) (m + 1)

private def maybeDecMat (d : MatCellArgs) : Memory.Prog Unit := do
  let p := d.params
  let i := d.row
  let rk := d.col
  if 0 < rk ∧ rk ≤ p.r then
    decMatEntry ⟨p, i, rk - 1⟩

private def buildMatRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0
  Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2
  let pi ← Memory.read (permBase p + i)
  let u ← Memory.read (randBase p + pi)
  let l ← Memory.read (avgLAddr p u)
  let r' ← Memory.read (avgRAddr p u)
  let rkl ← Memory.read (rankBase p + l)
  let rkr ← Memory.read (rankBase p + r')
  let mutRhs0 := if rkl = p.r + 1 then 1 else 0
  let mutRhs := mutRhs0 + (if rkr = p.r + 1 then 1 else 0)
  Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs
  Memory.write (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  maybeDecMat ⟨p, i, rkl⟩
  maybeDecMat ⟨p, i, rkr⟩
  pure (i + 1)

/-- Stage 1 Word-RAM subroutine: builds `[2I - A_π | b_π]` in canonical sign-magnitude form and
seeds `reach[i] = 1` iff `0 < permRhs π i`. -/
def buildMatProg (p : SSGParams) : Memory.Prog ℕ :=
  iterate buildMatRowStep p p.r 0

private def BuildMatRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  let m1 := Function.update
    ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨d.1, d.2⟩ (d.1.r + 1) 0)).mem
    (matMagBase d.1 + (d.2 * (d.1.r + 1) + d.2)) 2
  let pi := m1 (permBase d.1 + d.2)
  let u := m1 (randBase d.1 + pi)
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r ∧ pi < d.1.r ∧ u < d.1.n ∧
    m1 (avgLAddr d.1 u) < d.1.n ∧ m1 (avgRAddr d.1 u) < d.1.n

/-- Word-width and address safety precondition for `buildMatProg`. -/
def BuildMatSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  iterationSafe buildMatRowStep BuildMatRowSafe w p p.r 0 s

private theorem realizes_zeroRowStep :
    Realizes .exact zeroRowStep WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold zeroRowStep
  realize with hv
  all_goals
    rcases hv with ⟨⟨h1, _⟩, ⟨h2, _⟩, _⟩
    dsimp only [StateTransitionSpec.stepFn, Memory.step_write, Memory.valid] at h1 h2
    fits

private theorem realizes_decMatEntry :
    Realizes .exact decMatEntry WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold decMatEntry
  realize with hv
  all_goals
    rcases hv with ⟨h1, h2, h3⟩
    dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2 h3
    first
    | omega
    | fits
    | wram_omega
    | ( simp_all only [↓reduceIte]
        exact h3.1.2 )

private theorem realizes_maybeDecMat :
    Realizes .exact maybeDecMat WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold maybeDecMat
  realize [realizes_decMatEntry]
  omega

private theorem realizes_buildMatRowStep :
    Realizes .exact buildMatRowStep WordEncoding.encode WordEncoding.encode
      BuildMatRowSafe (fun _ _ => 0) := by
  unfold buildMatRowStep
  realize [realizes_zeroRowStep, realizes_maybeDecMat]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hpi, hu, hl, hr'⟩ := h
    first | omega | exact hw.of_le (by stride_omega)

/-- `Basis.exact` realization certificate for `buildMatProg`. -/
theorem realizes_buildMatProg :
    Realizes .exact buildMatProg WordEncoding.encode WordEncoding.encode
      BuildMatSafe (fun _ _ => 0) := by
  unfold buildMatProg
  realize [realizes_buildMatRowStep]
  exact h

/-! ## Stage 1 functional specification and `O((r + 1)^2)` cost -/

private theorem decMatEntry_spec {w : ℕ} {p : SSGParams} {i j : ℕ} {z : ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r) (hj : j ≤ p.r)
    (hsm : IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) z)
    (hm_le : s.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 2) :
    Memory.FramedTriple w s (decMatEntry ⟨p, i, j⟩) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j))) (z - 1) ∧
        ∀ a, a ≠ matSignBase p + (i * (p.r + 1) + j) →
          a ≠ matMagBase p + (i * (p.r + 1) + j) → t.mem a = s.mem a := by
  obtain ⟨hw, _, hrn, hsn, hfr⟩ := hbase
  have hmul : i * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
  unfold decMatEntry
  obtain ⟨h0 | h1, hpos, rfl⟩ := hsm
  · by_cases hm0 : s.mem (matMagBase p + (i * (p.r + 1) + j)) = 0
    · framed_triple [h0, hm0]
      refine ⟨?_, fun a ha1 ha2 => by update_simp⟩
      update_simp
      exact ⟨Or.inr rfl, fun _ => Nat.one_pos, by simp [decodeSM, h0, hm0]⟩
    · framed_triple [h0, hm0]
      refine ⟨?_, fun a _ ha2 => Function.update_of_ne ha2 _ _⟩
      update_simp
      exact ⟨Or.inl h0, by simp [h0], by simp only [decodeSM, h0, ↓reduceIte]; omega⟩
  · framed_triple [show s.mem (matSignBase p + (i * (p.r + 1) + j)) ≠ 0 by omega]
    refine ⟨?_, fun a _ ha2 => Function.update_of_ne ha2 _ _⟩
    update_simp
    exact ⟨Or.inr h1, fun _ => Nat.succ_pos _,
      by simp only [decodeSM, h1, one_ne_zero, ↓reduceIte]; omega⟩

private theorem maybeDecMat_spec {w : ℕ} {p : SSGParams} {i rk : ℕ}
    {rowZ : ℕ → ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r)
    (hrow : ∀ j ≤ p.r, IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) (rowZ j))
    (hz : 0 < rk → rk ≤ p.r → |rowZ (rk - 1)| ≤ 2) :
    Memory.FramedTriple w s (maybeDecMat ⟨p, i, rk⟩) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        (∀ j ≤ p.r, IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j)))
          (rowZ j - if 0 < rk ∧ rk ≤ p.r ∧ j = rk - 1 then 1 else 0)) ∧
        ∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
            a ≠ matMagBase p + (i * (p.r + 1) + j)) → t.mem a = s.mem a := by
  dsimp only [maybeDecMat]
  split_ifs with hcond
  · have hjm : rk - 1 ≤ p.r := by omega
    refine (decMatEntry_spec hbase hi hjm (hrow _ hjm) (Int.ofNat_le.mp <|
      (hrow _ hjm).natAbs_eq.symm ▸ Int.natCast_natAbs _ ▸ hz hcond.1 hcond.2)).mono
      le_rfl fun _ t ⟨hdec, hother⟩ =>
        ⟨fun j hj => ?_, fun a ha => hother a (ha _ hjm).1 (ha _ hjm).2⟩
    by_cases hjeq : j = rk - 1
    · simpa [hjeq, hcond.1, hcond.2] using hdec
    · rw [ite_eq_right fun ⟨_, _, h⟩ => hjeq h, sub_zero,
        hother _ (by omega) (by stride_omega), hother _ (by stride_omega) (by omega)]
      exact hrow j hj
  · exact (Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (metaBase p))
      ⟨fun j hj => by
        simpa [ite_eq_right fun h : 0 < rk ∧ rk ≤ p.r ∧ j = rk - 1 => hcond ⟨h.1, h.2.1⟩] using
          hrow j hj,
        fun _ _ => rfl⟩).mono (Nat.zero_le _) fun _ _ h => h

private theorem zeroRow_spec {w : ℕ} {p : SSGParams} {i : ℕ} {t : Memory.State}
    (hi : i < p.r) (ht_base : ssgBaseSafe w p t) :
    Memory.FramedTriple w t (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0) (2 * (p.r + 1))
      (Set.Ico (reachBase p) (metaBase p))
      fun _ t' =>
        (∀ j ≤ p.r, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
          t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
        (∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
          a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a) :=
  (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k jj t' => jj = k ∧
      (∀ j < k, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
        t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
      (∀ a, (∀ j < k, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
        a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a))
    ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
    (fun k hk jj t' ⟨hjj, hdone, hkeep⟩ hmod' => by
      subst jj
      have ⟨hw, _, _, _, hfr_t'⟩ := ssgBaseSafe_of_modifies ht_base hmod'
      have hmul : i * (p.r + 1) + k < p.r * (p.r + 1) := by stride_omega
      refine ⟨trivial, ?_⟩
      unfold zeroRowStep
      framed_triple
      exact ⟨rfl, Nat.forall_lt_succ_right.2
        ⟨fun j hj => by update_simp using hdone j hj, by update_simp, by update_simp⟩,
        fun a ha => by
          have ⟨h1, h2⟩ := ha k (Nat.lt_succ_self k)
          update_simp using hkeep a fun j hj => ha j (Nat.lt_succ_of_lt hj)⟩)
    fun _ t' ⟨_, hdone, hkeep⟩ _ =>
      ⟨fun j hj => hdone j (by omega), fun a ha => hkeep a fun j hj => ha j (by omega)⟩).2

private theorem buildMatRowStep_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {i : ℕ}
    {t : Memory.State} (hi : i < (pInst inst).r) (ht_base : ssgBaseSafe w (pInst inst) t)
    (ht_in : InputIntact inst t) (ht_rand : RandListIntact inst t)
    (ht_perm : PermIntact inst l t)
    (ht_attr : AttrResultIntact inst (permOfList ht_perm.1) t)
    (hprev_m : ∀ i' : Fin inst.game.r, i'.val < i → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game (permOfList ht_perm.1) i' j))
    (hprev_r : ∀ i' : Fin inst.game.r, i'.val < i →
      t.mem (reachBase (pInst inst) + i'.val) =
        if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) :
    BuildMatRowSafe w (pInst inst, i) t ∧
      Memory.FramedTriple w t (buildMatRowStep (pInst inst, i)) (2 * (pInst inst).r + 20)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun idx t' => idx = i + 1 ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 → ∀ j : Fin (inst.game.r + 1),
            IsCanonSM (t'.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (t'.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (rawPermEntry inst.game (permOfList ht_perm.1) i' j)) ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 →
            t'.mem (reachBase (pInst inst) + i'.val) =
              if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) := by
  set p := pInst inst
  have ⟨hw, hwpow, hrn, hsn, hfr_t⟩ := ht_base
  let π := permOfList ht_perm.1
  obtain ⟨_, t0, -, ht0_st, hft_z, ht0_mod, ht0_z, ht0_keep⟩ := (zeroRow_spec hi ht_base).exists_eq
  have ht0_base@⟨_, _, _, _, hfr_t0⟩ := ssgBaseSafe_of_modifies ht_base ht0_mod
  have hmul_ii : i * (p.r + 1) + i < p.r * (p.r + 1) := by stride_omega
  have hmul_ir : i * (p.r + 1) + p.r < p.r * (p.r + 1) := by stride_omega
  let m1 := Function.update t0.mem (matMagBase p + (i * (p.r + 1) + i)) 2
  have hread {a v : ℕ} (ha : a < matSignBase p) (hv : t.mem a = v) : m1 a = v :=
    ((Function.update_of_ne (by wram_omega) _ _).trans <|
      ht0_keep a fun _ _ => ⟨by wram_omega, by wram_omega⟩).trans hv
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  let u := inst.game.randomVertex (π iFin)
  let lv := inst.game.avgLeft u
  let rv := inst.game.avgRight u
  let rkl := inst.game.permRank π lv
  let rkr := inst.game.permRank π rv
  have hpi_eq : m1 (permBase p + i) = (π iFin).val :=
    hread (by wram_omega) ((ht_perm.2 i hi).trans (permOfList_apply_val ht_perm.1 iFin).symm)
  have hu_eq : m1 (randBase p + (π iFin).val) = u.val :=
    hread (by wram_omega [(π iFin).isLt]) (ht_rand _)
  have hl_eq : m1 (avgLAddr p u.val) = lv.val := hread (by wram_omega [u.isLt]) (ht_in.avgL u)
  have hr_eq : m1 (avgRAddr p u.val) = rv.val := hread (by wram_omega [u.isLt]) (ht_in.avgR u)
  have hrkl : m1 (rankBase p + lv.val) = rkl := hread (by wram_omega [lv.isLt]) (ht_attr.rank_eq _)
  have hrkr : m1 (rankBase p + rv.val) = rkr := hread (by wram_omega [rv.isLt]) (ht_attr.rank_eq _)
  let mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  let t2 : Memory.State :=
    ⟨Function.update (Function.update m1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
      (reachBase p + i) (if 0 < mutRhs then 1 else 0), t0.frontier⟩
  have ht2_row j (hj : j ≤ p.r) : IsCanonSM (t2.mem (matSignBase p + (i * (p.r + 1) + j)))
      (t2.mem (matMagBase p + (i * (p.r + 1) + j)))
      (if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) := by
    dsimp only [t2, m1]
    split_ifs <;> update_simp <;> rw [(ht0_z j hj).1] <;>
      (try rw [(ht0_z j hj).2]) <;> exact IsCanonSM.ofNat _
  obtain ⟨_, t3, -, -, hft_d1, hd1_mod, ht3_row, ht3_k⟩ := (maybeDecMat_spec (rk := rkl) (s := t2)
    ht0_base hi ht2_row fun _ _ => abs_le.mpr (by split_ifs <;> omega)).exists_eq
  obtain ⟨_, t4, -, -, hft_d2, -, ht4_row, ht4_k⟩ := (maybeDecMat_spec (rk := rkr)
    (ssgBaseSafe_of_modifies (s := t2) ht0_base hd1_mod) hi ht3_row
    fun _ _ => abs_le.mpr (by split_ifs <;> omega)).exists_eq
  have ⟨hpr, hpn⟩ : p.r = inst.game.r ∧ p.n = inst.game.n := ⟨rfl, rfl⟩
  refine ⟨⟨ht_base, hi, by
    rw [ht0_st, show Function.update t0.mem (matMagBase p + (i * (p.r + 1) + i)) 2 = m1 from rfl,
      hpi_eq, hu_eq, hl_eq, hr_eq]
    exact ⟨(π iFin).isLt, u.isLt, lv.isLt, rv.isLt⟩⟩, ?_⟩
  have hfit_mut : Fits w mutRhs := hw.of_le ((by grind : mutRhs ≤ 2).trans (by wram_omega))
  have hfit_reach : Fits w (if 0 < mutRhs then 1 else 0) := hw.of_le (by split_ifs <;> wram_omega)
  have hout a (hr : ∀ j' ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j') ∧
      a ≠ matMagBase p + (i * (p.r + 1) + j')) :
      t4.mem a = if a = reachBase p + i then (if 0 < mutRhs then 1 else 0) else t.mem a := by
    simp only [ht4_k a hr, ht3_k a hr, t2, m1, Function.update_apply, (hr p.r le_rfl).2,
      (hr i hi.le).2, ↓reduceIte, ht0_keep a hr]
  refine (by
      dsimp only [t2, m1] at hft_d1 hpi_eq hu_eq hl_eq hr_eq hrkl hrkr
      clear ht2_row hd1_mod ht3_row ht3_k ht4_row ht4_k ht0_st ht0_z ht0_keep hread hout
      clear_value u lv rv rkl rkr iFin π t2 m1
      unfold buildMatRowStep
      framed_triple [hpi_eq, hu_eq, hl_eq, hr_eq, hrkl, hrkr] :
    Memory.FramedTriple w t (buildMatRowStep (p, i)) (2 * p.r + 20)
      (Set.Ico (reachBase p) (metaBase p)) fun idx t' => idx = i + 1 ∧ t' = t4).mono
    le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ ?_, h2 ▸ ?_⟩
  · intro i' hi' j
    by_cases hieq : i'.val = i
    · obtain rfl : i' = iFin := Fin.ext hieq
      convert ht4_row j.val (Nat.le_of_lt_succ j.isLt) using 1
      by_cases hj : j.val < inst.game.r
      · simp only [rawPermEntry, dite_eq_left hj, ite_eq_right (by omega : j.val ≠ p.r),
          halfAvgMMatrix, SimpleStochasticGame.permMatrix, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.ext_iff, u, lv, rv, rkl, rkr, iFin, π]
        split_ifs <;> omega
      · simp only [rawPermEntry, dite_eq_right hj, show j.val = p.r by omega, ↓reduceIte,
          mutRhs, SimpleStochasticGame.permRhs, u, lv, rv, rkl, rkr, iFin, π, p]
        split_ifs <;> omega
    · have hk {b : ℕ} (hb : b = matSignBase p ∨ b = matMagBase p) :
          t4.mem (b + (i'.val * (p.r + 1) + j.val)) = t.mem (b + (i'.val * (p.r + 1) + j.val)) := by
        rcases hb with rfl | rfl <;>
          rw [hout _ fun _ _ => ⟨by stride_omega [i'.isLt, j.isLt],
            by stride_omega [i'.isLt, j.isLt]⟩, ite_eq_right (by stride_omega [i'.isLt, j.isLt])]
      exact hk (.inl rfl) ▸ hk (.inr rfl) ▸ hprev_m i' (by omega) j
  · intro i' hi'
    rw [hout _ fun _ _ => ⟨by stride_omega [i'.isLt], by stride_omega [i'.isLt]⟩]
    by_cases hieq : i'.val = i
    · simp only [show i' = iFin from Fin.ext hieq, ↓reduceIte, mutRhs,
        SimpleStochasticGame.permRhs, u, lv, rv, rkl, rkr, iFin, π, p]
      split_ifs <;> omega
    · rw [ite_eq_right (by wram_omega)]
      exact hprev_r i' (by omega)

/-- Functional and `(2 * r + 20) * r` memory-cost specification for `buildMatProg`. -/
theorem buildMatProg_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {s₀ : Memory.State}
    (hin : InputIntact inst s₀) (hrand : RandListIntact inst s₀) (hperm : PermIntact inst l s₀)
    (hbase : ssgBaseSafe w (pInst inst) s₀)
    (hattr : AttrResultIntact inst (permOfList hperm.1) s₀) :
    BuildMatSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (buildMatProg (pInst inst))
        ((2 * (pInst inst).r + 20) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun _ t =>
          MatCanonSM (pInst inst) (rawPermEntry inst.game (permOfList hperm.1)) t ∧
          (∀ i : Fin inst.game.r,
            t.mem (reachBase (pInst inst) + i.val) =
              if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0) := by
  set p := pInst inst
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      (∀ i : Fin inst.game.r, i.val < k → ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
          (rawPermEntry inst.game (permOfList hperm.1) i j)) ∧
      (∀ i : Fin inst.game.r, i.val < k →
        t.mem (reachBase p + i.val) =
          if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun i hi idx t ⟨hidx, hprev_m, hprev_r⟩ hmod => by
      subst idx
      exact buildMatRowStep_spec hi (ssgBaseSafe_of_modifies hbase hmod)
        (hin.of_modifies_Ico hbase.2.2.2.2 hmod (by wram_omega))
        (hrand.of_modifies_Ico hbase.2.2.2.2 hmod (by wram_omega))
        (hperm.of_modifies_Ico hbase.2.2.2.2 hmod (by wram_omega))
        (hattr.of_modifies hbase.2.2.2.2 hmod fun a ha =>
          Or.inr (by wram_omega [(Set.mem_Ico.mp ha).1]))
        hprev_m hprev_r)
    (fun _ t ⟨_, hm, hr⟩ _ => ⟨fun i => hm i i.isLt, fun i => hr i i.isLt⟩)

end Cslib.Algorithms.WordRAM.StochasticGame
