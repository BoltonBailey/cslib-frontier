/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination.Internal.Features
import CslibFrontier.Foundations.BooleanAnalysis.CharacterProjection
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Ring

/-!
# Internal symmetry group `G_sign × G_swap` and monomial projection for boundary elimination

Defines the sign-flip and rail-swap/cyclic-shift symmetry actions on `VarB d t → Bool` and proves
that equivariant averaging (`qTilde`) projects any degree-`≤ d` Boolean polynomial onto the feature
span `PhiR` with exact extraction of the distinguished target Fourier coefficient `targetSet`.
Imported privately by `BoundaryElimination`.
-/

namespace Cslib.BitString.BoundaryElimination.Internal

open Finset
open scoped BigOperators

/-! ### Slot blocks and `G_sign` action -/

/-- Block index for all `3 d` variable slots (`X`, `U`, or `S`). -/
private inductive SlotBlock : Type
  | X
  | U
  | S
  deriving DecidableEq

private def slotBlockEquivFin3 : SlotBlock ≃ Fin 3 where
  toFun
    | .X => 0
    | .U => 1
    | .S => 2
  invFun
    | 0 => .X
    | 1 => .U
    | 2 => .S
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype SlotBlock := Fintype.ofEquiv _ slotBlockEquivFin3.symm

private def RailBlock.toSlot : RailBlock → SlotBlock
  | .X => .X
  | .U => .U

private def blockSlot {d t : ℕ} : VarB d t → SlotBlock × Fin d
  | .x0 s _ | .xInt s _ => (.X, s)
  | .u0 s _ | .uInt s _ => (.U, s)
  | .sBit s _ => (.S, s)

private theorem sgnQ_xor (a b : Bool) : sgnQ (a ^^ b) = sgnQ a * sgnQ b :=
  neg_one_pow_toNat_xor a b

/-- Free index type for `G_sign` (`3 d - 2` Boolean generators). -/
private abbrev GSignIdx (d : ℕ) := Fin d ⊕ Fin (d - 1) ⊕ Fin (d - 1)

/-- Sign symmetry group `G_sign ≅ 𝔽₂^(3d - 2)`. -/
public abbrev GSign (d : ℕ) := (Fin d ⊕ Fin (d - 1) ⊕ Fin (d - 1)) → Bool

private def epsX {d : ℕ} (g : GSign d) (s : Fin d) : Bool := g (Sum.inl s)

/-- Group character `χ(g) = ⊕_s ε_X(s)`. -/
public def chiSign {d : ℕ} (g : GSign d) : Bool := parityOn Finset.univ (epsX g)

/-- Complete a `(d - 1)`-bit tail into a `d`-bit vector whose total XOR parity equals `c`. -/
private def tailShift {d : ℕ} (c : Bool) (tail : Fin (d - 1) → Bool) (s : Fin d) : Bool :=
  if h : s.val = 0 then c ^^ parityOn Finset.univ tail else tail ⟨s.val - 1, by omega⟩

private def epsU {d : ℕ} (g : GSign d) : Fin d → Bool :=
  tailShift (chiSign g) (fun j => g (Sum.inr (Sum.inl j)))

private def epsS {d : ℕ} (g : GSign d) : Fin d → Bool :=
  tailShift (chiSign g) (fun j => g (Sum.inr (Sum.inr j)))

private def maskSign {d t : ℕ} (g : GSign d) : VarB d t → Bool
  | .x0 s _ | .xInt s _ => epsX g s
  | .u0 s _ | .uInt s _ => epsU g s
  | .sBit s _ => epsS g s

/-- Sign-flip action of `GSign d` on Boolean inputs `VarB d t → Bool`. -/
public def actSign {d t : ℕ} (g : GSign d) (Z : VarB d t → Bool) : VarB d t → Bool :=
  Z + maskSign g

private theorem tailShift_succ {m : ℕ} (c : Bool) (tail : Fin m → Bool) :
    tailShift (d := m + 1) c tail = Fin.cons (c ^^ parityOn Finset.univ tail) tail := by
  funext s
  refine Fin.cases ?_ ?_ s <;> simp [tailShift]

private theorem parityOn_tailShift_chiSign {d : ℕ} (g : GSign d) (tail : Fin (d - 1) → Bool) :
    parityOn Finset.univ (tailShift (chiSign g) tail) = chiSign g := by
  cases d with
  | zero => simp [chiSign, parityOn_eq_sum]
  | succ m =>
    rw [tailShift_succ, parityOn_eq_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← parityOn_eq_sum]
    cases chiSign g <;> cases parityOn Finset.univ tail <;> rfl

private theorem prod_sgnQ_eq_sgnQ_parity {α : Type*} [Fintype α] (f : α → Bool) :
    (∏ a : α, sgnQ (f a)) = sgnQ (parityOn Finset.univ f) :=
  Rat.cast_injective (α := ℝ) <| by
    rw [Rat.cast_prod]
    simp_rw [sgnQ_cast]
    rw [← chi_eq_prod_signVal Finset.univ f, chi_eq_signVal_parityOn]

private def railEps {d : ℕ} : RailBlock → GSign d → Fin d → Bool
  | .X => epsX
  | .U => epsU

private theorem parityOn_railEps {d : ℕ} (blk : RailBlock) (g : GSign d) :
    parityOn Finset.univ (railEps blk g) = chiSign g := by
  cases blk with
  | X => rfl
  | U => exact parityOn_tailShift_chiSign g (fun j => g (Sum.inr (Sum.inl j)))

/-- Equivariance of the rational feature map `PhiQ` under `actSign`. -/
public theorem PhiQ_actSign {d t : ℕ} (g : GSign d)
    (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSign g Z) j = sgnQ (chiSign g) * PhiQ Z j := by
  have hrail (blk : RailBlock) (q : Idx d t) (s : Fin d) :
      railFeat blk (actSign g Z) s (q s) = sgnQ (railEps blk g s) * railFeat blk Z s (q s) := by
    cases q s with
    | none =>
      cases blk <;> simp only [railFeat, railVar0, actSign, Pi.add_apply, Bool.add_eq_xor,
        maskSign, railEps, sgnQ_xor] <;> ring
    | some _ => cases blk <;> exact (sgnQ_xor _ _).trans (mul_comm _ _)
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ, hrail .X q, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity,
      parityOn_railEps .X]
  · simp only [PhiQ, hrail .U q, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity,
      parityOn_railEps .U]
  · have hs (s : Fin d) : sBar (actSign g Z) s = sgnQ (epsS g s) * sBar Z s := by
      simp only [sBar, actSign, Pi.add_apply, Bool.add_eq_xor, maskSign, sgnQ_xor]
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / 4) (Finset.sum_congr rfl fun _ _ => by ring)
    simp only [PhiQ, hs, Finset.prod_mul_distrib, prod_sgnQ_eq_sgnQ_parity]
    rw [epsS, parityOn_tailShift_chiSign]

/-! ### Swap and cyclic-shift group `G_swap` -/

@[expose] public section

/-- Swap and cyclic-shift symmetry group `G_swap`: swaps each dual-rail pair in `X` and `U`
and cyclically shifts each `4`-tuple in `S`, fixing all interior variables. -/
structure GSwap (d : ℕ) where
  /-- Per-slot rail swap flags for block `X`. -/
  xRail : Fin d → Bool
  /-- Per-slot rail swap flags for block `U`. -/
  uRail : Fin d → Bool
  /-- Per-slot cyclic shifts modulo `4` for block `S`. -/
  sShift : Fin d → Fin 4

end

private def gSwapEquivProd (d : ℕ) :
    GSwap d ≃ (Fin d → Bool) × (Fin d → Bool) × (Fin d → Fin 4) where
  toFun σ := (σ.xRail, σ.uRail, σ.sShift)
  invFun p := ⟨p.fst, p.snd.fst, p.snd.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance (d : ℕ) : Fintype (GSwap d) :=
  Fintype.ofEquiv ((Fin d → Bool) × (Fin d → Bool) × (Fin d → Fin 4))
    { toFun := fun ⟨x, u, s⟩ => ⟨x, u, s⟩
      invFun := fun σ => (σ.xRail, σ.uRail, σ.sShift)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance (d : ℕ) : Nonempty (GSwap d) :=
  ⟨⟨fun _ => false, fun _ => false, fun _ => 0⟩⟩

private def permSwap {d t : ℕ} (σ : GSwap d) : VarB d t → VarB d t
  | .x0 s rail => .x0 s (rail ^^ σ.xRail s)
  | .xInt s i => .xInt s i
  | .u0 s rail => .u0 s (rail ^^ σ.uRail s)
  | .uInt s i => .uInt s i
  | .sBit s j => .sBit s (j + σ.sShift s)

/-- Coordinate-permutation action of `GSwap d` on Boolean inputs `VarB d t → Bool`. -/
public def actSwap {d t : ℕ} (σ : GSwap d) (Z : VarB d t → Bool) : VarB d t → Bool :=
  fun v => Z (permSwap σ v)

private theorem actSwap_actSign {d t : ℕ} (g : GSign d) (σ : GSwap d) (Z : VarB d t → Bool) :
    actSwap σ (actSign g Z) = actSign g (actSwap σ Z) := by
  funext v
  cases v <;> rfl

private theorem avg_sgnQ_xor (f : Bool → Bool) (b : Bool) :
    (sgnQ (f (false ^^ b)) + sgnQ (f (true ^^ b))) / 2 =
      (sgnQ (f false) + sgnQ (f true)) / 2 := by
  cases b
  · rfl
  · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
    ring

private def railSwapProj {d : ℕ} : RailBlock → GSwap d → Fin d → Bool
  | .X, σ => σ.xRail
  | .U, σ => σ.uRail

/-- Invariance of the rational feature map `PhiQ` under `actSwap`. -/
public theorem PhiQ_actSwap {d t : ℕ} (σ : GSwap d) (Z : VarB d t → Bool) (j : ColB d t) :
    PhiQ (actSwap σ Z) j = PhiQ Z j := by
  have hrail (blk : RailBlock) (s : Fin d) (o : Option (Fin (2 ^ t))) :
      railFeat blk (actSwap σ Z) s o = railFeat blk Z s o := by
    cases o with
    | none =>
      cases blk <;> dsimp only [railFeat, railVar0, actSwap, permSwap] <;>
        exact avg_sgnQ_xor (fun b => Z _) _
    | some _ => cases blk <;> rfl
  have hs (s : Fin d) : sBar (actSwap σ Z) s = sBar Z s := by
    simp only [sBar, actSwap, permSwap]
    exact congrArg (· / 4) (Fintype.sum_equiv (Equiv.addRight (σ.sShift s)) _ _ fun _ => rfl)
  rcases j with q | (q | ⟨⟩)
  · simp only [PhiQ, hrail .X]
  · simp only [PhiQ, hrail .U]
  · simp only [PhiQ, hs]

/-! ### `𝔽₂`-linear character analysis of `G_sign` via `projectSet blockSlot` -/

private def gBlock {d : ℕ} (g : GSign d) : SlotBlock × Fin d → Bool
  | (.X, s) => epsX g s
  | (.U, s) => epsU g s
  | (.S, s) => epsS g s

private def slotHas {d : ℕ} (P : Finset (SlotBlock × Fin d)) (blk : SlotBlock) (s : Fin d) :
    Bool :=
  decide ((blk, s) ∈ P)

private def slotSignCoeff {d : ℕ} (P : Finset (SlotBlock × Fin d)) : GSignIdx d → Bool
  | .inl s =>
    true ^^ slotHas P .X s ^^
      (if h : 0 < d then slotHas P .U ⟨0, h⟩ ^^ slotHas P .S ⟨0, h⟩ else false)
  | .inr (.inl j) =>
    slotHas P .U ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_pred j.isLt)⟩ ^^
      slotHas P .U ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
  | .inr (.inr j) =>
    slotHas P .S ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_pred j.isLt)⟩ ^^
      slotHas P .S ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

open Classical in
private noncomputable def signSupport {d t : ℕ} (T : Finset (VarB d t)) : Finset (GSignIdx d) :=
  Finset.univ.filter fun idx => slotSignCoeff (projectSet blockSlot T) idx = true

private theorem sum_tail_shift_bool_succ {m : ℕ} (c : Fin (m + 1) → Bool) (top : Bool)
    (tail : Fin m → Bool) :
    ∑ s : Fin (m + 1), c s * tailShift (d := m + 1) top tail s =
      c 0 * top + ∑ j : Fin m, (c 0 + c j.succ) * tail j := by
  rw [tailShift_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, parityOn_eq_sum]
  rw [← Bool.add_eq_xor, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (add_mul _ _ _).symm

private theorem expect_signVal_chiSign_mul_chi {d t : ℕ} (T : Finset (VarB d t)) :
    𝔼 g : GSign d, signVal (chiSign g) * chi ℝ T (maskSign g) =
      if signSupport T = ∅ then 1 else 0 := by
  classical
  have hchar (g : GSign d) :
      signVal (chiSign g) * chi ℝ T (maskSign g) = chi ℝ (signSupport T) g := by
    rw [show maskSign g = gBlock g ∘ blockSlot from funext fun v => by cases v <;> rfl,
      chi_comp_eq_chi_projectSet, chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, ← signVal_xor]
    congr 1
    rw [← Bool.add_eq_xor, parityOn_eq_sum, parityOn_eq_sum]
    set P := projectSet blockSlot T
    have hP : ∑ k ∈ P, gBlock g k =
        (∑ s : Fin d, slotHas P .X s * g (.inl s)) +
        (∑ s : Fin d, slotHas P .U s * epsU g s) +
        (∑ s : Fin d, slotHas P .S s * epsS g s) := by
      have hfilt : ∑ k ∈ P, gBlock g k =
          ∑ k : SlotBlock × Fin d, decide (k ∈ P) * gBlock g k := by
        rw [← Finset.univ_inter P, ← Finset.sum_ite_mem Finset.univ P]
        exact Finset.sum_congr rfl fun k _ => by
          by_cases hk : k ∈ P <;> cases gBlock g k <;> simp [hk] <;> rfl
      rw [hfilt, Fintype.sum_prod_type, ← slotBlockEquivFin3.symm.sum_comp, Fin.sum_univ_three]
      rfl
    rw [hP]
    cases d with
    | zero =>
      have h0 : signSupport T = ∅ := by
        ext idx
        rcases idx with x | x | x <;> exact x.elim0
      simp [h0, chiSign, parityOn_eq_sum]
    | succ m =>
      have hchi : chiSign g = ∑ s : Fin (m + 1), g (.inl s) := by
        simp [chiSign, parityOn_eq_sum, epsX]
      rw [epsU, epsS, sum_tail_shift_bool_succ, sum_tail_shift_bool_succ]
      conv_rhs => rw [signSupport, Finset.sum_filter]
      change _ = ∑ idx : GSignIdx (m + 1), if slotSignCoeff P idx = true then g idx else 0
      rw [show (∑ idx : GSignIdx (m + 1),
          if slotSignCoeff P idx = true then g idx else 0) =
          ∑ idx : GSignIdx (m + 1), slotSignCoeff P idx * g idx from
        Finset.sum_congr rfl fun idx _ => by cases slotSignCoeff P idx <;> cases g idx <;> rfl]
      simp only [Fintype.sum_sum_type, slotSignCoeff, Nat.succ_pos, ↓reduceDIte]
      have hinl :
          chiSign g + (∑ s : Fin (m + 1), slotHas P .X s * g (.inl s)) +
            slotHas P .U 0 * chiSign g + slotHas P .S 0 * chiSign g =
          ∑ s : Fin (m + 1),
            (true ^^ slotHas P .X s ^^ (slotHas P .U 0 ^^ slotHas P .S 0)) * g (.inl s) := by
        rw [hchi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          cases slotHas P .X s <;> cases slotHas P .U 0 <;> cases slotHas P .S 0 <;>
            cases g (.inl s) <;> decide
      change _ =
        (∑ x : Fin (m + 1),
            (true ^^ slotHas P .X x ^^ (slotHas P .U 0 ^^ slotHas P .S 0)) * g (.inl x)) +
          ((∑ x : Fin m, (slotHas P .U 0 ^^ slotHas P .U x.succ) * g (.inr (.inl x))) +
            ∑ x : Fin m, (slotHas P .S 0 ^^ slotHas P .S x.succ) * g (.inr (.inr x)))
      rw [← hinl]
      simp only [← Bool.add_eq_xor]
      abel
  simp only [hchar, expect_chi]

/-- Classification of degree-`≤ d` monomials surviving `G_sign`: they pick exactly one variable
from each of the `d` slots within a single block (`X`, `U`, or `S`). -/
private theorem classify_surviving_sign {d t : ℕ}
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅) :
    ∃ blk : SlotBlock,
      (∀ s : Fin d, #(T.filter fun v => blockSlot v = (blk, s)) = 1) ∧
      (∀ blk' : SlotBlock, blk' ≠ blk →
        ∀ s : Fin d, #(T.filter fun v => blockSlot v = (blk', s)) = 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨.X, fun s => s.elim0, fun _ _ s => s.elim0⟩
  classical
  set P := projectSet blockSlot T
  let s0 : Fin d := ⟨0, hd⟩
  have hzero (idx : GSignIdx d) : slotSignCoeff P idx = false := by
    have hnot : idx ∉ signSupport T := hsupp ▸ Finset.notMem_empty idx
    simpa [signSupport] using hnot
  have hxor {a b : Bool} (h : (a ^^ b) = false) : a = b := by
    cases a <;> cases b <;> first | rfl | cases h
  have hconst_of_diff {blk : SlotBlock}
      (hdiff : ∀ j : Fin (d - 1),
        (slotHas P blk ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_pred j.isLt)⟩ ^^
          slotHas P blk ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) = false)
      (s : Fin d) : slotHas P blk s = slotHas P blk s0 := by
    by_cases hs : s.val = 0
    · exact congrArg (slotHas P blk) (Fin.ext hs)
    · have hz := hdiff ⟨s.val - 1, by omega⟩
      have hseq : (⟨s.val - 1 + 1, by omega⟩ : Fin d) = s := Fin.ext (Nat.sub_add_cancel (by omega))
      rw [hseq] at hz
      exact (hxor hz).symm
  have hx_eq (s : Fin d) :
      (true ^^ slotHas P .X s ^^ (slotHas P .U s0 ^^ slotHas P .S s0)) = false := by
    simpa [slotSignCoeff, s0, hd] using hzero (.inl s)
  have hblk_ex : ∃ blk : SlotBlock, ∀ s : Fin d, slotHas P blk s = true := by
    cases hX : slotHas P .X s0
    · cases hU : slotHas P .U s0
      · have hS : slotHas P .S s0 = true := by simpa [hX, hU] using hx_eq s0
        exact ⟨.S, fun s => (hconst_of_diff (fun j => hzero (.inr (.inr j))) s).trans hS⟩
      · exact ⟨.U, fun s => (hconst_of_diff (fun j => hzero (.inr (.inl j))) s).trans hU⟩
    · refine ⟨.X, fun s => ?_⟩
      have h1 := hxor (hx_eq s)
      have h2 := hxor (hx_eq s0)
      simpa [Bool.true_xor, hX] using h1.trans h2.symm
  obtain ⟨blk, hblk_all⟩ := hblk_ex
  let cnt (b : SlotBlock) (s : Fin d) : ℕ := #(T.filter fun v => blockSlot v = (b, s))
  have hge (s : Fin d) : 1 ≤ cnt blk s := by
    obtain ⟨m, hm⟩ := mem_projectSet.1 (of_decide_eq_true (hblk_all s))
    dsimp only [cnt]
    omega
  have hfib : ∑ b : SlotBlock, ∑ s : Fin d, cnt b s = #T := by
    simp only [cnt, Finset.card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : SlotBlock × Fin d =>
      ∑ a ∈ T, if blockSlot a = p then 1 else 0), Finset.sum_comm]
    simp
  have hsum_blk : ∑ s : Fin d, cnt blk s = d := le_antisymm
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ blk)).trans
      (hfib.trans_le hcard))
    (by simpa using Finset.sum_le_sum (s := Finset.univ) fun s _ => hge s)
  refine ⟨blk, fun s => ((Finset.sum_eq_sum_iff_of_le fun s' _ => hge s').1
      (by simpa using hsum_blk.symm) s (Finset.mem_univ s)).symm, fun blk' hne s => ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun b => ∑ s', cnt b s') (Finset.mem_univ blk)
  rw [hfib, hsum_blk] at hsplit
  have hrest0 : ∑ b ∈ Finset.univ.erase blk, ∑ s', cnt b s' = 0 := by omega
  exact Finset.sum_eq_zero_iff.1
    (Finset.sum_eq_zero_iff.1 hrest0 blk' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ blk'⟩))
    s (Finset.mem_univ s)

/-! ### `G_swap` projection onto the `Φ` feature span -/

private theorem expect_gSwap_rail {d : ℕ} (blk : RailBlock) (F : (Fin d → Bool) → ℝ) :
    𝔼 σ : GSwap d, F (railSwapProj blk σ) = 𝔼 a : Fin d → Bool, F a := by
  cases blk
  · dsimp only [railSwapProj]
    rw [Fintype.expect_equiv (gSwapEquivProd d) (fun σ => F σ.xRail) (fun p => F p.1) fun _ => rfl,
      Fintype.expect_comp_fst]
  · dsimp only [railSwapProj]
    rw [Fintype.expect_equiv (gSwapEquivProd d) (fun σ => F σ.uRail) (fun p => F p.2.1)
        fun _ => rfl,
      Fintype.expect_comp_snd (f := fun q : (Fin d → Bool) × (Fin d → Fin 4) => F q.1),
      Fintype.expect_comp_fst]

private theorem expect_gSwap_sShift {d : ℕ} (F : (Fin d → Fin 4) → ℝ) :
    𝔼 σ : GSwap d, F σ.sShift = 𝔼 a : Fin d → Fin 4, F a := by
  rw [Fintype.expect_equiv (gSwapEquivProd d) (fun σ => F σ.sShift) (fun p => F p.2.2)
      fun _ => rfl,
    Fintype.expect_comp_snd (f := fun q : (Fin d → Bool) × (Fin d → Fin 4) => F q.2),
    Fintype.expect_comp_snd]

/-- Feature column associated to a `G_sign`-surviving monomial `T`. -/
private noncomputable def colOfT {d t : ℕ} (T : Finset (VarB d t)) : ColB d t :=
  if ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.X, s) then
    Sum.inl fun s =>
      if h : ∃ i : Fin (2 ^ t), VarB.xInt s i ∈ T then some (Classical.choose h) else none
  else if ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (.U, s) then
    Sum.inr (Sum.inl fun s =>
      if h : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ T then some (Classical.choose h) else none)
  else
    Sum.inr (Sum.inr ())

private theorem not_exists_of_filter_zero {d t : ℕ} {T : Finset (VarB d t)} {blk : SlotBlock}
    (h0 : ∀ s : Fin d, #(T.filter fun w => blockSlot w = (blk, s)) = 0) :
    ¬ ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (blk, s) := by
  rintro ⟨s, v, hv, hvs⟩
  have hm : v ∈ T.filter (fun w => blockSlot w = (blk, s)) := Finset.mem_filter.2 ⟨hv, hvs⟩
  rw [Finset.card_eq_zero.1 (h0 s)] at hm
  exact Finset.notMem_empty _ hm

private theorem exists_slotRep_of_card_filter_eq_one {d t : ℕ} {blk : SlotBlock}
    {T : Finset (VarB d t)} (hcard : #T ≤ d)
    (hcount : ∀ s : Fin d, #(T.filter fun w => blockSlot w = (blk, s)) = 1) :
    ∃ f : Fin d → VarB d t,
      (∀ s, T.filter (fun w => blockSlot w = (blk, s)) = {f s}) ∧
      (∀ s, f s ∈ T ∧ blockSlot (f s) = (blk, s)) ∧
      Function.Injective f ∧
      T = Finset.univ.image f := by
  choose f hf using fun s => Finset.card_eq_one.1 (hcount s)
  have hf_mem (s : Fin d) : f s ∈ T ∧ blockSlot (f s) = (blk, s) :=
    Finset.mem_filter.1 (hf s ▸ Finset.mem_singleton_self _)
  have hf_inj : Function.Injective f := fun s₁ s₂ heq =>
    congrArg Prod.snd ((hf_mem s₁).2.symm.trans (heq ▸ (hf_mem s₂).2))
  refine ⟨f, hf, hf_mem, hf_inj, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hv
    exact (hf_mem s).1
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    exact hcard

/-- Unified `G_swap` expectation helper for both `X`-block and `U`-block surviving monomials. -/
private theorem expect_swap_chi_railBlock {d t : ℕ} (blk : RailBlock) {T : Finset (VarB d t)}
    (hcard : #T ≤ d)
    (hcount : ∀ s : Fin d, #(T.filter fun w => blockSlot w = (blk.toSlot, s)) = 1)
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) =
      ∏ s : Fin d, (railFeat blk Z s (if h : ∃ i : Fin (2 ^ t), railVarInt blk s i ∈ T then
        some (Classical.choose h) else none) : ℝ) := by
  have hslot_iff (s : Fin d) (v : VarB d t) :
      blockSlot v = (blk.toSlot, s) ↔
        (∃ r, v = railVar0 blk s r) ∨ (∃ i, v = railVarInt blk s i) := by
    cases blk <;> cases v <;>
      simp [RailBlock.toSlot, blockSlot, railVar0, railVarInt, eq_comm]
  obtain ⟨f, hf, hf_mem, hf_inj, hT_eq⟩ := exists_slotRep_of_card_filter_eq_one hcard hcount
  let step (s : Fin d) (b : Bool) : ℝ :=
    signVal (Z (match f s with
      | .x0 s' r => .x0 s' (r ^^ b)
      | .u0 s' r => .u0 s' (r ^^ b)
      | v => v))
  have hchi (σ : GSwap d) :
      chi ℝ T (actSwap σ Z) = ∏ s : Fin d, step s (railSwapProj blk σ s) := by
    rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
    · cases blk <;> simp only [actSwap, permSwap, step, hr, railVar0, railSwapProj]
    · cases blk <;> simp only [actSwap, permSwap, step, hi, railVarInt]
  simp only [hchi]
  rw [expect_gSwap_rail blk (fun a => ∏ s : Fin d, step s (a s)), expect_pi_prod step]
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases (hslot_iff s (f s)).1 (hf_mem s).2 with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hnot : ¬ ∃ i, railVarInt blk s i ∈ T := by
      rintro ⟨i, hi⟩
      have hm : railVarInt blk s i ∈ T.filter (fun w => blockSlot w = (blk.toSlot, s)) :=
        Finset.mem_filter.2 ⟨hi, (hslot_iff s _).2 (Or.inr ⟨i, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hr] at hm
      cases blk <;> cases hm
    simp only [hnot, ↓reduceDIte, railFeat, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
      Fintype.expect_bool, step, hr]
    cases r <;> cases blk <;> simp [railVar0, sgnQ_cast] <;> ring
  · have hex : ∃ i', railVarInt blk s i' ∈ T := ⟨i, hi ▸ (hf_mem s).1⟩
    have hchoose : Classical.choose hex = i := by
      have hm : railVarInt blk s (Classical.choose hex) ∈
          T.filter (fun w => blockSlot w = (blk.toSlot, s)) :=
        Finset.mem_filter.2 ⟨Classical.choose_spec hex, (hslot_iff s _).2 (Or.inr ⟨_, rfl⟩)⟩
      rw [hf s, Finset.mem_singleton, hi] at hm
      cases blk <;> cases hm <;> rfl
    simp only [hex, ↓reduceDIte, hchoose, railFeat, step, hi]
    cases blk <;> simp only [railVarInt, expect_const Finset.univ_nonempty, sgnQ_cast]

private theorem expect_swap_chi_surviving {d t : ℕ}
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hsupp : signSupport T = ∅)
    (Z : VarB d t → Bool) :
    𝔼 σ : GSwap d, chi ℝ T (actSwap σ Z) = PhiR Z (colOfT T) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hT : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    simp [hT, colOfT, PhiR, PhiQ]
  obtain ⟨blk, hcount, hother⟩ := classify_surviving_sign hcard hsupp
  let s0 : Fin d := ⟨0, hd⟩
  have hexBlk : ∃ s : Fin d, ∃ v ∈ T, blockSlot v = (blk, s) := by
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 (hcount s0)
    exact ⟨s0, v0, Finset.mem_filter.1 (hv0 ▸ Finset.mem_singleton_self _)⟩
  cases blk with
  | X =>
    simp only [colOfT, hexBlk, ↓reduceIte, PhiR, PhiQ, Rat.cast_prod]
    exact expect_swap_chi_railBlock .X hcard hcount Z
  | U =>
    simp only [colOfT, not_exists_of_filter_zero (hother .X (by decide)), hexBlk, ↓reduceIte,
      PhiR, PhiQ, Rat.cast_prod]
    exact expect_swap_chi_railBlock .U hcard hcount Z
  | S =>
    obtain ⟨f, _, hf_mem, hf_inj, hT_eq⟩ := exists_slotRep_of_card_filter_eq_one hcard hcount
    have hfs (s : Fin d) : ∃ k : Fin 4, f s = .sBit s k := by
      have hslot := (hf_mem s).2
      cases hv : f s with
      | sBit s' k =>
        simp only [hv, blockSlot, Prod.mk.injEq, true_and] at hslot
        subst hslot
        exact ⟨k, rfl⟩
      | x0 _ _ | xInt _ _ | u0 _ _ | uInt _ _ =>
        simp [hv, blockSlot] at hslot
    choose k hk using hfs
    simp only [colOfT, not_exists_of_filter_zero (hother .X (by decide)),
      not_exists_of_filter_zero (hother .U (by decide)), ↓reduceIte]
    let stepS (s : Fin d) (j : Fin 4) : ℝ := signVal (Z (.sBit s (k s + j)))
    have hchi (σ : GSwap d) : chi ℝ T (actSwap σ Z) = ∏ s : Fin d, stepS s (σ.sShift s) := by
      rw [chi_eq_prod_signVal, hT_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
      exact Finset.prod_congr rfl fun s _ => by simp only [actSwap, permSwap, stepS, hk s]
    simp only [hchi]
    rw [expect_gSwap_sShift (fun a => ∏ s : Fin d, stepS s (a s)), expect_pi_prod stepS]
    simp only [PhiR, PhiQ, Rat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [stepS, sBar, Rat.cast_div, Rat.cast_sum, Rat.cast_ofNat, sgnQ_cast,
      expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact congrArg (· / 4) (Fintype.sum_equiv (Equiv.addLeft (k s)) _ _ fun _ => rfl)

private theorem targetSet_survives {d t : ℕ} :
    signSupport (targetSet d t) = ∅ := by
  classical
  have hmem (blk : SlotBlock) (s : Fin d) :
      (blk, s) ∈ projectSet blockSlot (targetSet d t) ↔ blk = .U := by
    rw [mem_projectSet]
    have hfilt : (targetSet d t).filter (fun v => blockSlot v = (blk, s)) =
        if blk = .U then {VarB.uInt s (eInt d t (lastM d t) s)} else ∅ := by
      ext v
      simp only [targetSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      split_ifs with hU
      · subst hU
        constructor
        · rintro ⟨⟨_, rfl⟩, hslot⟩
          cases hslot
          exact Finset.mem_singleton_self _
        · intro hv
          rw [Finset.mem_singleton.1 hv]
          exact ⟨⟨s, rfl⟩, rfl⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, rfl⟩, hslot⟩
        exact hU (congrArg Prod.fst hslot).symm
    rw [hfilt]
    split_ifs with hU <;> simp [hU]
  ext idx
  simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rcases idx with s | j | j
  · simp [slotSignCoeff, slotHas, hmem, Fin.pos s]
  · simp [slotSignCoeff, slotHas, hmem]
  · simp [slotSignCoeff, slotHas, hmem]

private theorem colOfT_targetSet {d t : ℕ} (hd : 1 ≤ d) :
    colOfT (targetSet d t) = targetCol d t := by
  have hnotX : ¬ ∃ s : Fin d, ∃ v ∈ targetSet d t, blockSlot v = (.X, s) := by
    rintro ⟨s, v, hv, hvs⟩
    obtain ⟨s', _, rfl⟩ := Finset.mem_image.1 hv
    cases hvs
  have hexU : ∃ s : Fin d, ∃ v ∈ targetSet d t, blockSlot v = (.U, s) :=
    ⟨⟨0, by omega⟩, _, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩
  simp only [colOfT, hnotX, hexU, ↓reduceIte, targetCol]
  congr 2
  funext s
  have hex : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ targetSet d t :=
    ⟨eInt d t (lastM d t) s, Finset.mem_image.2 ⟨s, Finset.mem_univ s, rfl⟩⟩
  simp only [hex, ↓reduceDIte, intEmbed]
  obtain ⟨s', _, heq⟩ := Finset.mem_image.1 (Classical.choose_spec hex)
  have hpair := VarB.uInt.inj heq
  rw [← hpair.right, hpair.left]

private theorem eq_targetSet_of_colOfT_eq_targetCol {d t : ℕ}
    {T : Finset (VarB d t)} (hcard : #T ≤ d) (hcol : colOfT T = targetCol d t) :
    T = targetSet d t := by
  have hsub : targetSet d t ⊆ T := by
    intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hv
    by_cases h1 : ∃ s' : Fin d, ∃ w ∈ T, blockSlot w = (.X, s')
    · simp only [colOfT, h1, ↓reduceIte, targetCol] at hcol
      cases hcol
    · by_cases h2 : ∃ s' : Fin d, ∃ w ∈ T, blockSlot w = (.U, s')
      · simp only [colOfT, h1, h2, ↓reduceIte, targetCol] at hcol
        have hfn := congrFun (Sum.inl.inj (Sum.inr.inj hcol)) s
        simp only [intEmbed] at hfn
        by_cases hex : ∃ i : Fin (2 ^ t), VarB.uInt s i ∈ T
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at hfn
          rw [← hfn]
          exact Classical.choose_spec hex
        · simp only [hex, ↓reduceDIte, reduceCtorEq] at hfn
      · simp only [colOfT, h1, h2, ↓reduceIte, targetCol] at hcol
        cases hcol
  exact (Finset.eq_of_subset_of_card_le hsub ((card_targetSet d t).symm ▸ hcard)).symm

/-! ### Equivariant projection `qTilde` and projected weights `wTilde` -/

/-- The `G_sign × G_swap`-equivariant projection `q̃` of a real function `q`. -/
@[expose] public noncomputable def qTilde {d t : ℕ} (q : (VarB d t → Bool) → ℝ)
    (Z : VarB d t → Bool) : ℝ :=
  𝔼 g : GSign d, 𝔼 σ : GSwap d, signVal (chiSign g) * q (actSwap σ (actSign g Z))

/-- Projected feature weights `w̃` of `q̃` in the `Φ` basis. -/
public noncomputable def wTilde {d t : ℕ} (q : (VarB d t → Bool) → ℝ) : ColB d t → ℝ :=
  fun j =>
    ∑ T ∈ (Finset.univ.filter fun T : Finset (VarB d t) =>
      #T ≤ d ∧ signSupport T = ∅ ∧ colOfT T = j), fourierCoeff q T

/-- Any degree-`≤ d` Boolean polynomial projects under `qTilde` into the `PhiR` feature span. -/
public theorem qTilde_eq_sum_wTilde {d t : ℕ}
    {q : (VarB d t → Bool) → ℝ} (hdeg : ∀ T : Finset (VarB d t), d < #T → fourierCoeff q T = 0)
    (Z : VarB d t → Bool) :
    qTilde q Z = ∑ j : ColB d t, wTilde q j * PhiR Z j := by
  have hinner (g : GSign d) (σ : GSwap d) :
      signVal (chiSign g) * q (actSwap σ (actSign g Z)) =
        ∑ T : Finset (VarB d t),
          (fourierCoeff q T * (signVal (chiSign g) * chi ℝ T (maskSign g))) *
            chi ℝ T (actSwap σ Z) := by
    rw [← sum_fourierCoeff_mul_chi q (actSwap σ (actSign g Z)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [actSwap_actSign, actSign, chi_add]
    ring
  have hsurv :
      qTilde q Z =
        ∑ T ∈ (Finset.univ.filter fun T : Finset (VarB d t) =>
            #T ≤ d ∧ signSupport T = ∅),
          fourierCoeff q T * PhiR Z (colOfT T) := by
    simp only [qTilde]
    simp_rw [hinner, expect_sum_comm, ← mul_expect]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← expect_mul, ← mul_expect, mul_assoc, expect_signVal_chiSign_mul_chi]
    by_cases hle : #T ≤ d
    · by_cases hsupp : signSupport T = ∅
      · simp only [hle, hsupp, and_self, ↓reduceIte, one_mul,
          expect_swap_chi_surviving hle hsupp Z]
      · simp only [hle, hsupp, and_false, ↓reduceIte, zero_mul, mul_zero]
    · simp only [hle, false_and, ↓reduceIte, hdeg T (Nat.lt_of_not_le hle), zero_mul]
  rw [hsurv, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (ColB d t))) (g := colOfT) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wTilde, Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr (Finset.ext fun T => by simp [and_assoc]) fun T hT => ?_
  rw [(Finset.mem_filter.1 hT).right.right.right]

/-- The `targetCol` coordinate of `wTilde q` equals the single Fourier coefficient
`fourierCoeff q (targetSet d t)`. -/
public theorem wTilde_targetCol {d t : ℕ} (hd : 1 ≤ d) (q : (VarB d t → Bool) → ℝ) :
    wTilde q (targetCol d t) = fourierCoeff q (targetSet d t) := by
  have hfilt :
      (Finset.univ.filter fun T : Finset (VarB d t) =>
        #T ≤ d ∧ signSupport T = ∅ ∧ colOfT T = targetCol d t) = {targetSet d t} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hcard, _, hcol⟩ => eq_targetSet_of_colOfT_eq_targetCol hcard hcol,
      fun h => h ▸ ⟨(card_targetSet d t).le, targetSet_survives, colOfT_targetSet hd⟩⟩
  simp only [wTilde, hfilt, Finset.sum_singleton]

end Cslib.BitString.BoundaryElimination.Internal
