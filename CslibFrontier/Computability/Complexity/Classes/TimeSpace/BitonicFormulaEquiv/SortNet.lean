/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Gadgets

/-!
# Bitonic sorting network and sorted-adjacency CNF equivalence

Internal Layer-A equivalence for the unified Bitonic-sort (`sortCl`) and sorted-adjacency (`adjCl`)
clause generators used for both work tapes (`L = m`) and the input tape (`L = m + 1`):
1. `TapeRec L` bit encoding (`recBit`), decoding (`decodeTapeRec`), and layer-index arithmetic.
2. Soundness (`sort_layers_sound`, `adjCl_sound`) and canonical auxiliary assignment / completeness
   (`sortAuxVal`, `sortAux_complete`).
-/

public section

namespace Cslib.Complexity.TimeSpace.BitonicEquiv

open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL
open Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Part 1: Bitonic layer-index arithmetic and `TapeRec` bit encoding -/

private theorem numBitonicLayers_succ (d : ℕ) :
    numBitonicLayers (d + 1) = numBitonicLayers d + (d + 1) := by
  rw [← length_bitonicLayerParams, ← length_bitonicLayerParams]
  simp only [bitonicLayerParams, List.length_append, List.length_map, List.length_range]

private theorem tri_add_lt_numBitonicLayers {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    d * (d + 1) / 2 + (d - h) < numBitonicLayers m := by
  have h1 : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 2) / 2 := (numBitonicLayers_succ d).symm
  have h2 : (d + 1) * (d + 2) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hd (by omega))
  dsimp only [numBitonicLayers]
  omega

private theorem bitonicLayerParams_getElem_tri {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    (bitonicLayerParams m)[d * (d + 1) / 2 + (d - h)]'(
      (length_bitonicLayerParams m).symm ▸ tri_add_lt_numBitonicLayers hd hh) = (d, d - h) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [bitonicLayerParams]
    by_cases hdm : d < m
    · rw [List.getElem_append_left ((length_bitonicLayerParams m).symm ▸
        tri_add_lt_numBitonicLayers hdm hh)]
      exact ih hdm
    · obtain rfl : d = m := by omega
      rw [List.getElem_append_right ((length_bitonicLayerParams d).symm ▸
        Nat.le_add_right (d * (d + 1) / 2) _)]
      simp only [length_bitonicLayerParams, numBitonicLayers, Nat.add_sub_cancel_left,
        List.getElem_map, List.getElem_range]

private theorem exists_tri_of_lt_numBitonicLayers {m ℓ : ℕ} (hℓ : ℓ < numBitonicLayers m) :
    ∃ d h : ℕ, d < m ∧ h ≤ d ∧ ℓ = d * (d + 1) / 2 + (d - h) := by
  induction m with
  | zero =>
    simp only [numBitonicLayers] at hℓ
    omega
  | succ k ih =>
    by_cases hk : ℓ < numBitonicLayers k
    · obtain ⟨d, h, hd, hh, heq⟩ := ih hk
      exact ⟨d, h, Nat.lt_succ_of_lt hd, hh, heq⟩
    · rw [numBitonicLayers_succ] at hℓ
      dsimp only [numBitonicLayers] at hℓ hk
      exact ⟨k, k - (ℓ - k * (k + 1) / 2), Nat.lt_succ_self k, Nat.sub_le _ _, by omega⟩

private theorem xorBitonicLayer_congr {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} {dir₁ dir₂ : ℕ → Bool} {b₁ b₂ : ℕ} (hdir : dir₁ = dir₂) (hb : b₁ = b₂)
    (hb₁ : b₁ < d) (hb₂ : b₂ < d) (x : Fin (2 ^ d) → α) :
    xorBitonicLayer key d dir₁ b₁ hb₁ x = xorBitonicLayer key d dir₂ b₂ hb₂ x := by
  subst hdir hb
  rfl

private theorem xor_two_pow_lt {L h i : ℕ} (hh : h < L) (hi : i < 2 ^ L) :
    i ^^^ 2 ^ h < 2 ^ L := by
  simpa only [Nat.shiftLeft_eq, one_mul] using xor_pow_two_lt hi hh

private theorem xor_two_pow_invol (h i : ℕ) : (i ^^^ 2 ^ h) ^^^ 2 ^ h = i := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem bitonicDir_true_eq (stage L u : ℕ) :
    bitonicDir L true stage u = ((stage + 1 == L) || !u.testBit (stage + 1)) := by
  dsimp only [bitonicDir]
  by_cases he : stage + 1 = L <;> simp [he]

private theorem xorBitonicLayer_pair_eq {L stage h : ℕ} (hh : h < L)
    (arr : Fin (2 ^ L) → TapeRec L) (i : Fin (2 ^ L)) (hbit0 : i.val.testBit h = false) :
    let p : Fin (2 ^ L) := ⟨i.val ^^^ 2 ^ h, xor_two_pow_lt hh i.isLt⟩
    let asc : Bool := (stage + 1 == L) || !i.val.testBit (stage + 1)
    let sw : Bool :=
      if asc then decide (tapeRecKey (arr p) < tapeRecKey (arr i))
      else !decide (tapeRecKey (arr p) < tapeRecKey (arr i))
    let out := xorBitonicLayer tapeRecKey L (bitonicDir L true stage) h hh arr
    out i = (if sw then arr p else arr i) ∧ out p = (if sw then arr i else arr p) := by
  intro p asc sw out
  have hsh : (1 <<< h : ℕ) = 2 ^ h := by rw [Nat.shiftLeft_eq, one_mul]
  have hp1 : p.val.testBit h = true := by
    dsimp only [p]
    rw [Nat.testBit_xor, hbit0, Nat.testBit_two_pow_self]
    rfl
  have hpart_i : (⟨i.val ^^^ (1 <<< h), xor_pow_two_lt i.isLt hh⟩ : Fin (2 ^ L)) = p :=
    Fin.ext (congrArg (i.val ^^^ ·) hsh)
  have hpart_p : (⟨p.val ^^^ (1 <<< h), xor_pow_two_lt p.isLt hh⟩ : Fin (2 ^ L)) = i :=
    Fin.ext ((congrArg (p.val ^^^ ·) hsh).trans (xor_two_pow_invol h i.val))
  dsimp only [out, xorBitonicLayer]
  simp only [hpart_i, hpart_p, hbit0, hp1, Bool.false_eq_true, ↓reduceIte, bitonicDir_true_eq]
  exact ⟨rfl, rfl⟩

/-- Record bit-value `sub < 2 * L + 5` of `r : TapeRec L`. -/
@[expose] def recBit {L : ℕ} (r : TapeRec L) (sub : ℕ) : Bool :=
  if sub < L then r.time.val.testBit sub
  else if sub < 2 * L + 1 then r.pos.val.testBit (sub - L)
  else if sub = 2 * L + 1 then (optBoolBits r.readSym).1
  else if sub = 2 * L + 2 then (optBoolBits r.readSym).2
  else if sub = 2 * L + 3 then (optBoolBits r.writtenSym).1
  else (optBoolBits r.writtenSym).2

/-- Time-bit projection of `recBit`. -/
theorem recBit_time {L : ℕ} (r : TapeRec L) {b : ℕ} (hb : b < L) :
    recBit r b = r.time.val.testBit b := ite_eq_left hb

/-- Position-bit projection of `recBit`. -/
theorem recBit_pos {L : ℕ} (r : TapeRec L) {b : ℕ} (hb : b < L + 1) :
    recBit r (L + b) = r.pos.val.testBit b := by
  simp [recBit, show ¬(L + b < L) by omega, show L + b < 2 * L + 1 by omega]

/-- Read-symbol presence-bit projection of `recBit`. -/
theorem recBit_read0 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 1) = (optBoolBits r.readSym).1 := by
  simp [recBit, show ¬(2 * L + 1 < L) by omega]

/-- Read-symbol value-bit projection of `recBit`. -/
theorem recBit_read1 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 2) = (optBoolBits r.readSym).2 := by
  simp [recBit, show ¬(2 * L + 2 < L) by omega, show ¬(2 * L + 2 < 2 * L + 1) by omega]

/-- Written-symbol presence-bit projection of `recBit`. -/
theorem recBit_write0 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 3) = (optBoolBits r.writtenSym).1 := by
  simp [recBit, show ¬(2 * L + 3 < L) by omega, show ¬(2 * L + 3 < 2 * L + 1) by omega]

/-- Written-symbol value-bit projection of `recBit`. -/
theorem recBit_write1 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 4) = (optBoolBits r.writtenSym).2 := by
  simp [recBit, show ¬(2 * L + 4 < L) by omega, show ¬(2 * L + 4 < 2 * L + 1) by omega]

private theorem ofBits_recBit_key {L : ℕ} (r : TapeRec L) :
    Nat.ofBits (fun b : Fin (2 * L + 1) => recBit r b) = tapeRecKey r := by
  have hpow : 2 ^ (2 * L + 1) = 2 ^ (L + 1) * 2 ^ L := by
    rw [← pow_add, show L + 1 + L = 2 * L + 1 by omega]
  refine ofBits_eq_of_testBit (by
    simpa only [tapeRecKey, hpow, Nat.mul_comm (2 ^ L) r.pos.val] using
      Nat.mul_add_lt_mul_of_lt_of_lt r.pos.isLt r.time.isLt) fun ⟨b, hb⟩ => ?_
  dsimp only [recBit, tapeRecKey]
  rw [Nat.mul_comm r.pos.val (2 ^ L), Nat.testBit_two_pow_mul_add r.pos.val r.time.isLt b]
  split_ifs <;> rfl

/-- Decode a `TapeRec L` from `σ` at `(blk = 8, tape, layer, i)`. -/
@[expose] def decodeTapeRec (tbl : LinTable) (n tape L ℓ i : ℕ) (σ : ℕ → Bool) : TapeRec L where
  time := ⟨Nat.ofBits fun b : Fin L => σ (tbl.varIdx n i 8 tape ℓ b), Nat.ofBits_lt_two_pow _⟩
  pos := ⟨Nat.ofBits fun b : Fin (L + 1) => σ (tbl.varIdx n i 8 tape ℓ (L + b)),
    Nat.ofBits_lt_two_pow _⟩
  readSym := decodeOptBoolBits (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 1)))
    (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 2)))
  writtenSym := decodeOptBoolBits (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 3)))
    (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 4)))

/-! ### Part 2: Soundness of `sortCl` and `adjCl` -/

section SortNet

variable (tbl : LinTable) (n tape L : ℕ) (σ : ℕ → Bool)

local notation "vS" => tbl.varIdx n

private theorem sortCl_pair_sound (stage h i : ℕ) (htape : tape < tbl.rTape) (hst : stage < L)
    (hh : h ≤ stage) (hi : i < 2 ^ L) (hbit0 : i.testBit h = false)
    (hcl : ∀ sub < 2 * L + 5, ∀ csel < 24,
      (tbl.sortCl n tape L stage h i sub csel).eval σ = true) :
    let ℓ := stage * (stage + 1) / 2 + (stage - h)
    let p := i ^^^ 2 ^ h
    let sw :=
      if ((stage + 1 == L) || !i.testBit (stage + 1)) then
        decide (tapeRecKey (decodeTapeRec tbl n tape L ℓ p σ) <
          tapeRecKey (decodeTapeRec tbl n tape L ℓ i σ))
      else
        !decide (tapeRecKey (decodeTapeRec tbl n tape L ℓ p σ) <
          tapeRecKey (decodeTapeRec tbl n tape L ℓ i σ))
    ∀ sub < 2 * L + 5,
      σ (vS i 8 tape (ℓ + 1) sub) =
        (if sw then σ (vS p 8 tape ℓ sub) else σ (vS i 8 tape ℓ sub)) ∧
      σ (vS p 8 tape (ℓ + 1) sub) =
        (if sw then σ (vS i 8 tape ℓ sub) else σ (vS p 8 tape ℓ sub)) := by
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  set p := i ^^^ 2 ^ h
  have hcl' (sub : ℕ) (hsub : sub < 2 * L + 5) (csel : ℕ) (hcs : csel < 24) := by
    simpa only [sortCl, htape, hst, hh, hi, hbit0, hsub, decide_true, Bool.not_false,
      Bool.and_self, ↓reduceIte] using hcl sub hsub csel hcs
  have hlt0 : σ (vS i 9 tape ℓ 0) = false := by
    simpa only [Nat.reduceLT, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] using
      hcl' 0 (by omega) 13 (by omega)
  have hlt_val := ltComp_val_eq (2 * L + 1) (fun b => σ (vS p 8 tape ℓ b))
    (fun b => σ (vS i 8 tape ℓ b)) (fun b => σ (vS i 9 tape ℓ b)) hlt0 fun b hb => by
      obtain ⟨heqv, hltS, heqL, hlt1⟩ :=
        (sortCmpCl_eval_iff tbl n tape L ℓ i p b σ).1 fun c hc => by
          simpa only [hc, hb, ↓reduceIte] using hcl' b (by omega) c (by omega)
      rw [hlt1, hltS, heqL, heqv, Bool.and_comm]
  have hkey (u : ℕ) :
      Nat.ofBits (fun b : Fin (2 * L + 1) => σ (vS u 8 tape ℓ b)) =
        tapeRecKey (decodeTapeRec tbl n tape L ℓ u σ) := by
    refine (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => ?_)).trans (ofBits_recBit_key _)
    dsimp only [recBit, decodeTapeRec]
    by_cases h1 : b < L
    · rw [ite_eq_left h1, Nat.testBit_ofBits_lt _ b h1]
    · rw [ite_eq_right h1, ite_eq_left hb, Nat.testBit_ofBits_lt _ (b - L) (by omega),
        Nat.add_sub_cancel' (by omega)]
  rw [hkey p, hkey i] at hlt_val
  let ltDec := decide (tapeRecKey (decodeTapeRec tbl n tape L ℓ p σ) <
    tapeRecKey (decodeTapeRec tbl n tape L ℓ i σ))
  have hsw_eq : σ (vS i 9 tape ℓ (2 * L + 2)) =
      if ((stage + 1 == L) || !i.testBit (stage + 1)) then ltDec else !ltDec := by
    have hbool : ∀ (a b c : Bool), (c = false ∨ b = a) → (c = true ∨ b = !a) →
        c = if a then b else !b := by decide
    have c14 := hcl' 0 (by omega) 14 (by omega)
    have c15 := hcl' 0 (by omega) 15 (by omega)
    simp only [Nat.reduceLT, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      binCl_eval_iff] at c14 c15
    rw [hlt_val] at c14 c15
    exact hbool _ _ _ c14 c15
  dsimp only
  intro sub hsub
  rw [← hsw_eq]
  exact (sortSwapCl_eval_iff tbl n tape ℓ i p (vS i 9 tape ℓ (2 * L + 2)) sub σ).1 fun c hc => by
    simpa only [show ¬(16 + c < 13) by omega, show ¬(16 + c < 16) by omega,
      Nat.add_sub_cancel_left, ↓reduceIte] using hcl' sub hsub (16 + c) (by omega)

private theorem sortCl_sound (stage h : ℕ) (htape : tape < tbl.rTape) (hst : stage < L)
    (hh : h ≤ stage)
    (hcl : ∀ i < 2 ^ L, ∀ sub < 2 * L + 5, ∀ csel < 24,
      (tbl.sortCl n tape L stage h i sub csel).eval σ = true) :
    let ℓ := stage * (stage + 1) / 2 + (stage - h)
    (fun i : Fin (2 ^ L) => decodeTapeRec tbl n tape L (ℓ + 1) i.val σ) =
      xorBitonicLayer tapeRecKey L (bitonicDir L true stage) h (by omega)
        (fun i : Fin (2 ^ L) => decodeTapeRec tbl n tape L ℓ i.val σ) := by
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  let arr : Fin (2 ^ L) → TapeRec L := fun u => decodeTapeRec tbl n tape L ℓ u.val σ
  have hdec (i₁ i₂ i₃ : ℕ) (sw : Bool)
      (h : ∀ sub < 2 * L + 5,
        σ (vS i₁ 8 tape (ℓ + 1) sub) =
          if sw then σ (vS i₂ 8 tape ℓ sub) else σ (vS i₃ 8 tape ℓ sub)) :
      decodeTapeRec tbl n tape L (ℓ + 1) i₁ σ =
        if sw then decodeTapeRec tbl n tape L ℓ i₂ σ else decodeTapeRec tbl n tape L ℓ i₃ σ := by
    cases sw <;>
      exact TapeRec.ext
        (Fin.ext (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => h (L + b) (by omega))))
        (Fin.ext (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => h b (by omega))))
        (congrArg₂ decodeOptBoolBits (h (2 * L + 1) (by omega)) (h (2 * L + 2) (by omega)))
        (congrArg₂ decodeOptBoolBits (h (2 * L + 3) (by omega)) (h (2 * L + 4) (by omega)))
  funext i
  by_cases hb : i.val.testBit h = false
  · rw [(xorBitonicLayer_pair_eq (stage := stage) (by omega) arr i hb).1]
    exact hdec i.val (i.val ^^^ 2 ^ h) i.val _ fun sub hsub =>
      (sortCl_pair_sound tbl n tape L σ stage h i.val htape hst hh i.isLt hb
        (hcl i.val i.isLt) sub hsub).1
  · set p : Fin (2 ^ L) := ⟨i.val ^^^ 2 ^ h, xor_two_pow_lt (by omega) i.isLt⟩
    have hp0 : p.val.testBit h = false := by
      rw [Nat.testBit_xor, Bool.eq_true_of_not_eq_false hb, Nat.testBit_two_pow_self]
      rfl
    have hpinv : p.val ^^^ 2 ^ h = i.val := xor_two_pow_invol h i.val
    have hout := (xorBitonicLayer_pair_eq (stage := stage) (by omega) arr p hp0).2
    rw [show (⟨p.val ^^^ 2 ^ h, xor_two_pow_lt (by omega) p.isLt⟩ : Fin (2 ^ L)) = i from
      Fin.ext hpinv] at hout
    rw [hout]
    exact hdec i.val p.val i.val _ fun sub hsub => by
      have hp := (sortCl_pair_sound tbl n tape L σ stage h p.val htape hst hh p.isLt hp0
        (hcl p.val p.isLt) sub hsub).2
      rwa [hpinv] at hp

/-- Layer-by-layer Bitonic sorting network recurrence on `layers`. -/
abbrev LayersStepValid {L : ℕ}
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L) : Prop :=
  ∀ ℓ : Fin (numBitonicLayers L),
    let p := (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm)
    layers ℓ.succ =
      xorBitonicLayer tapeRecKey L (bitonicDir L true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (layers ℓ.castSucc)

/-- Sorted-adjacency read/write consistency predicate on final layer `arr`. -/
abbrev SortedAdjValid {L : ℕ} (arr : Fin (2 ^ L) → TapeRec L) : Prop :=
  (arr ⟨0, Nat.two_pow_pos L⟩).readSym = none ∧
  ∀ (u : ℕ) (hu : u + 1 < 2 ^ L),
    (arr ⟨u + 1, hu⟩).readSym =
      if (arr ⟨u + 1, hu⟩).pos = (arr ⟨u, by omega⟩).pos then
        (arr ⟨u, by omega⟩).writtenSym
      else none

/-- Soundness across all Bitonic sorting layers using `sortCl_sound`. -/
theorem sort_layers_sound (htape : tape < tbl.rTape)
    (hcl : ∀ stage < L, ∀ h < L, ∀ i < 2 ^ L, ∀ sub < 2 * L + 5, ∀ csel < 24,
      (tbl.sortCl n tape L stage h i sub csel).eval σ = true) :
    LayersStepValid (fun ℓ i => decodeTapeRec tbl n tape L ℓ.val i.val σ) := by
  intro ℓ
  obtain ⟨stage, h, hst, hh, heq⟩ := exists_tri_of_lt_numBitonicLayers ℓ.isLt
  have hget : (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm) =
      (stage, stage - h) := by
    convert bitonicLayerParams_getElem_tri (m := L) hst hh using 2
  have hsnd := sortCl_sound tbl n tape L σ stage h htape hst hh
    (fun i hi sub hsub csel hcs => hcl stage hst h (by omega) i hi sub hsub csel hcs)
  rw [← heq] at hsnd
  exact hsnd.trans (xorBitonicLayer_congr tapeRecKey (by rw [hget])
    (by rw [hget, Nat.sub_sub_self hh]) (by omega) _ _)

/-- Soundness of sorted-adjacency clauses `adjCl` for tape `tape` of log-width `L`. -/
theorem adjCl_sound (htape : tape < tbl.rTape)
    (hcl : ∀ u < 2 ^ L, ∀ sub < L + 1, ∀ csel < 16,
      (tbl.adjCl n tape L u sub csel).eval σ = true) :
    SortedAdjValid
      (fun u : Fin (2 ^ L) => decodeTapeRec tbl n tape L (L * (L + 1) / 2) u.val σ) := by
  set Llast := L * (L + 1) / 2
  have hcl' (u : ℕ) (hu : u < 2 ^ L) (sub : ℕ) (hsub : sub < L + 1) (c : ℕ) (hc : c < 16) := by
    simpa only [adjCl, htape, hu, hsub, decide_true, Bool.and_self, ↓reduceIte] using
      hcl u hu sub hsub c hc
  constructor
  · have c0 := hcl' 0 (Nat.two_pow_pos L) 0 (Nat.succ_pos L) 0 (by omega)
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, unitCl_eval_iff] at c0
    simp only [decodeTapeRec, Llast, c0, decodeOptBoolBits]
  · intro u hu
    have hstep (sub : ℕ) (hsub : sub < L + 1) :=
      (adjStepCl_eval_iff tbl n tape L u sub σ).1 fun c hc2 hc16 => by
        simpa only [beq_eq_false_iff_ne.2 (by omega : c ≠ 0),
          beq_eq_false_iff_ne.2 (by omega : c ≠ 1), Bool.false_eq_true, hu, ↓reduceIte] using
          hcl' u (by omega) sub hsub c hc16
    have hsame_eq := prefixAndEq_val_eq (L + 1)
      (fun b => σ (vS u 8 tape Llast (L + b)))
      (fun b => σ (vS (u + 1) 8 tape Llast (L + b)))
      (fun b => σ (vS u 12 tape 1 b))
      ((hstep 0 (Nat.succ_pos L)).1 rfl)
      fun b hb => by rw [(hstep b hb).2.2.1, (hstep b hb).2.1]
    obtain ⟨hsame_t, hsame_f⟩ := (hstep 0 (Nat.succ_pos L)).2.2.2 rfl
    split_ifs with hpos
    · obtain ⟨h0, h1⟩ := hsame_t (hsame_eq.trans (decide_eq_true (congrArg Fin.val hpos).symm))
      simp only [decodeTapeRec, Llast, h0, h1]
    · obtain ⟨h0, _⟩ := hsame_f
        (hsame_eq.trans (decide_eq_false fun h => hpos (Fin.ext h.symm)))
      simp only [decodeTapeRec, Llast, h0, decodeOptBoolBits]

/-! ### Part 3: Canonical auxiliary assignment (`sortAuxVal`) and completeness -/

/-- Canonical truth assignment for Bitonic-sort and adjacency blocks (`8 ≤ blk < 16`). -/
@[expose] def sortAuxVal {L : ℕ}
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (blk wire lay sub : ℕ) : Bool :=
  match blk with
  | 8 =>
    if hℓ : lay < numBitonicLayers L + 1 then
      if hi : wire < 2 ^ L then recBit (layers ⟨lay, hℓ⟩ ⟨wire, hi⟩) sub else false
    else false
  | 9 | 10 | 11 =>
    if hℓ : lay < numBitonicLayers L then
      if hi : wire < 2 ^ L then
        let lh := (bitonicLayerParams L)[lay]'(hℓ.trans_eq (length_bitonicLayerParams L).symm)
        let h := lh.1 - lh.2
        if hh : h < L then
          let p : Fin (2 ^ L) :=
            ⟨wire ^^^ 2 ^ h, ((Nat.shiftLeft_eq 1 h).trans (one_mul _)) ▸ xor_pow_two_lt hi hh⟩
          let A := recBit (layers ⟨lay, Nat.lt_succ_of_le hℓ.le⟩ p)
          let B := recBit (layers ⟨lay, Nat.lt_succ_of_le hℓ.le⟩ ⟨wire, hi⟩)
          let asc : Bool := (lh.1 + 1 == L) || !wire.testBit (lh.1 + 1)
          match blk with
          | 9 =>
            if sub ≤ 2 * L + 1 then ltBits A B sub
            else if asc then ltBits A B (2 * L + 1) else !ltBits A B (2 * L + 1)
          | 10 => A sub == B sub
          | _ =>
            if sub < 2 * L + 1 then B sub && !A sub
            else (A (sub - (2 * L + 1)) == B (sub - (2 * L + 1))) && ltBits A B (sub - (2 * L + 1))
        else false
      else false
    else false
  | _ =>
    if hu : wire + 1 < 2 ^ L then
      let prev := layers (Fin.last _) ⟨wire, by omega⟩
      let curr := layers (Fin.last _) ⟨wire + 1, hu⟩
      if lay = 0 then prev.pos.val.testBit sub == curr.pos.val.testBit sub
      else prefEq prev.pos.val curr.pos.val sub
    else false

private theorem sortCl_complete (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (hstep : LayersStepValid layers)
    (hσ : ∀ (blk wire lay sub : ℕ), 8 ≤ blk → blk < rBlk → lay ≤ numBitonicLayers L →
      sub ≤ 4 * L + 5 → σ (vS wire blk tape lay sub) = sortAuxVal layers blk wire lay sub)
    (stage h i sub csel : ℕ) : (tbl.sortCl n tape L stage h i sub csel).eval σ = true := by
  dsimp only [sortCl]
  refine eval_ite_taut fun hcond => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨⟨⟨_, hst⟩, hh⟩, hi⟩, hbit0⟩, hsub⟩ := hcond
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  have hℓ : ℓ < numBitonicLayers L := tri_add_lt_numBitonicLayers hst hh
  have hget := bitonicLayerParams_getElem_tri (m := L) hst hh
  have hsub_h : stage - (stage - h) = h := Nat.sub_sub_self hh
  let iFin : Fin (2 ^ L) := ⟨i, hi⟩
  let pFin : Fin (2 ^ L) := ⟨i ^^^ 2 ^ h, xor_two_pow_lt (by omega) hi⟩
  let ℓFin : Fin (numBitonicLayers L + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ.le⟩
  let ℓNext : Fin (numBitonicLayers L + 1) := ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩
  let recP := recBit (layers ℓFin pFin)
  let recI := recBit (layers ℓFin iFin)
  have hrec (ℓ' : Fin (numBitonicLayers L + 1)) (u : Fin (2 ^ L)) :
      σ (vS u.val 8 tape ℓ'.val sub) = recBit (layers ℓ' u) sub := by
    simpa only [sortAuxVal, ℓ'.isLt, u.isLt, ↓reduceDIte] using
      hσ 8 u.val ℓ'.val sub (by omega) (by decide) (by omega) (by omega)
  have h9 (s : ℕ) (hs : s ≤ 2 * L + 2) :
      σ (vS i 9 tape ℓ s) =
        if s ≤ 2 * L + 1 then ltBits recP recI s
        else if ((stage + 1 == L) || !i.testBit (stage + 1)) then ltBits recP recI (2 * L + 1)
        else !ltBits recP recI (2 * L + 1) := by
    simpa only [sortAuxVal, ℓ, hℓ, hi, hget, hsub_h, show h < L by omega, ↓reduceDIte,
      ℓFin, pFin, iFin, recP, recI] using hσ 9 i ℓ s (by omega) (by decide) hℓ.le (by omega)
  have hlt_eq (s : ℕ) (hs : s ≤ 2 * L + 1) := (h9 s (by omega)).trans (ite_eq_left hs)
  have hsw_eq := (h9 (2 * L + 2) le_rfl).trans (ite_eq_right (by omega))
  refine ite_eval_of (fun hc13 => eval_ite_taut fun hsub' => ?_) (fun _ =>
    ite_eval_of (fun hc16 => eval_ite_taut fun _ => ?_) (fun _ => ?_))
  · have h10 := hσ 10 i ℓ sub (by omega) (by decide) hℓ.le (by omega)
    have h11a := hσ 11 i ℓ sub (by omega) (by decide) hℓ.le (by omega)
    have h11b := hσ 11 i ℓ (2 * L + 1 + sub) (by omega) (by decide) hℓ.le (by omega)
    simp only [sortAuxVal, ℓ, hℓ, hi, hget, hsub_h, show h < L by omega, hsub',
      show ¬(2 * L + 1 + sub < 2 * L + 1) by omega, Nat.add_sub_cancel_left, ↓reduceDIte,
      ↓reduceIte] at h10 h11a h11b
    exact (sortCmpCl_eval_iff tbl n tape L ℓ i pFin.val sub σ).2
      ⟨by rw [hrec ℓFin pFin, hrec ℓFin iFin, h10], by rw [hrec ℓFin pFin, hrec ℓFin iFin, h11a],
       by rw [h10, hlt_eq sub (by omega), h11b],
       by rw [h11a, h11b, hlt_eq (sub + 1) (by omega), ltBits]⟩ csel hc13
  · split_ifs
    · exact (unitCl_eval_iff ..).2 (hlt_eq 0 (by omega))
    all_goals
      rw [binCl_eval_iff, hsw_eq, hlt_eq (2 * L + 1) le_rfl]
      cases ((stage + 1 == L) || !i.testBit (stage + 1)) <;>
        cases ltBits recP recI (2 * L + 1) <;> simp
  · by_cases hc24 : csel < 24
    · have hlayer : layers ℓNext =
          xorBitonicLayer tapeRecKey L (bitonicDir L true stage) h (by omega) (layers ℓFin) :=
        (hstep ⟨ℓ, hℓ⟩).trans (xorBitonicLayer_congr tapeRecKey
          (by rw [hget]) (by simpa only [ℓ, hget] using hsub_h) _ (by omega) _)
      obtain ⟨hi_eq, hp_eq⟩ := xorBitonicLayer_pair_eq (stage := stage) (by omega)
        (layers ℓFin) iFin hbit0
      rw [ltBits_eq_decide, ofBits_recBit_key, ofBits_recBit_key] at hsw_eq
      exact (sortSwapCl_eval_iff tbl n tape ℓ i pFin.val (vS i 9 tape ℓ (2 * L + 2)) sub σ).2
        ⟨by rw [hrec ℓNext iFin, hrec ℓFin pFin, hrec ℓFin iFin, hsw_eq, hlayer, hi_eq,
            apply_ite (fun r => recBit r sub)],
         by rw [hrec ℓNext pFin, hrec ℓFin iFin, hrec ℓFin pFin, hsw_eq, hlayer, hp_eq,
            apply_ite (fun r => recBit r sub)]⟩ (csel - 16) (by omega)
    · dsimp only [sortSwapCl]
      split_ifs <;> first | omega | exact tbl.tautCl_eval n σ

private theorem adjCl_complete (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (hvalid : SortedAdjValid (layers (Fin.last _)))
    (hσ : ∀ (blk wire lay sub : ℕ), 8 ≤ blk → blk < rBlk →
      (lay ≤ numBitonicLayers L ∨ lay < 8) → sub ≤ 4 * L + 5 →
      σ (vS wire blk tape lay sub) = sortAuxVal layers blk wire lay sub)
    (u sub csel : ℕ) : (tbl.adjCl n tape L u sub csel).eval σ = true := by
  dsimp only [adjCl]
  refine eval_ite_taut fun hcond => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨_, hu⟩, hsub⟩ := hcond
  obtain ⟨hfirst, hadj⟩ := hvalid
  let arr := layers (Fin.last (numBitonicLayers L))
  have hrec (w : Fin (2 ^ L)) (s : ℕ) (hs : s < 2 * L + 5) :
      σ (vS w.val 8 tape (L * (L + 1) / 2) s) = recBit (arr w) s := by
    rw [show L * (L + 1) / 2 = numBitonicLayers L from rfl,
      hσ 8 w.val (numBitonicLayers L) s (by omega) (by decide) (.inl le_rfl) (by omega)]
    simp only [sortAuxVal, Nat.lt_succ_self, w.isLt, ↓reduceDIte]
    rfl
  refine ite_eval_of (fun _ => eval_ite_taut fun _ => ?_) fun hc0 =>
    ite_eval_of (fun _ => eval_ite_taut fun _ => ?_) fun hc1 => eval_ite_taut fun hu1 => ?_
  · rw [unitCl_eval_iff, hrec ⟨0, Nat.two_pow_pos L⟩ _ (by omega), recBit_read0, hfirst]
    rfl
  · rw [unitCl_eval_iff, hrec ⟨0, Nat.two_pow_pos L⟩ _ (by omega), recBit_read1, hfirst]
    rfl
  · simp only [beq_iff_eq] at hc0 hc1
    by_cases hc16 : csel < 16
    · let rU := arr ⟨u, hu⟩
      let rN := arr ⟨u + 1, hu1⟩
      have h12a (b : ℕ) (hb : b < L + 1) :
          σ (vS u 12 tape 0 b) = (rU.pos.val.testBit b == rN.pos.val.testBit b) := by
        simpa only [sortAuxVal, hu1, ↓reduceDIte, ↓reduceIte, rU, rN, arr] using
          hσ 12 u 0 b (by omega) (by decide) (.inr (by omega)) (by omega)
      have h12b (b : ℕ) (hb : b ≤ L + 1) :
          σ (vS u 12 tape 1 b) = prefEq rU.pos.val rN.pos.val b := by
        simpa only [sortAuxVal, hu1, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, ↓reduceIte,
          rU, rN, arr] using hσ 12 u 1 b (by omega) (by decide) (.inr (by omega)) (by omega)
      have hsame : σ (vS u 12 tape 1 (L + 1)) = decide (rU.pos.val = rN.pos.val) :=
        (h12b (L + 1) le_rfl).trans (prefEq_eq rU.pos.isLt rN.pos.isLt)
      refine (adjStepCl_eval_iff tbl n tape L u sub σ).2
        ⟨fun _ => h12b 0 (by omega),
         by rw [hrec ⟨u, hu⟩ (L + sub) (by omega), recBit_pos _ hsub,
           hrec ⟨u + 1, hu1⟩ (L + sub) (by omega), recBit_pos _ hsub, h12a sub hsub],
         by rw [h12b sub (by omega), h12a sub hsub, h12b (sub + 1) (by omega), prefEq],
         fun _ => ⟨fun hst => ?_, fun hsf => ?_⟩⟩ csel (by omega) hc16
      · have hsym : rN.readSym = rU.writtenSym := by
          rw [hadj u hu1, ite_eq_left (Fin.ext (of_decide_eq_true (hsame ▸ hst)).symm)]
        exact ⟨by rw [hrec ⟨u + 1, hu1⟩ (2 * L + 1) (by omega), recBit_read0,
            hrec ⟨u, hu⟩ (2 * L + 3) (by omega), recBit_write0, hsym],
          by rw [hrec ⟨u + 1, hu1⟩ (2 * L + 2) (by omega), recBit_read1,
            hrec ⟨u, hu⟩ (2 * L + 4) (by omega), recBit_write1, hsym]⟩
      · have hpne : rN.pos ≠ rU.pos := fun h =>
          Bool.noConfusion ((hsame.trans (decide_eq_true (congrArg Fin.val h).symm)).symm.trans hsf)
        have hsym : rN.readSym = none := by rw [hadj u hu1, ite_eq_right hpne]
        exact ⟨(hrec ⟨u + 1, hu1⟩ (2 * L + 1) (by omega)).trans
            ((recBit_read0 _).trans (hsym ▸ rfl)),
          (hrec ⟨u + 1, hu1⟩ (2 * L + 2) (by omega)).trans
            ((recBit_read1 _).trans (hsym ▸ rfl))⟩
    · dsimp only [adjStepCl]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> first | omega | exact tbl.tautCl_eval n σ

/-- Completeness of `sortCl` and `adjCl` for any assignment agreeing with `sortAuxVal` on
blocks `8 ≤ blk < 16`. -/
theorem sortAux_complete (hL : L ≤ tbl.m n + 1)
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (hstep : LayersStepValid layers) (hadj : SortedAdjValid (layers (Fin.last _)))
    (hσ : ∀ (blk wire lay sub : ℕ), 8 ≤ blk → blk < rBlk → lay < tbl.rLay n → sub < tbl.rSub n →
      σ (vS wire blk tape lay sub) = sortAuxVal layers blk wire lay sub) :
    (∀ stage h i sub csel, (tbl.sortCl n tape L stage h i sub csel).eval σ = true) ∧
    (∀ u sub csel, (tbl.adjCl n tape L u sub csel).eval σ = true) := by
  have hm2 : 2 ≤ tbl.m n := tbl.two_le_m n
  have hLlay (l : ℕ) (hl : l ≤ numBitonicLayers L) : l < tbl.rLay n := by
    have hhalf : L * (L + 1) / 2 ≤ L * (L + 1) := Nat.div_le_self _ _
    have hmul : L * (L + 1) < (tbl.m n + 3) * (tbl.m n + 3) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    dsimp only [numBitonicLayers, rLay] at hl ⊢
    omega
  have hsub_lt (s : ℕ) (hs : s ≤ 4 * L + 5) : s < tbl.rSub n := by
    dsimp only [rSub]
    omega
  exact ⟨sortCl_complete tbl n tape L σ layers hstep
      (fun blk w lay sub h8 h16 hl hs => hσ blk w lay sub h8 h16 (hLlay lay hl) (hsub_lt sub hs)),
    adjCl_complete tbl n tape L σ layers hadj
      (fun blk w lay sub h8 h16 hl hs => hσ blk w lay sub h8 h16
        (hl.elim (hLlay lay) (rLay_lt_of_lt_eight tbl n lay)) (hsub_lt sub hs))⟩

end SortNet

end Cslib.Complexity.TimeSpace.BitonicEquiv
