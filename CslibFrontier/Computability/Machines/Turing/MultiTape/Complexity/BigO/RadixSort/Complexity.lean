/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Native Multi-Tape Complexity of Radix Sort, Mask Enumeration, and `linearPolyBox` Calculus

Native `MultiTapeTM` (`ComputableInOWithOutput`) bounds for `BigO.RadixSort.Core` together with the
composable `linearPolyBox` complexity-envelope calculus.

## Main definitions

* `Turing.MultiTapeTM.encStateStream`: framed state-and-stream encoding
  `encProd encS (encList encA)`.
* `Turing.MultiTapeTM.encRadixList`: framed `(keyBits, payload)` list encoding for `radixSortLSB`.
* `Turing.MultiTapeTM.linearPolyBox`: linear-times-polynomial complexity envelope.

## Main results

* `Turing.MultiTapeTM.computableInO_pair_const_id`, `.computableInO_streamFlatMapWith`: streaming
  pairing and parameterized `flatMap` bounds.
* `Turing.MultiTapeTM.computableInO_radixPass`, `.computableInO_radixSortLSB`: native LSB
  radix-sort complexity bounds.
* `Turing.MultiTapeTM.computableInO_allMasks`: `O(2 ^ n · poly(n))` enumeration of `allMasks n`.
* `Turing.MultiTapeTM.computableInO_prod_box`, `.computableInO_append_box`,
  `.computableInO_comp_polyBox`, `.computableInO_streamMap_box`,
  `.computableInO_radixSortLSB_box`: closure of `linearPolyBox` under pairing, list append,
  polynomial-time post-composition, streaming `List.map`, and `radixSortLSB`.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInPolyTime

private theorem BigOLe.add_mul_pow_max {ι : Type*} (a m b : ι → ℕ) (d₀ d₁ : ℕ) :
    (fun x => a x + m x * (b x + 1) ^ d₀ + (a x + m x * (b x + 1) ^ d₁)) ≼
      fun x => a x + m x * (b x + 1) ^ max d₀ d₁ :=
  BigOLe.add
    (BigOLe.of_le fun _ => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₀ d₁))) _)
    (BigOLe.of_le fun _ => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₀ d₁))) _)

/-- Framed state-and-stream encoding `encProd encS (encList encA)` for streaming list passes. -/
abbrev encStateStream {σ α : Type} (encS : σ ↪ List Bool) (encA : α ↪ List Bool) :
    (σ × List α) ↪ List Bool :=
  encProd encS (encList encA)

/-- Pairing a constant state with a list runs in linear `ComputableInOWithOutput` time and space. -/
theorem computableInO_pair_const_id {α σ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} (s : σ) :
    ComputableInOWithOutput (fun L : List α => (s, L)) (encList encA) (encStateStream encS encA)
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) :=
  ((ComputableInOWithOutput.constZero s).prod (ComputableInOWithOutput.id')).weaken (by bigO)
    (by bigO)

/-- Streaming parameterized `flatMap` over a list in time and space linear in `L.length` times a
polynomial in the parameter and max element length. -/
theorem computableInO_streamFlatMapWith {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : π × α → List β) (hf : ComputableInPolyTime f (encProd encP encA) (encList encB)) :
    ∃ d, ComputableInOWithOutput (fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
      (encStateStream encP encA) (encList encB)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨d_out, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c_out, hc_out⟩ := hdeg.inO.length_le
  let W (q : π × List α) := (encP q.1).length + listMax (fun a => (encA a).length) q.2
  have hlen_aux (p : π) (M : ℕ) : ∀ l : List α, (∀ a ∈ l, (encA a).length ≤ M) →
      (encList encB (l.flatMap fun a => f (p, a))).length ≤
        (2 * c_out * 3 ^ d_out) * (l.length * ((encP p).length + M + 1) ^ d_out) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha := hl a (List.mem_cons_self ..)
      have hpow : ((encProd encP encA (p, a)).length + 1) ^ d_out ≤
          3 ^ d_out * ((encP p).length + M + 1) ^ d_out :=
        (Nat.pow_le_pow_left (by enc_len) d_out).trans_eq (Nat.mul_pow _ _ _)
      have h1 : 1 ≤ 3 ^ d_out * ((encP p).length + M + 1) ^ d_out :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have := hc_out (p, a)
      have := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons, encList_append, List.length_append, List.length_cons]
      nlinarith
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold (encA := encA) (encS := encP) (encB := encB)
    Prod.fst Prod.snd (fun _ => rfl) (fst encP encA) hf
    (g := fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
    (fun ⟨p, L⟩ => by
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.flatMap_cons, encList_append, streamEmit, ih])
    (lMax := W) (B := fun q => (q.2.length + 1) * (W q + 1) ^ d_out) 1
    (fun q j _ => (congrArg (fun s => (encP s).length) (streamState_const q.1 q.2 j)).trans_le
      (((Nat.le_add_right _ _).trans (Nat.le_succ (W q))).trans_eq (Nat.one_mul _).symm))
    (fun q j hj => ((le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ (W q)))).trans_eq (Nat.one_mul _).symm)
    ⟨2 * c_out * 3 ^ d_out, fun q =>
      (hlen_aux q.1 _ q.2 fun _ => le_listMax (f := fun a => (encA a).length)).trans
        (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_succ _)))⟩
  have hpowL {x : π × List α} := Nat.pow_le_pow_right (Nat.succ_pos (W x)) (le_max_left d d_out)
  refine ⟨max d d_out, hsf.weaken
    (BigOLe.of_le fun _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ hpowL) _)
    (BigOLe.add
      (BigOLe.of_le fun _ => (hpowL.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans
        (Nat.le_add_left _ _))
      (BigOLe.of_le fun _ => (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d d_out))).trans
        (Nat.le_add_left _ _)))⟩

/-- Encoding of a list of `(keyBits, payload)` pairs for `radixPass` and `radixSortLSB`:
`encList` over `encProd encBits encα` (length-delimited bitstring key followed by payload). -/
abbrev encRadixList {α : Type} (encα : α ↪ List Bool) : List (List Bool × α) ↪ List Bool :=
  encList (encProd encBits encα)

/-- Native `MultiTapeTM` complexity of a single LSB `radixPass`. -/
theorem computableInO_radixPass {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List (List Bool × α) => radixPass q.1 q.2)
      (encProd encNat (encRadixList encα)) (encRadixList encα)
      (fun q => (encRadixList encα q.2).length +
        (q.2.length + 1) * ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d)
      (fun q => (encRadixList encα q.2).length +
        ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d) := by
  let encElem := encProd encBits encα
  have hbranch (bTarget : Bool) :=
    ComputableInOWithOutput.streamFilterWith (encP := encNat) (encA := encElem)
      (p := fun p : ℕ × (List Bool × α) => p.2.1.getD p.1 false == bTarget) <|
      have hkey : ComputableInPolyTime (fun p : ℕ × (List Bool × α) => p.2.1)
          (encProd encNat encElem) encBits := by fun_prop
      ((bitsGetDWithInput hkey (binary_min_unary' ((length encBool).comp hkey) (fst encNat encElem))
        false).beq (const bTarget)).of_enc_eq fun ⟨i, bs, _⟩ => by
          congr 2
          dsimp only [Function.comp_apply]
          by_cases hi : i < bs.length
          · rw [Nat.min_eq_right hi.le]
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bs.length ≤ i),
              Nat.min_eq_left (by omega : bs.length ≤ i)]
  obtain ⟨d0, h0⟩ := hbranch false
  obtain ⟨d1, h1⟩ := hbranch true
  refine ⟨max d0 d1, (h0.append h1 fun q => by
    rw [radixPass, encList_append]
    exact congrArg (fun l => encList encElem l ++ _)
      (List.filter_congr fun p _ => by cases p.1.getD q.1 false <;> rfl)).weaken
    (BigOLe.add_mul_pow_max _ _ _ d0 d1)
    (by simpa only [Nat.one_mul] using BigOLe.add_mul_pow_max _ (fun _ => 1) _ d0 d1)⟩

private theorem computableInO_radixStep {α : Type} (encα : α ↪ List Bool) :
    ∃ d, 2 ≤ d ∧ ComputableInOWithOutput (radixStep (α := α))
      (encProd encNat (encRadixList encα)) (encProd encNat (encRadixList encα))
      (fun q => (encRadixList encα q.2).length +
        (q.2.length + 1) * ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d)
      (fun q => (encRadixList encα q.2).length +
        ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d) := by
  obtain ⟨dp, hp⟩ := computableInO_radixPass encα
  refine ⟨max dp 2, le_max_right dp 2, ((ComputableInOWithOutput.natSucc.comp
    (ComputableInOWithOutput.fst encNat (encRadixList encα))).prod hp).weaken
    ⟨4, ?_⟩ ⟨4, ?_⟩⟩ <;> intro q
  all_goals
    dsimp only
    rw [length_encProd]
    set W := (encNat q.1).length + listMax (fun p => (encProd encBits encα p).length) q.2 + 1
    have hdp : W ^ dp ≤ W ^ max dp 2 := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dp 2)
    have h2 : ((encNat q.1).length + 1) ^ 2 ≤ W ^ max dp 2 :=
      (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dp 2))
    have : (encNat q.1).length ≤ W ^ max dp 2 := (by nlinarith : _ ≤ _ ^ 2).trans h2
  · have := Nat.mul_le_mul_left (q.2.length + 1) hdp
    have := Nat.le_mul_of_pos_left (W ^ max dp 2) (by omega : 0 < q.2.length + 1)
    omega
  · omega

/-- Native `MultiTapeTM` complexity of `b`-pass stable LSB radix sort `radixSortLSB`. -/
theorem computableInO_radixSortLSB {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {L : γ → List (List Bool × α)} {Tb Sb TL SL : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (hL : ComputableInOWithOutput L encIn (encRadixList encα) TL SL)
    {M : γ → ℕ}
    (hM : ∀ x, ∀ p ∈ L x, (encProd encBits encα p).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => radixSortLSB (b x) (L x))
      encIn (encRadixList encα)
      (fun x => (encIn x).length + Tb x + TL x + (b x + 1) *
        (((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d + 1))
      (fun x => Sb x + SL x + ((L x).length + 1) * (M x + 1) +
        ((encNat (b x)).length + M x + 1) ^ d) := by
  obtain ⟨d, hd2, hstep⟩ := computableInO_radixStep encα
  let q (x : γ) := (encNat (b x)).length + M x + 1
  let st (x : γ) (k : ℕ) := radixStep^[k] (0, L x)
  have hsq (x : γ) : ((encNat (b x)).length + 1) ^ 2 ≤ q x ^ d :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 1) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd2)
  have hM_le (x : γ) : M x + 1 ≤ q x ^ d :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (Nat.le_self_pow (by omega) _)
  have hstep_b (x : γ) (k : ℕ) (hk : k ≤ b x) :
      (encRadixList encα (st x k).2).length + ((st x k).2.length + 1) *
          ((encNat (st x k).1).length + listMax (fun p => (encProd encBits encα p).length)
            (st x k).2 + 1) ^ d ≤ 3 * (((L x).length + 1) * q x ^ d) ∧
      (encRadixList encα (st x k).2).length +
          ((encNat (st x k).1).length + listMax (fun p => (encProd encBits encα p).length)
            (st x k).2 + 1) ^ d ≤ 2 * (((L x).length + 1) * (M x + 1)) + q x ^ d ∧
      (encProd encNat (encRadixList encα) (st x k)).length ≤
        2 * (((L x).length + 1) * (M x + 1)) + 2 * q x ^ d := by
    have hperm := perm_radixStep k 0 (L x)
    have hmem : ∀ p ∈ (st x k).2, (encProd encBits encα p).length ≤ M x :=
      fun p hp => hM x p (hperm.subset hp)
    have h1 : (encNat (st x k).1).length ≤ (encNat (b x)).length := by
      rw [show (st x k).1 = k from (fst_iterate_radixStep 0 k (L x)).trans (Nat.zero_add k)]
      exact length_encNat_mono hk
    have hlen :=
      (length_encList_le (encProd encBits encα) _ hmem).trans_eq (by rw [hperm.length_eq])
    have h2 : (encRadixList encα (st x k).2).length ≤ 2 * (((L x).length + 1) * (M x + 1)) := by
      nlinarith
    have hpow :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add h1 (listMax_le hmem)) 1) d
    have := Nat.mul_le_mul_left ((L x).length + 1) (hM_le x)
    have := Nat.mul_le_mul_left ((L x).length + 1) hpow
    have : (encNat (b x)).length + 1 ≤ q x ^ d :=
      (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans (Nat.le_self_pow (by omega) _)
    rw [hperm.length_eq]
    dsimp only [q] at *
    exact ⟨by omega, by omega, by enc_len⟩
  have hit := ComputableInOWithOutput.iterate hb
    (((ComputableInOWithOutput.constZero (encIn := encIn) (encMid := encNat) (0 : ℕ)).prod
      hL).weaken (by bigO) (by bigO))
    hstep (R := fun x => 3 * (((L x).length + 1) * q x ^ d))
    (Q := fun x => 2 * (((L x).length + 1) * (M x + 1)) + q x ^ d)
    (B := fun x => 2 * (((L x).length + 1) * (M x + 1)) + 2 * q x ^ d)
    (fun x k hk => (hstep_b x k hk).1) (fun x k hk => (hstep_b x k hk).2.1)
    (fun x k hk => (hstep_b x k hk).2.2)
  refine ⟨d, (ComputableInOWithOutput.snd' hit).weaken ⟨9, fun x => ?_⟩ ⟨5, fun x => ?_⟩⟩
  · have := Nat.le_mul_of_pos_left (q x ^ d) (by omega : 0 < (L x).length + 1)
    have := Nat.mul_le_mul_left ((L x).length + 1) (hM_le x)
    have := hsq x
    have hprod := (Nat.mul_le_mul_left (b x + 1) (by omega :
      3 * (((L x).length + 1) * q x ^ d) +
        (2 * (((L x).length + 1) * (M x + 1)) + 2 * q x ^ d) +
        ((encNat (b x)).length + 1) ^ 2 ≤ 8 * (((L x).length + 1) * q x ^ d + 1))).trans_eq
      (Nat.mul_left_comm _ _ _)
    dsimp only [q] at hprod ⊢
    omega
  · have := (by nlinarith : (encNat (b x)).length ≤ ((encNat (b x)).length + 1) ^ 2).trans (hsq x)
    dsimp only [q] at this ⊢
    omega

/-- Enumerating `allMasks n` from binary `n : ℕ` runs in `O(2 ^ n * (n + 1) ^ d)` time and
space on native `MultiTapeTM`. -/
theorem computableInO_allMasks :
    ∃ d, ComputableInOWithOutput allMasks encNat (encList encBits)
      (fun n => 2 ^ n * (n + 1) ^ d) (fun n => 2 ^ n * (n + 1) ^ d) := by
  have hsnoc (b : Bool) : ComputableInPolyTime (fun bs : List Bool => bs ++ [b]) encBits encBits :=
    bitsAppend (id' (encIn := encBits)) (const [b])
  obtain ⟨d0, hm0⟩ := ComputableInOWithOutput.streamMap (hsnoc false)
  obtain ⟨d1, hm1⟩ := ComputableInOWithOutput.streamMap (hsnoc true)
  let d := max d0 d1
  let U (n : ℕ) := 2 ^ n * (n + 1) ^ (d + 2)
  have hlen_k (k : ℕ) {bs : List Bool} (hbs : bs ∈ allMasks k) : bs.length = k := by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨j, _, rfl⟩ := hbs
    exact Cslib.BitString.length_lowBits k j
  have henc_k {n k : ℕ} (hk : k ≤ n) : (encList encBits (allMasks k)).length ≤ 2 * U n :=
    (((length_encList_le encBits _ fun _ hbs => (hlen_k k hbs).le).trans_eq
      (by rw [length_allMasks])).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
        ((by omega : 2 * k + 1 ≤ 2 * (n + 1)).trans
          (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) _))))).trans_eq
      (Nat.mul_left_comm _ _ _)
  have hiter_b (n k : ℕ) (hk : k ≤ n) :
      (encList encBits (allMasks k)).length +
        ((allMasks k).length + 1) * (listMax List.length (allMasks k) + 1) ^ d ≤ 4 * U n := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    have := Nat.two_pow_pos n
    have := henc_k hk
    have := Nat.mul_le_mul (by omega : 2 ^ k + 1 ≤ 2 * 2 ^ n)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right
        (listMax_le fun _ hbs => (hlen_k k hbs).le.trans hk) 1) d).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : d ≤ d + 2)))
    rw [length_allMasks]
    dsimp only [U] at *
    nlinarith
  have hit := ComputableInOWithOutput.iterate
    (ComputableInOWithOutput.id' : ComputableInOWithOutput id encNat encNat _ _)
    (ComputableInOWithOutput.const ([[]] : List (List Bool)))
    ((hm0.append hm1 fun _ => by rw [maskStep, encList_append]).weaken
      (BigOLe.add_mul_pow_max _ _ _ d0 d1) (BigOLe.add_mul_pow_max _ _ _ d0 d1))
    (R := fun n => 4 * U n) (Q := fun n => 4 * U n) (B := fun n => 2 * U n)
    hiter_b hiter_b (fun _ _ hk => henc_k hk)
  have hT : (fun n => (encNat n).length + (encNat n).length +
      (n + 1) * (4 * U n + 2 * U n + ((encNat n).length + 1) ^ 2)) ≼
      fun n => 2 ^ n * (n + 1) ^ (d + 3) := ⟨9, fun n => by
    have hsq : ((encNat n).length + 1) ^ 2 ≤ U n :=
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (length_encNat_le_self n) 1) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : 2 ≤ d + 2))).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n))
    have hmul : (n + 1) * U n = 2 ^ n * (n + 1) ^ (d + 3) := by
      dsimp only [U]
      rw [Nat.mul_left_comm, ← pow_succ']
    nlinarith⟩
  exact ⟨d + 3, hit.weaken hT ((BigOLe.of_le fun n => by
    have := Nat.le_mul_of_pos_left (4 * U n + 2 * U n + ((encNat n).length + 1) ^ 2)
      (by omega : 0 < n + 1)
    nlinarith).trans hT)⟩

/-! ### Composable `linearPolyBox` complexity-envelope calculus -/

/-- Linear-times-polynomial complexity envelope `base + (len + 1) * (width + 1) ^ d`. -/
@[expose] def linearPolyBox (base len width d : ℕ) : ℕ :=
  base + (len + 1) * (width + 1) ^ d

/-- Monotonicity of `linearPolyBox` in all four arguments. -/
theorem linearPolyBox_mono {e₁ e₂ n₁ n₂ w₁ w₂ d₁ d₂ : ℕ}
    (he : e₁ ≤ e₂) (hn : n₁ ≤ n₂) (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) :
    linearPolyBox e₁ n₁ w₁ d₁ ≤ linearPolyBox e₂ n₂ w₂ d₂ :=
  Nat.add_le_add he (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) d₁).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))

/-- The base term lies inside `linearPolyBox`. -/
theorem BigOLe.linearPolyBox_base {ι : Type*} {e N W : ι → ℕ} {d : ℕ} :
    e ≼ fun x => linearPolyBox (e x) (N x) (W x) d :=
  BigOLe.of_le fun _ => Nat.le_add_right _ _

/-- A product `m * u ^ d₁` with `m ≼ N` and `u ≼ W` lies in `linearPolyBox e N W d₂` for
`d₁ ≤ d₂`. -/
theorem BigOLe.mul_pow_linearPolyBox {ι : Type*} {e N W m u : ι → ℕ} {d₁ d₂ : ℕ}
    (hm : m ≼ N) (hu : u ≼ W) (hd : d₁ ≤ d₂) :
    (fun x => m x * u x ^ d₁) ≼ fun x => linearPolyBox (e x) (N x) (W x) d₂ :=
  (hm.mul (hu.pow_le hd)).trans ⟨2, fun x => by
    have := Nat.one_le_pow d₂ (W x + 1) (Nat.succ_pos _)
    dsimp only [linearPolyBox]
    nlinarith⟩

/-- A power `u ^ d₁` with `u ≼ W` lies in `linearPolyBox e N W d₂` for `d₁ ≤ d₂`. -/
theorem BigOLe.pow_linearPolyBox {ι : Type*} {e N W u : ι → ℕ} {d₁ d₂ : ℕ}
    (hu : u ≼ W) (hd : d₁ ≤ d₂) :
    (fun x => u x ^ d₁) ≼ fun x => linearPolyBox (e x) (N x) (W x) d₂ := by
  simpa only [Nat.one_mul] using
    BigOLe.mul_pow_linearPolyBox (e := e) (m := fun _ => 1) (N := N) (BigOLe.const 1 N) hu hd

/-- A product `m * u` with `m ≼ N` and `u ≼ W` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.mul_linearPolyBox {ι : Type*} {e N W m u : ι → ℕ} {d : ℕ}
    (hm : m ≼ N) (hu : u ≼ W) (hd : 1 ≤ d) :
    (fun x => m x * u x) ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  simpa only [pow_one] using BigOLe.mul_pow_linearPolyBox (e := e) hm hu hd

/-- A width bound `u ≼ W` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.width_linearPolyBox {ι : Type*} {e N W u : ι → ℕ} {d : ℕ}
    (hu : u ≼ W) (hd : 1 ≤ d) :
    u ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  simpa only [pow_one] using BigOLe.pow_linearPolyBox (e := e) (N := N) hu hd

/-- Encoded length of a list whose length is `O(N + 1)` and whose elements have encoded length
`O(W + 1)` lies in `linearPolyBox e N W d` for `1 ≤ d`. -/
theorem BigOLe.encList_linearPolyBox {ι α : Type} (enc : α ↪ List Bool)
    {e N W : ι → ℕ} {L : ι → List α} {d : ℕ}
    (hl : (fun x => (L x).length) ≼ N)
    (hm : ∃ c, ∀ x, ∀ a ∈ L x, (enc a).length ≤ c * (W x + 1)) (hd : 1 ≤ d) :
    (fun x => (encList enc (L x)).length) ≼ fun x => linearPolyBox (e x) (N x) (W x) d := by
  obtain ⟨c, hc⟩ := hm
  exact (BigOLe.of_le fun x => length_encList_le enc (L x) (hc x)).trans
    (BigOLe.mul_linearPolyBox hl ⟨2 * c + 1, fun x => by nlinarith⟩ hd)

/-- A uniform linear bound on list entries yields `listMax f (L q) ≼ W`. -/
theorem BigOLe.listMax_of_mem_le {ι α : Type*} {L : ι → List α} {f : α → ℕ}
    {W : ι → ℕ} {c : ℕ} (hmem : ∀ q, ∀ a ∈ L q, f a ≤ c * (W q + 1)) :
    (fun q => listMax f (L q)) ≼ W :=
  ⟨c, fun q => listMax_le (hmem q)⟩

/-- Left-folding `max` with initial value `m` over `l` equals `max m (listMax f l)`. -/
theorem foldl_max_eq_listMax {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ) :
    l.foldl (fun acc a => max acc (f a)) m = max m (listMax f l) := by
  induction l generalizing m with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, listMax, List.map_cons, List.foldr_cons, Nat.max_assoc]

/-- Monotonicity of `linearPolyBox` in its polynomial exponent under `≼`. -/
theorem linearPolyBox_exp_le {ι : Type*} {E N W : ι → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (fun q => linearPolyBox (E q) (N q) (W q) d₁) ≼
      fun q => linearPolyBox (E q) (N q) (W q) d₂ :=
  BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd

/-- Pairing two `linearPolyBox`-bounded computations keeps their box envelope at `max d₁ d₂`. -/
theorem computableInO_prod_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {f : ι → α} {g : ι → β}
    (hf : ComputableInOWithOutput f encIn encA
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hg : ComputableInOWithOutput g encIn encB
      (fun q => linearPolyBox (ET q) (N q) (W q) d₂)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₂)) :
    ComputableInOWithOutput (fun q => (f q, g q)) encIn (encProd encA encB)
      (fun q => linearPolyBox (ET q) (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max d₁ d₂)) :=
  (hf.prod hg).weaken
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))

/-- Appending two `linearPolyBox`-bounded list computations keeps their box envelope at
`max d₁ d₂`. -/
theorem computableInO_append_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {f g : ι → List α}
    (hf : ComputableInOWithOutput f encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hg : ComputableInOWithOutput g encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) d₂)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₂)) :
    ComputableInOWithOutput (fun q => f q ++ g q) encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max d₁ d₂)) :=
  (hf.append hg fun q => by rw [encList_append]).weaken
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))
    ((linearPolyBox_exp_le (le_max_left d₁ d₂)).add (linearPolyBox_exp_le (le_max_right d₁ d₂)))

/-- Post-composing a `linearPolyBox`-bounded computation with a polynomial-time function on a
width-bounded intermediate output stays inside `linearPolyBox`. -/
theorem computableInO_comp_polyBox {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ d₂ : ℕ} {g : ι → α} {h : α → γ}
    (hg : ComputableInOWithOutput g encIn encA
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hh : ComputableInOWithOutput h encA encOut
      (fun a => ((encA a).length + 1) ^ d₂)
      (fun a => ((encA a).length + 1) ^ d₂))
    (hbound : (fun q => (encA (g q)).length + 1) ≼ W) :
    ComputableInOWithOutput (fun q => h (g q)) encIn encOut
      (fun q => linearPolyBox (ET q) (N q) (W q) (max (max d₁ d₂) 1))
      (fun q => linearPolyBox (ES q) (N q) (W q) (max (max d₁ d₂) 1)) :=
  (hh.comp hg).weaken
    ((linearPolyBox_exp_le (by omega)).add (BigOLe.pow_linearPolyBox hbound (by omega)))
    ((linearPolyBox_exp_le (by omega)).add (BigOLe.pow_linearPolyBox hbound (by omega)))

/-- Post-composing a `linearPolyBox`-bounded list producer with a streaming `List.map` stays inside
`linearPolyBox`. -/
theorem computableInO_streamMap_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {ET ES N W : ι → ℕ} {dL : ℕ} {LFn : ι → List α} {f : α → β}
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun q => linearPolyBox (ET q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hf : ComputableInPolyTime f encA encB)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ a ∈ LFn q, (encA a).length ≤ c * (W q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => (LFn q).map f) encIn (encList encB)
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨dm, hm_raw⟩ := ComputableInOWithOutput.streamMap hf
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max dL dm) 1
  have hstep (E : ι → ℕ) := (linearPolyBox_exp_le (E := E) (N := N) (W := W) (d₁ := dL) (d₂ := D)
    (by omega)).add ((BigOLe.encList_linearPolyBox (e := E) encA hL_len ⟨c, hc⟩ (by omega)).add
      (BigOLe.mul_pow_linearPolyBox (d₁ := dm) (d₂ := D) (hL_len.add (BigOLe.const 1 N))
        ((BigOLe.listMax_of_mem_le hc).add (BigOLe.const 1 W)) (by omega)))
  exact ⟨D, (hm_raw.comp hL).weaken (hstep ET) (hstep ES)⟩

/-- `radixSortLSB` on a `linearPolyBox`-bounded list whose key width `bFn` is `O(W + 1)` stays
inside `linearPolyBox`. -/
theorem computableInO_radixSortLSB_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encItem : α ↪ List Bool}
    {ET ES N W : ι → ℕ} {db dL : ℕ}
    {bFn : ι → ℕ} {LFn : ι → List (List Bool × α)}
    (hb : ComputableInOWithOutput bFn encIn encNat
      (fun q => linearPolyBox (ET q) (N q) (W q) db)
      (fun q => linearPolyBox (ES q) (N q) (W q) db))
    (hL : ComputableInOWithOutput LFn encIn (encRadixList encItem)
      (fun q => linearPolyBox (ET q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hEnc : (fun q => (encIn q).length) ≼ ET)
    (hb_le : bFn ≼ W)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ r ∈ LFn q, (encProd encBits encItem r).length ≤ c * (W q + 1)) :
    ∃ d, 1 ≤ d ∧ ComputableInOWithOutput (fun q => radixSortLSB (bFn q) (LFn q))
      encIn (encRadixList encItem)
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨cM, hcM⟩ := hL_mem
  obtain ⟨ds, hsort⟩ := computableInO_radixSortLSB hb hL (M := fun q => cM * (W q + 1)) hcM
  let D := max (max db dL) (ds + 1)
  have hD1 : 1 ≤ D := by omega
  have hL1 : (fun q => (LFn q).length + 1) ≼ N := by bigO
  have hM1 : (fun q => cM * (W q + 1) + 1) ≼ W := by bigO
  have hB1 : (fun q => bFn q + 1) ≼ W := by bigO
  have hU : (fun q => (encNat (bFn q)).length + cM * (W q + 1) + 1) ≼ W :=
    ((BigOLe.of_le fun q => length_encNat_le_self (bFn q)).trans hb_le).add hM1
  have hterm : (fun q => (bFn q + 1) *
      (((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds + 1)) ≼
      fun q => linearPolyBox (ET q) (N q) (W q) D :=
    (BigOLe.of_le fun q => by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ <| by
        rw [pow_succ']
        exact Nat.mul_le_mul (Nat.le_add_right _ _)
          (Nat.pow_le_pow_left (Nat.le_add_left _ _) ds)) _).trans
      ((BigOLe.mul_pow_linearPolyBox hL1 (hB1.add hU) (by omega)).add
        (BigOLe.width_linearPolyBox hB1 hD1))
  exact ⟨D, hD1, hsort.weaken
    ((((hEnc.trans BigOLe.linearPolyBox_base).add (linearPolyBox_exp_le (by omega))).add
      (linearPolyBox_exp_le (by omega))).add hterm)
    ((((linearPolyBox_exp_le (by omega)).add (linearPolyBox_exp_le (by omega))).add
      (BigOLe.mul_linearPolyBox hL1 hM1 hD1)).add
      (BigOLe.pow_linearPolyBox (d₁ := ds) hU (by omega)))⟩

end Turing.MultiTapeTM
