/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized streaming batch operations, range, gather, and zip on `MultiTapeTM`

Extends `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort` with:
* Parameterized streaming `List.map` (`computableInO_streamMapWith`),
* Streaming `List.range` (`computableInO_listRange`),
* Radix-sort-backed batch indexed lookup `List.map (table.getD · dflt)`
  (`computableInO_listMap_getD`), and
* Radix-sort-backed linear-times-polylog pointwise `List.zipWith` (`computableInO_listZipWith`).
-/

public section

namespace Turing.MultiTapeTM

open ComputableInPolyTime

private theorem computableInO_natSize_nat :
    ∃ d, ComputableInOWithOutput Nat.size encNat encNat
      (fun n => ((encNat n).length + 1) ^ d)
      (fun n => ((encNat n).length + 1) ^ d) := by
  have hpoly : ComputableInPolyTime Nat.size encNat encNat := by polytime
  obtain ⟨d, _, hdeg⟩ := hpoly.exists_degree
  exact ⟨d, hdeg.inO⟩

private theorem log2_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    (encNat k).length ≤ Nat.log2 (n + 1) + 2 := by
  have h1 := length_encNat_le_log2 h
  rw [Nat.log2_two_mul (Nat.succ_ne_zero n)] at h1
  exact h1

private theorem nat_size_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    Nat.size k ≤ Nat.log2 (n + 1) + 2 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using log2_two_mul_add_one_le h

private theorem mem_zipIdx_encPair_length_le {α : Type} (encA : α ↪ List Bool)
    {L : List α} {p : α × ℕ} (hp : p ∈ L.zipIdx) {n w : ℕ}
    (hn : L.length ≤ n)
    (hW : Nat.log2 (n + 1) + listMax (fun a => (encA a).length) L ≤ w) :
    (encProd encA encNat p).length ≤ 2 * w + 2 := by
  rcases p with ⟨a, i⟩
  have ha : (encA a).length ≤ listMax (fun a => (encA a).length) L :=
    le_listMax (f := fun a => (encA a).length) (List.fst_mem_of_mem_zipIdx hp)
  have hi : i < L.length := by simpa using List.snd_lt_of_mem_zipIdx hp
  have hi' := length_encNat_le_log2 (by omega : i ≤ n + 1)
  enc_len

/-- Single-pass linear-times-polylog `List.map` with a read-only parameter `s : σ`. -/
theorem computableInO_streamMapWith {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : σ × α → β) (hf : ComputableInPolyTime f (encProd encS encA) encB) :
    ∃ d, ComputableInOWithOutput (fun q : σ × List α => q.2.map fun a => f (q.1, a))
      (encProd encS (encList encA)) (encList encB)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) * ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨d, hd⟩ := computableInO_streamFlatMapWith (fun q : σ × α => [f q]) (hf.cons' (const []))
  exact ⟨d, (hd.of_enc_eq fun q => congrArg (encList encB) List.map_eq_flatMap).weaken
    (BigOLe.of_le fun _ => le_rfl) (BigOLe.of_le fun _ => le_rfl)⟩

/-! ### Streaming `List.zipIdx` and `List.range` -/

private theorem zipIdx_streamEmit {α : Type} (encA : α ↪ List Bool) (i : ℕ) (L : List α) :
    encList (encProd encA encNat) (L.zipIdx i) =
      streamEmit (fun q : ℕ × α => q.1 + 1)
        (fun q => encList (encProd encA encNat) [(q.2, q.1)]) i L := by
  induction L generalizing i with
  | nil => rfl
  | cons a t ih =>
    rw [List.zipIdx_cons, streamEmit, encList_cons, encList_cons, encList_nil, List.append_nil, ih]

/-- Single-pass linear-times-polylog `List.zipIdx` (pairing each element with its binary index). -/
private theorem computableInO_listZipIdx {α : Type} (encA : α ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (fun L : List α => L.zipIdx)
      (encList encA) (encList (encProd encA encNat))
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : ℕ × α => q.1 + 1) (encProd encNat encA) encNat :=
    binary_add' (fst encNat encA) (const 1)
  have hemit : ComputableInPolyTime (fun q : ℕ × α => [(q.2, q.1)])
      (encProd encNat encA) (encList (encProd encA encNat)) := by polytime
  let W (L : List α) := Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_const (encA := encA) (encS := encNat)
    (encB := encProd encA encNat) (0 : ℕ) hnext hemit (g := fun L : List α => L.zipIdx)
    (zipIdx_streamEmit encA 0) (lMax := W) (B := fun L => (L.length + 1) * (W L + 1)) 1
    (fun L j _ => by
      have hs : streamState 0 (fun p : ℕ × α => p.1 + 1) L j ≤ L.length + 1 := by
        simp [streamState]
      have := length_encNat_le_log2 hs
      dsimp only [W]; omega)
    (fun L j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [W]; omega)
    ⟨6, fun L => by
      have hm : ∀ p ∈ L.zipIdx, (encProd encA encNat p).length ≤ 2 * W L + 2 := fun p hp =>
        mem_zipIdx_encPair_length_le encA hp le_rfl le_rfl
      have hl := (length_encList_le (encProd encA encNat) L.zipIdx hm).trans_eq
        (by rw [List.length_zipIdx])
      nlinarith⟩
  let D := max d 1
  refine ⟨D, hsf.weaken ?_ ?_⟩
  · exact BigOLe.of_le fun L => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1))) _
  · exact ((BigOLe.linearPolyBox_base (N := List.length) (W := W) (d := D)).add
      (BigOLe.pow_linearPolyBox ⟨1, fun _ => by omega⟩ (le_max_left d 1))).add
      (BigOLe.mul_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩
        ⟨1, fun _ => by dsimp only; omega⟩ (le_max_right d 1))

private def rangeStep (q : ℕ × List ℕ) : ℕ × List ℕ :=
  (2 * q.1, q.2 ++ q.2.map (· + q.1))

private theorem iterate_rangeStep (k : ℕ) :
    rangeStep^[k] (1, [0]) = (2 ^ k, List.range (2 ^ k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rangeStep]
    refine Prod.ext (by dsimp only; ring) ?_
    dsimp only
    rw [pow_succ, Nat.mul_two, List.range_add]
    congr 1
    exact List.map_congr_left fun a _ => Nat.add_comm a (2 ^ k)

private theorem range_filter_lt_eq (n m : ℕ) (h : n ≤ m) :
    (List.range m).filter (fun i => decide (i < n)) = List.range n := by
  conv_lhs => rw [show m = n + (m - n) by omega, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.2 fun i hi => by simp [List.mem_range.1 hi]
  have h2 : ((List.range (m - n)).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.2 fun i hi => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; simp
  rw [h1, h2, List.append_nil]

/-- Compute `List.range n` in time and space `O((n + 1) * ((encNat n).length + 1) ^ d)`. -/
theorem computableInO_listRange :
    ∃ d, ComputableInOWithOutput List.range encNat (encList encNat)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d) := by
  obtain ⟨dsz, hsz⟩ := computableInO_natSize_nat
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith (encS := encNat) (encA := encNat)
    (encB := encNat) (fun q : ℕ × ℕ => q.2 + q.1) (binary_add' (snd _ _) (fst _ _))
  obtain ⟨dflt, hflt⟩ := ComputableInOWithOutput.streamFilterWith (encP := encNat) (encA := encNat)
    (p := fun q : ℕ × ℕ => decide (q.2 < q.1)) (by fun_prop)
  have hmul2_poly : ComputableInPolyTime (fun p : ℕ => 2 * p) encNat encNat := by fun_prop
  obtain ⟨dm2, _, hm2deg⟩ := hmul2_poly.exists_degree
  let encSt := encProd encNat (encList encNat)
  have h2fst := hm2deg.inO.comp (ComputableInOWithOutput.fst encNat (encList encNat))
  have happ := (ComputableInOWithOutput.snd encNat (encList encNat)).append hmap fun _ => by
    rw [encList_append]
  let d1 := max (max dmap dm2) 2
  have hstep : ComputableInOWithOutput rangeStep encSt encSt
      (fun q => (encSt q).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d1)
      (fun q => (encSt q).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d1) := by
    refine (h2fst.prod happ).weaken ⟨6, fun q => ?_⟩ ⟨6, fun q => ?_⟩ <;>
    · dsimp only [encSt, d1]
      set W := (encNat q.1).length + listMax (fun a => (encNat a).length) q.2
      have hpdm : (W + 1) ^ dmap ≤ (W + 1) ^ max (max dmap dm2) 2 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (le_max_left _ _))
      have hpm2 : ((encNat q.1).length + 1) ^ dm2 ≤ (W + 1) ^ max (max dmap dm2) 2 :=
        (Nat.pow_le_pow_left (by omega) dm2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (le_max_left _ _)))
      have hmul_dm := Nat.mul_le_mul_left (q.2.length + 1) hpdm
      have hmul_m2 := hpm2.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
      omega
  have hmax_range (k : ℕ) : listMax (fun a => (encNat a).length) (List.range (2 ^ k)) ≤ k + 1 :=
    listMax_le fun a ha => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le.mpr (List.mem_range.1 ha)).trans (Nat.le_succ k)
  have henc_pow (k : ℕ) : (encNat (2 ^ k)).length ≤ k + 1 := by
    rw [length_encNat_eq_size, Nat.size_le, pow_succ]
    have := Nat.two_pow_pos k; omega
  have henc_st (k : ℕ) : (encSt (2 ^ k, List.range (2 ^ k))).length ≤
      2 * (k + 1) + 2 ^ k * (2 * (k + 1) + 1) + 1 := by
    have h1 := henc_pow k
    have h2 := (length_encList_le encNat (List.range (2 ^ k)) (b := k + 1) fun a ha =>
      (le_listMax (f := fun a => (encNat a).length) ha).trans (hmax_range k)).trans_eq
      (by rw [List.length_range])
    enc_len [encSt]
  let Bnd (n : ℕ) := 2 * ((encNat n).length + 1) +
    (2 * n + 1) * (2 * ((encNat n).length + 1) + 1) + 1
  let Rnd (n : ℕ) := (2 * n + 2) * (2 * (encNat n).length + 4) ^ d1 + Bnd n
  have hBnd (n k : ℕ) (hk : k ≤ Nat.size n) : (encSt (rangeStep^[k] (1, [0]))).length ≤ Bnd n := by
    rw [iterate_rangeStep]
    have hsz_eq : Nat.size n = (encNat n).length := (length_encNat_eq_size n).symm
    have h2k : 2 ^ k ≤ 2 * n + 1 :=
      (Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le n)
    have hst := henc_st k
    have hmul := Nat.mul_le_mul h2k (by omega : 2 * (k + 1) + 1 ≤ 2 * ((encNat n).length + 1) + 1)
    dsimp only [Bnd]; omega
  have hRnd (n k : ℕ) (hk : k ≤ Nat.size n) :
      (encSt (rangeStep^[k] (1, [0]))).length +
        ((rangeStep^[k] (1, [0])).2.length + 1) *
          ((encNat (rangeStep^[k] (1, [0])).1).length +
            listMax (fun a => (encNat a).length) (rangeStep^[k] (1, [0])).2 + 1) ^ d1 ≤ Rnd n := by
    have hb := hBnd n k hk
    rw [iterate_rangeStep] at hb ⊢
    have hsz_eq : Nat.size n = (encNat n).length := (length_encNat_eq_size n).symm
    have h2k : 2 ^ k ≤ 2 * n + 1 :=
      (Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le n)
    have hlen_k := (henc_pow k).trans (by omega : k + 1 ≤ (encNat n).length + 1)
    have hmk := (hmax_range k).trans (by omega : k + 1 ≤ (encNat n).length + 1)
    have hmul := Nat.mul_le_mul (by rw [List.length_range]; omega :
      (List.range (2 ^ k)).length + 1 ≤ 2 * n + 2)
      (Nat.pow_le_pow_left
        (by omega : (encNat (2 ^ k)).length +
          listMax (fun a => (encNat a).length) (List.range (2 ^ k)) + 1 ≤
          2 * (encNat n).length + 4) d1)
    dsimp only [Rnd]; omega
  have hit :=
    ComputableInOWithOutput.iterate hsz (ComputableInOWithOutput.const ((1 : ℕ), [(0 : ℕ)])) hstep
    (R := Rnd) (Q := Rnd) (B := Bnd) hRnd hRnd hBnd
  have hcomp := hflt.comp (ComputableInOWithOutput.id'.prod (ComputableInOWithOutput.snd' hit))
  have heq : ∀ n : ℕ,
      ((rangeStep^[Nat.size n] (1, [0])).2).filter (fun i => decide (i < n)) = List.range n :=
    fun n => by
      rw [iterate_rangeStep]
      exact range_filter_lt_eq n (2 ^ Nat.size n) (Nat.lt_size_self n).le
  let D := max (max d1 dflt) dsz + 3
  let Tgt (n : ℕ) := (n + 1) * ((encNat n).length + 1) ^ D
  have hpow_le (e E : ℕ) (he : e ≤ E) (u : ℕ → ℕ) (hu : u ≼ fun n => (encNat n).length)
      (m : ℕ → ℕ) (hm : m ≼ id) :
      (fun n => m n * u n ^ e) ≼ fun n => (n + 1) * ((encNat n).length + 1) ^ E := by
    simpa only [linearPolyBox, Nat.zero_add, id_eq] using
      BigOLe.mul_pow_linearPolyBox (e := fun _ => 0) (N := id) (W := fun n => (encNat n).length)
        hm hu he
  have hBnd_le : Bnd ≼ fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1) := by
    have h1 : (fun n => 2 * ((encNat n).length + 1)) ≼
        fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1) :=
      BigOLe.of_le_linear 2 0 fun n =>
        (Nat.mul_le_mul_left 2 ((Nat.le_self_pow (by dsimp only [D]; omega) _).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))).trans (Nat.le_add_right _ _)
    have h2 : (fun n => (2 * n + 1) * (2 * ((encNat n).length + 1) + 1)) ≼
        fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1) := by
      simpa only [pow_one] using hpow_le 1 (D - 1) (by dsimp only [D]; omega) _
        ⟨3, fun _ => by dsimp only; omega⟩ _ ⟨2, fun _ => by dsimp only [id_eq]; omega⟩
    exact (h1.add h2).add (BigOLe.const 1 _)
  have hRnd_le : Rnd ≼ fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1) :=
    (hpow_le d1 (D - 1) (by dsimp only [D]; omega) _ ⟨4, fun _ => by dsimp only; omega⟩ _
      ⟨2, fun _ => by dsimp only [id_eq]; omega⟩).add hBnd_le
  have hsz_sq : (fun n => ((encNat (Nat.size n)).length + 1) ^ 2) ≼
      fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1) := by
    simpa only [Nat.one_mul] using hpow_le 2 (D - 1) (by dsimp only [D]; omega) _
      ⟨1, fun n => by
        dsimp only
        rw [length_encNat_eq_size, length_encNat_eq_size]
        have := Nat.size_le_self (Nat.size n)
        omega⟩ (fun _ => 1) (BigOLe.const 1 id)
  have hiter_mul : (fun n => (Nat.size n + 1) * (Rnd n + Bnd n +
      ((encNat (Nat.size n)).length + 1) ^ 2)) ≼ Tgt := by
    have hinner := (hRnd_le.add hBnd_le).add hsz_sq
    obtain ⟨c, hc⟩ := hinner
    refine ⟨2 * c, fun n => ?_⟩
    dsimp only
    have hpos : 1 ≤ (n + 1) * ((encNat n).length + 1) ^ (D - 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hsz_eq : Nat.size n = (encNat n).length := (length_encNat_eq_size n).symm
    have hpow_D : ((encNat n).length + 1) * ((encNat n).length + 1) ^ (D - 1) =
        ((encNat n).length + 1) ^ D := by
      rw [← pow_succ', Nat.sub_add_cancel (by dsimp only [D]; omega)]
    calc _ = ((encNat n).length + 1) * (Rnd n + Bnd n +
            ((encNat (Nat.size n)).length + 1) ^ 2) := by rw [hsz_eq]
      _ ≤ ((encNat n).length + 1) * (2 * c * ((n + 1) * ((encNat n).length + 1) ^ (D - 1))) :=
            Nat.mul_le_mul_left _ ((hc n).trans (by nlinarith))
      _ = 2 * c * ((n + 1) * (((encNat n).length + 1) *
            ((encNat n).length + 1) ^ (D - 1))) := by ring
      _ = 2 * c * Tgt n := by rw [hpow_D]
      _ ≤ 2 * c * (Tgt n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hsz_in : (fun n => ((encNat n).length + 1) ^ dsz) ≼ Tgt := by
    simpa only [Nat.one_mul] using
      hpow_le dsz D (by dsimp only [D]; omega) (fun n => (encNat n).length + 1)
        ⟨1, fun _ => by dsimp only; omega⟩ (fun _ => 1) (BigOLe.const 1 id)
  have henc_n : (fun n => (encNat n).length) ≼ Tgt :=
    BigOLe.of_le fun n =>
      ((Nat.le_succ _).trans (Nat.le_self_pow (by dsimp only [D]; omega) _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hlen_range :
      (fun n => (encList encNat (rangeStep^[Nat.size n] (1, [0])).2).length) ≼ Tgt := by
    refine (BigOLe.of_le fun n => ?_).trans
      (hBnd_le.trans_le fun n => Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)))
    have := hBnd n (Nat.size n) le_rfl
    enc_len [encSt] at this
  have hflt_w : (fun n => (encNat n).length +
      listMax (fun a => (encNat a).length) (rangeStep^[Nat.size n] (1, [0])).2 + 1) ≼
      fun n => (encNat n).length :=
    ⟨3, fun n => by
      dsimp only
      rw [iterate_rangeStep]; dsimp only
      have h1 := hmax_range (Nat.size n)
      have hsz_eq : Nat.size n = (encNat n).length := (length_encNat_eq_size n).symm
      omega⟩
  have hflt_len : (fun n => (rangeStep^[Nat.size n] (1, [0])).2.length + 1) ≼ id :=
    ⟨2, fun n => by
      dsimp only [id_eq]
      rw [iterate_rangeStep, List.length_range]
      have := Nat.two_pow_size_le n; omega⟩
  have hflt_time := hpow_le dflt D (by dsimp only [D]; omega) _ hflt_w _ hflt_len
  have hflt_space : (fun n => ((encNat n).length +
      listMax (fun a => (encNat a).length) (rangeStep^[Nat.size n] (1, [0])).2 + 1) ^ dflt) ≼
      Tgt := by
    simpa only [Nat.one_mul] using
      hpow_le dflt D (by dsimp only [D]; omega) _ hflt_w (fun _ => 1) (BigOLe.const 1 id)
  have hup : (fun n => (n + 1) * ((encNat n).length + 1) ^ (D - 1)) ≼ Tgt :=
    BigOLe.of_le fun _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega))
  refine ⟨D, (hcomp.of_enc_eq fun n => congrArg (encList encNat) (heq n).symm).weaken ?_ ?_⟩
  · exact (henc_n.add (((hsz_in.add henc_n).add hiter_mul))).add (hlen_range.add hflt_time)
  · have hsz_len : (fun n => (encNat (Nat.size n)).length) ≼ Tgt :=
      (BigOLe.of_le fun n => by
        rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_self _).trans henc_n
    exact (henc_n.add ((((hsz_in.add henc_n).add (hRnd_le.trans hup)).add
      (hBnd_le.trans hup)).add hsz_len)).add (hlen_range.add hflt_space)

/-! ### Radix-sort-backed batch indexed lookup (`List.map (table.getD · dflt)`) -/

private def gatherScan {β : Type*} : β → List (List Bool × (β ⊕ ℕ)) → List (List Bool × β)
  | _, [] => []
  | _, (_, .inl v) :: rest => gatherScan v rest
  | cur, (_, .inr q) :: rest => (Nat.bits q, cur) :: gatherScan cur rest

private theorem gatherScan_inl_inr_append {β : Type*} (cur v : β) (k : List Bool)
    (qs : List (List Bool × ℕ)) (rest : List (List Bool × (β ⊕ ℕ))) :
    gatherScan cur (((k, Sum.inl v) :: qs.map fun p => (p.1, Sum.inr p.2)) ++ rest) =
      qs.map (fun p => (Nat.bits p.2, v)) ++ gatherScan v rest := by
  rw [List.cons_append, gatherScan]
  induction qs with
  | nil => simp
  | cons _ _ ih => simp [gatherScan, ih]

private theorem gatherScan_streamEmit {β : Type} (encB : β ↪ List Bool)
    (cur : β) (L : List (List Bool × (β ⊕ ℕ))) :
    encList (encProd encBits encB) (gatherScan cur L) =
      streamEmit
        (fun p : β × (List Bool × (β ⊕ ℕ)) => p.2.2.elim id fun _ => p.1)
        (fun p => encList (encProd encBits encB)
          (p.2.2.elim (fun _ => []) fun q => [(Nat.bits q, p.1)]))
        cur L := by
  induction L generalizing cur with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨k, v | q⟩
    · simp [gatherScan, streamEmit, encList_nil, ih]
    · simp [gatherScan, streamEmit, encList_cons, encList_nil, ih]

private theorem gatherScan_bounds {β : Type*} (cur : β) (L : List (List Bool × (β ⊕ ℕ))) :
    (gatherScan cur L).length ≤ L.length ∧
      ∀ r ∈ gatherScan cur L,
        (∃ k q, (k, Sum.inr q) ∈ L ∧ r.1 = Nat.bits q) ∧
        (r.2 = cur ∨ ∃ k, (k, Sum.inl r.2) ∈ L) := by
  induction L generalizing cur with
  | nil => simp [gatherScan]
  | cons a t ih =>
    rcases a with ⟨k, v | q⟩
    · obtain ⟨hl, hm⟩ := ih v
      refine ⟨by simp only [gatherScan, List.length_cons]; omega, ?_⟩
      intro r hr
      obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
      refine ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩, ?_⟩
      rcases hv with rfl | ⟨k'', hmem''⟩
      · exact Or.inr ⟨k, List.mem_cons_self ..⟩
      · exact Or.inr ⟨k'', List.mem_cons_of_mem _ hmem''⟩
    · obtain ⟨hl, hm⟩ := ih cur
      refine ⟨by simpa only [gatherScan, List.length_cons] using Nat.succ_le_succ hl, ?_⟩
      intro r hr
      simp only [gatherScan, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨⟨k, q, List.mem_cons_self .., rfl⟩, Or.inl rfl⟩
      · obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
        exact ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩,
          hv.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩⟩

private theorem getD_min_length {β : Type*} (table : List β) (idx : ℕ) (dflt : β) :
    table.getD (min idx table.length) dflt = table.getD idx dflt := by
  by_cases h : idx < table.length
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]

private def gatherImpl {β : Type*} (dflt : β) (table : List β) (queries : List ℕ) : List β :=
  let tableItems : List (List Bool × (β ⊕ ℕ)) :=
    (table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
      [(Nat.bits (2 * table.length), Sum.inl dflt)]
  let queryItems : List (List Bool × (β ⊕ ℕ)) :=
    queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  let sorted := radixSortLSB (Nat.size (2 * table.length + 1)) (tableItems ++ queryItems)
  let matched := gatherScan dflt sorted
  (radixSortLSB (Nat.size queries.length) matched).map Prod.snd

private theorem gatherImpl_eq {β : Type*} (dflt : β) (table : List β) (queries : List ℕ) :
    gatherImpl dflt table queries = queries.map fun idx => table.getD idx dflt := by
  let bKey := Nat.size (2 * table.length + 1)
  have hb_pos : 0 < bKey := Nat.size_pos.mpr (by omega)
  have hlt_b : 2 * table.length + 1 < 2 ^ bKey := Nat.lt_size_self _
  have h2b : 2 ^ bKey = 2 * 2 ^ (bKey - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb_pos, pow_succ, Nat.mul_comm]
  let tableItems : List (List Bool × (β ⊕ ℕ)) :=
    (table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
      [(Nat.bits (2 * table.length), Sum.inl dflt)]
  let queryItems : List (List Bool × (β ⊕ ℕ)) :=
    queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  have htab_eq : tableItems = (List.range (table.length + 1)).map fun t =>
      (Nat.bits (2 * t), Sum.inl (table.getD t dflt)) := by
    refine List.ext_getElem (by simp [tableItems]) fun t ht1 ht2 => ?_
    have ht : t < table.length + 1 := by simpa using ht2
    by_cases hlt : t < table.length
    · dsimp only [tableItems]
      rw [List.getElem_append_left (by simpa : t < _)]
      simp [List.getElem_zipIdx, hlt]
    · have hteq : t = table.length := by omega
      subst hteq
      dsimp only [tableItems]
      rw [List.getElem_append_right (by simp)]
      simp [List.getD_eq_getElem?_getD]
  have hsorted : radixSortLSB bKey (tableItems ++ queryItems) =
      (List.range (2 ^ (bKey - 1))).flatMap fun t =>
        (if t ≤ table.length then [(Nat.bits (2 * t), Sum.inl (table.getD t dflt))] else []) ++
          (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2) := by
    rw [radixSortLSB_interleaved_even_odd bKey tableItems queryItems
      (fun p => evalBits bKey p.1 / 2) (fun p => evalBits bKey p.1 / 2)]
    · refine List.flatMap_congr fun t _ => congrArg₂ (· ++ ·) ?_ ?_
      · rw [htab_eq, List.filter_map]
        have hcongr : (List.range (table.length + 1)).filter
            ((fun p : List Bool × (β ⊕ ℕ) => evalBits bKey p.1 / 2 == t) ∘
              fun s => (Nat.bits (2 * s), Sum.inl (table.getD s dflt))) =
            (List.range (table.length + 1)).filter (· == t) :=
          List.filter_congr fun s hs => by
            have hs' := List.mem_range.mp hs
            simp [evalBits_bits bKey (2 * s) (by omega)]
        rw [hcongr, List.filter_beq, List.count_range]
        split_ifs with hlt hle <;> first | omega | rfl
      · dsimp only [queryItems]
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun p _ => ?_
        have hle : 2 * min p.1 table.length + 1 < 2 ^ bKey := by
          have := Nat.min_le_right p.1 table.length; omega
        simp only [Function.comp_apply, evalBits_bits bKey _ hle]
        have hdiv : (2 * min p.1 table.length + 1) / 2 = min p.1 table.length := by omega
        rw [hdiv]
    · intro p hp
      rw [htab_eq] at hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      have hs' := List.mem_range.mp hs
      rw [evalBits_bits bKey (2 * s) (by omega)]; omega
    · intro p hp
      obtain ⟨⟨idx, q⟩, _, rfl⟩ := List.mem_map.mp hp
      have hle : 2 * min idx table.length + 1 < 2 ^ bKey := by
        have := Nat.min_le_right idx table.length; omega
      rw [evalBits_bits bKey _ hle]; omega
  have hmatched : gatherScan dflt (radixSortLSB bKey (tableItems ++ queryItems)) =
      (List.range (table.length + 1)).flatMap fun t =>
        (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
          (Nat.bits p.2, table.getD t dflt) := by
    rw [hsorted]
    have hsplit : List.range (2 ^ (bKey - 1)) =
        List.range (table.length + 1) ++
          (List.range (2 ^ (bKey - 1) - (table.length + 1))).map (table.length + 1 + ·) := by
      conv_lhs => rw [show 2 ^ (bKey - 1) = (table.length + 1) +
        (2 ^ (bKey - 1) - (table.length + 1)) by omega, List.range_add]
    have hhi_nil : ((List.range (2 ^ (bKey - 1) - (table.length + 1))).map
        (table.length + 1 + ·)).flatMap (fun t =>
          (if t ≤ table.length then [(Nat.bits (2 * t), Sum.inl (table.getD t dflt))] else []) ++
            (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
              (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun t ht => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
        rw [ite_eq_right (by omega), List.nil_append, List.map_eq_nil_iff]
        exact List.filter_eq_nil_iff.mpr fun p _ => by
          have := Nat.min_le_right p.1 table.length; simp; omega
    rw [hsplit, List.flatMap_append, hhi_nil, List.append_nil]
    have hscan : ∀ (cur : β) (ts : List ℕ), (∀ t ∈ ts, t ≤ table.length) →
        gatherScan cur (ts.flatMap fun t =>
          (if t ≤ table.length then [(Nat.bits (2 * t), Sum.inl (table.getD t dflt))] else []) ++
            (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
              (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)) =
        ts.flatMap fun t =>
          (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits p.2, table.getD t dflt) := by
      intro cur ts hts
      induction ts generalizing cur with
      | nil => simp [gatherScan]
      | cons t rest ih =>
        have ht_le := hts t (List.mem_cons_self ..)
        rw [List.flatMap_cons, List.flatMap_cons, ite_eq_left ht_le, List.singleton_append]
        have hstep := gatherScan_inl_inr_append cur (table.getD t dflt) (Nat.bits (2 * t))
          ((queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits (2 * min p.1 table.length + 1), p.2))
          (rest.flatMap fun u =>
            (if u ≤ table.length then [(Nat.bits (2 * u), Sum.inl (table.getD u dflt))] else []) ++
              (queries.zipIdx.filter fun p => min p.1 table.length == u).map fun p =>
                (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2))
        simp only [List.map_map, Function.comp_def, List.cons_append] at hstep
        exact hstep.trans (congrArg (_ ++ ·)
          (ih (table.getD t dflt) fun u hu => hts u (List.mem_cons_of_mem _ hu)))
    exact hscan dflt _ fun t ht => by have := List.mem_range.mp ht; omega
  unfold gatherImpl
  change (radixSortLSB (Nat.size queries.length)
      (gatherScan dflt (radixSortLSB bKey (tableItems ++ queryItems)))).map Prod.snd = _
  rw [hmatched, radixSortLSB_reassemble_zipIdx queries (fun idx => min idx table.length)
    (fun t => table.getD t dflt) (table.length + 1) (Nat.size queries.length)
    (fun idx _ => by have := Nat.min_le_right idx table.length; omega) (Nat.lt_size_self _).le]
  exact List.map_congr_left fun idx _ => getD_min_length table idx dflt

private theorem streamState_length_le {σ ι : Type} (encS : σ ↪ List Bool) (encI : ι ↪ List Bool)
    {next : σ × ι → σ}
    (hstep : ∀ s a, (encS (next (s, a))).length ≤ max (encS s).length (encI a).length)
    (st : σ) (L : List ι) (j : ℕ) :
    (encS (streamState st next L j)).length ≤
      (encS st).length + listMax (fun p => (encI p).length) L := by
  have hrec : ∀ (l : List ι) (s : σ),
      (encS (l.foldl (fun a b => next (a, b)) s)).length ≤
        max (encS s).length (listMax (fun p => (encI p).length) l) := by
    intro l s
    induction l generalizing s with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons]
      have h1 := ih (next (s, a))
      have h2 := hstep s a
      have hmax_a := le_listMax (f := fun p => (encI p).length)
        (List.mem_cons_self (a := a) (l := t))
      have hmax_t : listMax (fun p => (encI p).length) t ≤
          listMax (fun p => (encI p).length) (a :: t) :=
        listMax_le fun p hp => le_listMax (f := fun p => (encI p).length)
          (List.mem_cons_of_mem _ hp)
      omega
  have hmt : listMax (fun p => (encI p).length) (L.take j) ≤
      listMax (fun p => (encI p).length) L :=
    listMax_le fun p hp => le_listMax (f := fun p => (encI p).length) (List.mem_of_mem_take hp)
  exact (hrec (L.take j) st).trans (by omega)

private theorem computableInO_gatherScan {β : Type} (encB : β ↪ List Bool) :
    ∃ dg, ComputableInOWithOutput (fun p : β × List (List Bool × (β ⊕ ℕ)) => gatherScan p.1 p.2)
      (encProd encB (encList (encProd encBits (encSum encB encNat))))
      (encList (encProd encBits encB))
      (fun p => (encProd encB (encList (encProd encBits (encSum encB encNat))) p).length +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg)
      (fun p => ((encB p.1).length +
          listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1)) := by
  let encVal := encSum encB encNat
  let encItem := encProd encBits encVal
  let encPairOut := encProd encBits encB
  let gNext : β × (List Bool × (β ⊕ ℕ)) → β := fun p => p.2.2.elim id fun _ => p.1
  let gEmit : β × (List Bool × (β ⊕ ℕ)) → List (List Bool × β) :=
    fun p => p.2.2.elim (fun _ => []) fun q => [(Nat.bits q, p.1)]
  have hgNext : ComputableInPolyTime gNext (encProd encB encItem) encB := by
    polytime [gNext]
  have hgEmit : ComputableInPolyTime gEmit (encProd encB encItem) (encList encPairOut) := by
    polytime [gEmit]
  have hgState_le := streamState_length_le encB encItem (next := gNext) fun s a => by
    rcases a with ⟨k, v | q⟩
    · simp only [gNext, Sum.elim_inl, id_eq]
      enc_len [encItem, encVal]
    · simp only [gNext, Sum.elim_inr]
      omega
  let lMaxG : β × List (List Bool × (β ⊕ ℕ)) → ℕ :=
    fun p => (encB p.1).length + listMax (fun r => (encItem r).length) p.2
  exact ComputableInOWithOutput.streamFold (encA := encItem) (encS := encB)
    (encB := encPairOut) Prod.fst Prod.snd (fun _ => rfl) hgNext hgEmit
    (g := fun p : β × List (List Bool × (β ⊕ ℕ)) => gatherScan p.1 p.2)
    (fun p => gatherScan_streamEmit encB p.1 p.2)
    (lMax := lMaxG)
    (B := fun p => (p.2.length + 1) * (lMaxG p + 1)) 1
    (fun p j _ => (hgState_le p.1 p.2 j).trans (by dsimp only [lMaxG]; omega))
    (fun p j hj => (le_listMax (f := fun r => (encItem r).length) (List.getElem_mem hj)).trans
      (by dsimp only [lMaxG]; omega))
    ⟨7, fun p => by
      obtain ⟨hl, hm⟩ := gatherScan_bounds p.1 p.2
      have hmem : ∀ r ∈ gatherScan p.1 p.2, (encPairOut r).length ≤ 3 * lMaxG p + 1 :=
        fun r hr => by
        obtain ⟨⟨k, q, hq_mem, hk⟩, hv⟩ := hm r hr
        have hq_le : (Nat.bits q).length ≤ listMax (fun r => (encItem r).length) p.2 := by
          have h1 := le_listMax (f := fun r => (encItem r).length) hq_mem
          enc_len [encItem, encVal, encNat_apply] at h1 ⊢
        have hv_le : (encB r.2).length ≤ lMaxG p := by
          rcases hv with heq | ⟨k', hmem'⟩
          · exact heq ▸ Nat.le_add_right _ _
          · have h1 := le_listMax (f := fun r => (encItem r).length) hmem'
            enc_len [encItem, encVal, lMaxG] at h1 ⊢
        enc_len [encPairOut, hk, lMaxG] at hv_le ⊢
      have hlen := length_encList_le encPairOut (gatherScan p.1 p.2) hmem
      nlinarith⟩

/-- Default value and source table for the radix-sort-backed batch gather. -/
private structure GatherTable (β : Type) where
  /-- Fallback value returned for out-of-range indices. -/
  dflt : β
  /-- Source table indexed by the query list. -/
  table : List β

private enc_structure encGatherTable (β : Type) (encB : β ↪ List Bool) : GatherTable β where
  dflt : encB,
  table : (encList encB)

/-- Full input `(src, queries)` to the radix-sort-backed batch gather. -/
private structure GatherInput (β : Type) where
  /-- Default value and source table. -/
  src : GatherTable β
  /-- Queried indices into `src.table`. -/
  queries : List ℕ

private enc_structure encGatherInput (β : Type) (encB : β ↪ List Bool) : GatherInput β where
  src : (encGatherTable β encB),
  queries : (encList encNat)

private abbrev gatherBox {β : Type} (encB : β ↪ List Bool) (d : ℕ) (q : GatherInput β) : ℕ :=
  linearPolyBox
    (encGatherInput β encB q).length
    (q.src.table.length + q.queries.length)
    (Nat.log2 (q.src.table.length + q.queries.length + 1) + (encB q.src.dflt).length +
      listMax (fun b => (encB b).length) q.src.table +
      listMax (fun i => (encNat i).length) q.queries)
    d

private def gatherTagged {β : Type} (q : GatherInput β) : List (List Bool × (β ⊕ ℕ)) :=
  ((q.src.table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
    [(Nat.bits (2 * q.src.table.length), Sum.inl q.src.dflt)]) ++
    (q.queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 q.src.table.length + 1), Sum.inr p.2))

private theorem gatherTagged_len {β : Type} (q : GatherInput β) :
    (gatherTagged q).length = q.src.table.length + q.queries.length + 1 := by
  simp [gatherTagged]
  omega

private theorem length_encTagged_le {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {k n w c : ℕ} {v : α ⊕ β} (hk : k ≤ 2 * (n + 1)) (hn : Nat.log2 (n + 1) ≤ w)
    (hv : v.elim (fun a => (encA a).length) (fun b => (encB b).length) ≤ w + c) :
    (encProd encBits (encSum encA encB) (Nat.bits k, v)).length ≤ 3 * w + c + 6 := by
  have hbits : (Nat.bits k).length ≤ w + 2 := by
    simpa only [encNat_apply] using (log2_two_mul_add_one_le hk).trans (by omega)
  cases v <;> enc_len [Sum.elim] at hv ⊢

private theorem gatherTagged_mem_len {β : Type} (encB : β ↪ List Bool)
    (q : GatherInput β) {p : List Bool × (β ⊕ ℕ)} (hp : p ∈ gatherTagged q) :
    (encProd encBits (encSum encB encNat) p).length ≤
      3 * (Nat.log2 (q.src.table.length + q.queries.length + 1) + (encB q.src.dflt).length +
        listMax (fun b => (encB b).length) q.src.table +
        listMax (fun i => (encNat i).length) q.queries) + 8 := by
  set n := q.src.table.length + q.queries.length
  set w := Nat.log2 (n + 1) + (encB q.src.dflt).length +
    listMax (fun b => (encB b).length) q.src.table + listMax (fun i => (encNat i).length) q.queries
  have hlog : Nat.log2 (n + 1) ≤ w := by omega
  dsimp only [gatherTagged] at hp
  rcases List.mem_append.mp hp with ht | hq
  · rw [List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨⟨b, t⟩, ht', rfl⟩ | rfl
    · have ht_lt : t < q.src.table.length := by simpa using List.snd_lt_of_mem_zipIdx ht'
      have hb := le_listMax (f := fun b => (encB b).length) (List.fst_mem_of_mem_zipIdx ht')
      exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 0) (by omega) hlog
        (by dsimp only [Sum.elim] at hb ⊢; omega)).trans (by omega)
    · exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 0) (by omega) hlog
        (by dsimp only [Sum.elim]; omega)).trans (by omega)
  · obtain ⟨⟨idx, i⟩, hi, rfl⟩ := List.mem_map.mp hq
    have hi_lt : i < q.queries.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    have hm := Nat.min_le_right idx q.src.table.length
    have hi' := length_encNat_le_log2 (by omega : i ≤ n + 1)
    exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 1) (by omega) hlog
      (by dsimp only [Sum.elim]; omega)).trans (by omega)

private theorem gatherBox_dflt {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.src.dflt) (encGatherInput β encB) encB
      (gatherBox encB 1) (gatherBox encB 1) :=
  ((encGatherTable_dflt_inO β encB).comp (encGatherInput_src_inO β encB)).weaken
    ⟨2, fun q => by
      enc_len [gatherBox, linearPolyBox, encGatherInput_apply, encGatherInputFields,
        encGatherTable_apply, encGatherTableFields]⟩
    ⟨2, fun q => by
      enc_len [gatherBox, linearPolyBox, encGatherInput_apply, encGatherInputFields,
        encGatherTable_apply, encGatherTableFields]⟩

private theorem gatherBox_table {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.src.table) (encGatherInput β encB)
      (encList encB)
      (gatherBox encB 1) (gatherBox encB 1) :=
  ((encGatherTable_table_inO β encB).comp (encGatherInput_src_inO β encB)).weaken
    ⟨2, fun q => by
      enc_len [gatherBox, linearPolyBox, encGatherInput_apply, encGatherInputFields,
        encGatherTable_apply, encGatherTableFields]⟩
    ⟨2, fun q => by
      enc_len [gatherBox, linearPolyBox, encGatherInput_apply, encGatherInputFields,
        encGatherTable_apply, encGatherTableFields]⟩

private theorem gatherBox_queries {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.queries) (encGatherInput β encB)
      (encList encNat)
      (gatherBox encB 1) (gatherBox encB 1) :=
  (encGatherInput_queries_inO β encB).weaken
    ⟨2, fun _ => by dsimp only [gatherBox, linearPolyBox]; omega⟩
    ⟨2, fun _ => by dsimp only [gatherBox, linearPolyBox]; omega⟩

private theorem computableInO_comp_listBox {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {N W : ι → ℕ} {d : ℕ} {proj : ι → List α} {f : List α → γ}
    (hproj : ComputableInOWithOutput proj encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1))
    (hf : ComputableInOWithOutput f (encList encA) encOut
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d))
    (henc : ∀ q, (encList encA (proj q)).length ≤ (encIn q).length)
    (hlen : ∀ q, (proj q).length ≤ N q)
    (hW : ∀ q, Nat.log2 (N q + 1) + listMax (fun a => (encA a).length) (proj q) ≤ W q) :
    ComputableInOWithOutput (fun q => f (proj q)) encIn encOut
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1)) := by
  have hstep : (fun q => linearPolyBox (encIn q).length (N q) (W q) 1 +
      ((encList encA (proj q)).length + ((proj q).length + 1) *
        (Nat.log2 ((proj q).length + 1) + listMax (fun a => (encA a).length) (proj q) + 1) ^ d)) ≼
      fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1) :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_right d 1)).add
      (((BigOLe.of_le henc).trans BigOLe.linearPolyBox_base).add
        (BigOLe.mul_pow_linearPolyBox
          ⟨1, fun q => by dsimp only; have := hlen q; omega⟩
          ⟨1, fun q => by
            dsimp only
            have := log2_mono (by have := hlen q; omega : (proj q).length + 1 ≤ N q + 1)
            have := hW q; omega⟩
          (le_max_left d 1)))
  exact (hf.comp hproj).weaken hstep hstep

private theorem computableInO_gatherTagged {β : Type} (encB : β ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (gatherTagged (β := β)) (encGatherInput β encB)
      (encList (encProd encBits (encSum encB encNat)))
      (gatherBox encB d) (gatherBox encB d) := by
  let encIn := encGatherInput β encB
  let encItem := encProd encBits (encSum encB encNat)
  let W (q : GatherInput β) :=
    Nat.log2 (q.src.table.length + q.queries.length + 1) + (encB q.src.dflt).length +
      listMax (fun b => (encB b).length) q.src.table +
      listMax (fun i => (encNat i).length) q.queries
  have htlen : ComputableInOWithOutput (fun q : GatherInput β => q.src.table.length) encIn encNat
      (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (gatherBox_table encB)
  obtain ⟨dzt, hzt_raw⟩ := computableInO_listZipIdx encB
  obtain ⟨dzq, hzq_raw⟩ := computableInO_listZipIdx encNat
  have hzt := computableInO_comp_listBox (gatherBox_table encB) hzt_raw
    (fun _ => by
      enc_len [encGatherInput_apply, encGatherInputFields, encGatherTable_apply,
        encGatherTableFields])
    (fun _ => Nat.le_add_right _ _) (fun _ => by omega)
  have hzq := computableInO_comp_listBox (gatherBox_queries encB) hzq_raw
    (fun _ => by enc_len [encGatherInput_apply, encGatherInputFields])
    (fun _ => Nat.le_add_left _ _) (fun _ => by omega)
  obtain ⟨dmt, hmt⟩ := computableInO_streamMap_box hzt
    (f := fun p : β × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : β ⊕ ℕ)))
    ((natBits.comp (by fun_prop)).prod ((sumInl encB encNat).comp (fst encB encNat)))
    (BigOLe.of_le fun _ => by rw [List.length_zipIdx]; exact Nat.le_add_right _ _)
    ⟨2, fun q p hp =>
      (mem_zipIdx_encPair_length_le encB hp (n := q.src.table.length + q.queries.length) (w := W q)
        (by omega) (by dsimp only [W]; omega)).trans (by dsimp only [W]; omega)⟩
  obtain ⟨_, _, hsent_deg⟩ := (((natBits.comp (by fun_prop)).prod
    ((sumInl encB encNat).comp (snd encNat encB))).cons' (const []) :
    ComputableInPolyTime (fun p : ℕ × β => [(Nat.bits (2 * p.1), (Sum.inl p.2 : β ⊕ ℕ))])
      (encProd encNat encB) (encList encItem)).exists_degree
  have hsent := computableInO_comp_polyBox (computableInO_prod_box htlen (gatherBox_dflt encB))
    hsent_deg.inO ⟨4, fun q => by
      have := length_encNat_le_log2
        (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)
      enc_len⟩
  obtain ⟨dmq, hmq_raw⟩ := computableInO_streamMapWith _
    (((natBits.comp (binary_add' (binary_mul' (const 2)
      (binary_min' ((fst _ _).comp (snd _ _)) (fst _ _))) (const 1))).prod
      ((sumInr encB encNat).comp ((snd _ _).comp (snd _ _)))) :
      ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => (Nat.bits (2 * min p.2.1 p.1 + 1), (Sum.inr p.2.2 : β ⊕ ℕ)))
        (encProd encNat (encProd encNat encNat)) encItem)
  let d_q := max (max 1 (max dzq 1)) dmq
  have hD1 : 1 ≤ d_q := by dsimp only [d_q]; omega
  have hzq_mem : ∀ (q : GatherInput β), ∀ p ∈ q.queries.zipIdx,
      (encProd encNat encNat p).length ≤ 2 * (W q + 1) := fun q p hp =>
    (mem_zipIdx_encPair_length_le encNat hp (n := q.src.table.length + q.queries.length) (w := W q)
      (by omega) (by dsimp only [W]; omega)).trans (by dsimp only [W]; omega)
  have hmq_step : (fun q : GatherInput β =>
      gatherBox encB (max 1 (max dzq 1)) q +
        ((encProd encNat (encList (encProd encNat encNat))
            (q.src.table.length, q.queries.zipIdx)).length +
          (q.queries.zipIdx.length + 1) * ((encNat q.src.table.length).length +
            listMax (fun p => (encProd encNat encNat p).length) q.queries.zipIdx + 1) ^ dmq)) ≼
      gatherBox encB d_q := by
    have htl_w : (fun q : GatherInput β => (encNat q.src.table.length).length) ≼ W :=
      ⟨2, fun q => by
        have := length_encNat_le_log2
          (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)
        dsimp only [W]
        omega⟩
    have hpair : (fun q : GatherInput β =>
        (encProd encNat (encList (encProd encNat encNat))
          (q.src.table.length, q.queries.zipIdx)).length) ≼
        gatherBox encB d_q :=
      (BigOLe.of_le fun q => by enc_len).trans
        (((BigOLe.width_linearPolyBox htl_w hD1).const_mul 2).add
          ((BigOLe.encList_linearPolyBox (encProd encNat encNat)
            (BigOLe.of_le fun _ => by rw [List.length_zipIdx]; exact Nat.le_add_left _ _)
            ⟨2, hzq_mem⟩ hD1).add (BigOLe.const 1 _)))
    exact (BigOLe.of_le fun _ =>
        linearPolyBox_mono le_rfl le_rfl le_rfl (by dsimp only [d_q]; omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox
        ⟨1, fun _ => by
          dsimp only
          rw [List.length_zipIdx]
          omega⟩
        ⟨5, fun q => by
          have h1 := length_encNat_le_log2
            (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)
          have h2 : listMax (fun p => (encProd encNat encNat p).length) q.queries.zipIdx ≤
              2 * (W q + 1) := listMax_le (hzq_mem q)
          dsimp only [W] at h2 ⊢; omega⟩
        (by dsimp only [d_q]; omega)))
  have hmq := (hmq_raw.comp (computableInO_prod_box htlen hzq)).weaken hmq_step hmq_step
  exact ⟨_, computableInO_append_box (computableInO_append_box hmt hsent) hmq⟩

/-- Batch indexed lookup `queries.map (table.getD · dflt)` via two LSB radix sorts and a single
streaming scan, running in `O((|table| + |queries| + 1) * poly(log + maxElemLen))` time and space
for arbitrary (possibly duplicate, unsorted, or out-of-range) queries. -/
theorem computableInO_listMap_getD {β : Type} (encB : β ↪ List Bool) :
    ∃ d,
      ComputableInOWithOutput
      (fun q : (β × List β) × List ℕ => q.2.map fun idx => q.1.2.getD idx q.1.1)
      (encProd (encProd encB (encList encB)) (encList encNat)) (encList encB)
      (fun q => (encProd (encProd encB (encList encB)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
            listMax (fun b => (encB b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d)
      (fun q => (encProd (encProd encB (encList encB)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
            listMax (fun b => (encB b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d) := by
  let encIn := encGatherInput β encB
  let encItem := encProd encBits (encSum encB encNat)
  let encOut := encProd encBits encB
  have htlen : ComputableInOWithOutput (fun q : GatherInput β => q.src.table.length) encIn encNat
      (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (gatherBox_table encB)
  have hqlen : ComputableInOWithOutput (fun q : GatherInput β => q.queries.length) encIn encNat
      (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encNat).comp_linear (gatherBox_queries encB)
  have hbkey_poly : ComputableInPolyTime (fun t : ℕ => Nat.size (2 * t + 1)) encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_size.comp (by fun_prop))
  obtain ⟨dbk, _, hbk_deg⟩ := hbkey_poly.exists_degree
  obtain ⟨dbq, hbq_raw⟩ := computableInO_natSize_nat
  have hbkey := computableInO_comp_polyBox htlen hbk_deg.inO ⟨2, fun q => by
    have := length_encNat_le_log2
      (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)
    dsimp only; omega⟩
  have hbq := computableInO_comp_polyBox hqlen hbq_raw ⟨2, fun q => by
    have := length_encNat_le_log2
      (by omega : q.queries.length ≤ q.src.table.length + q.queries.length + 1)
    dsimp only; omega⟩
  obtain ⟨dtag, htag⟩ := computableInO_gatherTagged encB
  obtain ⟨d_s1, _, hsort1⟩ := computableInO_radixSortLSB_box hbkey htag (BigOLe.refl _)
    ⟨3, fun q => by
      have := nat_size_two_mul_add_one_le (n := q.src.table.length + q.queries.length)
        (by omega : 2 * q.src.table.length + 1 ≤ 2 * (q.src.table.length + q.queries.length + 1))
      dsimp only; omega⟩
    ⟨2, fun q => by
      dsimp only
      rw [gatherTagged_len]
      omega⟩
    ⟨8, fun q r hr => (gatherTagged_mem_len encB q hr).trans (by omega)⟩
  let sorted (q : GatherInput β) :=
    radixSortLSB (Nat.size (2 * q.src.table.length + 1)) (gatherTagged q)
  have hlen_sort (q : GatherInput β) :
      (sorted q).length = q.src.table.length + q.queries.length + 1 :=
    (perm_radixSortLSB _ _).length_eq.trans (gatherTagged_len q)
  let W (q : GatherInput β) :=
    Nat.log2 (q.src.table.length + q.queries.length + 1) + (encB q.src.dflt).length +
      listMax (fun b => (encB b).length) q.src.table +
      listMax (fun i => (encNat i).length) q.queries
  obtain ⟨dg, hgsf⟩ := computableInO_gatherScan encB
  let matched (q : GatherInput β) := gatherScan q.src.dflt (sorted q)
  let d_mat := max d_s1 (max dg 1)
  have hdm1 : 1 ≤ d_mat := by dsimp only [d_mat]; omega
  have hmat : ComputableInOWithOutput matched encIn (encList encOut)
      (gatherBox encB d_mat) (gatherBox encB d_mat) := by
    have hsm : ∀ (q : GatherInput β), ∀ r ∈ sorted q, (encItem r).length ≤ 8 * (W q + 1) :=
      fun q r hr => (gatherTagged_mem_len encB q ((perm_radixSortLSB _ _).mem_iff.mp hr)).trans
        (by dsimp only [W]; omega)
    have hsl : (fun q : GatherInput β => (sorted q).length) ≼
        fun q => q.src.table.length + q.queries.length :=
      ⟨2, fun q => by
        have := hlen_sort q
        dsimp only; omega⟩
    have hu : (fun q : GatherInput β => (encB q.src.dflt).length +
        listMax (fun r => (encItem r).length) (sorted q) + 1) ≼ W :=
      ⟨10, fun q => by
        have := listMax_le (hsm q)
        dsimp only [W] at this ⊢; omega⟩
    have henc_s : (fun q => (encList encItem (sorted q)).length) ≼ gatherBox encB d_mat :=
      BigOLe.encList_linearPolyBox encItem hsl ⟨8, hsm⟩ hdm1
    have hdflt_w : (fun q : GatherInput β => (encB q.src.dflt).length) ≼ gatherBox encB d_mat :=
      BigOLe.width_linearPolyBox (BigOLe.of_le fun _ => by omega) hdm1
    have hpair_l : (fun q : GatherInput β =>
        (encProd encB (encList encItem) (q.src.dflt, sorted q)).length) ≼ gatherBox encB d_mat :=
      (BigOLe.of_le fun q => by enc_len).trans
        ((hdflt_w.const_mul 2).add (henc_s.add (BigOLe.const 1 _)))
    have hb1 : gatherBox encB 1 ≼ gatherBox encB d_mat :=
      BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hdm1
    have hb2 : gatherBox encB d_s1 ≼ gatherBox encB d_mat :=
      BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)
    have hdg : dg ≤ d_mat := by dsimp only [d_mat]; omega
    exact (hgsf.comp ((gatherBox_dflt encB).prod hsort1)).weaken
      ((hb1.add hb2).add (hpair_l.add (BigOLe.mul_pow_linearPolyBox
        (hsl.add (BigOLe.const 1 _)) hu hdg)))
      ((hb1.add hb2).add ((BigOLe.pow_linearPolyBox hu hdg).add
        (BigOLe.mul_linearPolyBox (hsl.add (BigOLe.const 1 _)) hu hdm1)))
  have hM_mat : ∀ (q : GatherInput β), ∀ r ∈ matched q, (encOut r).length ≤ 4 * (W q + 1) := by
    intro q r hr
    obtain ⟨⟨k, i, hi_mem, hk⟩, hv⟩ := (gatherScan_bounds q.src.dflt (sorted q)).2 r hr
    have hi_le : (Nat.bits i).length ≤ W q + 1 := by
      have hi_all := (perm_radixSortLSB _ _).mem_iff.mp hi_mem
      simp only [gatherTagged, List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq,
        Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or] at hi_all
      obtain ⟨⟨_, i'⟩, hi', _, rfl⟩ := hi_all
      have hi_lt : i' < q.queries.length := by simpa using List.snd_lt_of_mem_zipIdx hi'
      simpa only [encNat_apply] using
        (length_encNat_le_log2 (by omega : i' ≤ q.src.table.length + q.queries.length + 1)).trans
          (by dsimp only [W]; omega)
    have hv_le : (encB r.2).length ≤ W q := by
      rcases hv with heq | ⟨k', hv_mem⟩
      · rw [heq]
        dsimp only [W]; omega
      · have hv_all := (perm_radixSortLSB _ _).mem_iff.mp hv_mem
        simp only [gatherTagged, List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq,
          Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false] at hv_all
        rcases hv_all with ⟨⟨b, _⟩, hb, _, hb_eq⟩ | ⟨_, h_eq⟩
        · rw [← hb_eq]
          exact (le_listMax (f := fun b => (encB b).length)
            (List.fst_mem_of_mem_zipIdx hb)).trans (by dsimp only [W]; omega)
        · rw [h_eq]
          dsimp only [W]; omega
    enc_len [encOut, hk]
  have hlen_mat (q : GatherInput β) :
      (matched q).length ≤ q.src.table.length + q.queries.length + 1 :=
    ((gatherScan_bounds _ _).1).trans (hlen_sort q).le
  obtain ⟨d_s2, _, hsort2⟩ := computableInO_radixSortLSB_box hbq hmat (BigOLe.refl _)
    ⟨2, fun q => by
      have h1 : Nat.size q.queries.length ≤ Nat.log2 q.queries.length + 1 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          length_encNat_le_log2 (j := q.queries.length) le_rfl
      have h2 := log2_mono (by omega : q.queries.length ≤ q.src.table.length + q.queries.length + 1)
      dsimp only; omega⟩
    ⟨2, fun q => by
      have := hlen_mat q
      dsimp only; omega⟩
    ⟨4, hM_mat⟩
  obtain ⟨D, hstrip⟩ := computableInO_streamMap_box hsort2 (snd encBits encB)
    ⟨2, fun q => by
      dsimp only
      rw [(perm_radixSortLSB _ _).length_eq]
      have := hlen_mat q
      omega⟩
    ⟨4, fun q r hr => hM_mat q r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
  exact ⟨D, (hstrip.of_enc_eq fun q =>
    congrArg (encList encB) (gatherImpl_eq q.src.dflt q.src.table q.queries).symm).of_encIn_eq
    (fun q : (β × List β) × List ℕ => GatherInput.mk ⟨q.1.1, q.1.2⟩ q.2)
    fun ((_, _), _) => rfl⟩

/-! ### Radix-sort-backed linear-time `List.zipWith` -/

private def zipScan {α β γ : Type*} (f : α × β → γ) :
    Option α → List (List Bool × (α ⊕ β)) → List γ
  | _, [] => []
  | _, (_, .inl a) :: rest => zipScan f (some a) rest
  | some a, (_, .inr b) :: rest => f (a, b) :: zipScan f none rest
  | none, (_, .inr _) :: rest => zipScan f none rest

private theorem zipScan_no_inr {α β γ : Type*} (f : α × β → γ) (st : Option α)
    (L : List (List Bool × (α ⊕ β))) (h : ∀ p ∈ L, p.2.isLeft = true) :
    zipScan f st L = [] := by
  induction L generalizing st with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · exact ih (some a) fun q hq => h q (List.mem_cons_of_mem _ hq)
    · have := h (k, Sum.inr b) (List.mem_cons_self ..); simp at this

private theorem zipScan_no_inl {α β γ : Type*} (f : α × β → γ)
    (L : List (List Bool × (α ⊕ β))) (h : ∀ p ∈ L, p.2.isRight = true) :
    zipScan f none L = [] := by
  induction L with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · have := h (k, Sum.inl a) (List.mem_cons_self ..); simp at this
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem zipScan_streamEmit {α β γ : Type} (encC : γ ↪ List Bool)
    (f : α × β → γ) (st : Option α) (L : List (List Bool × (α ⊕ β))) :
    encList encC (zipScan f st L) =
      streamEmit
        (fun p : Option α × (List Bool × (α ⊕ β)) => p.2.2.elim some fun _ => none)
        (fun p => encList encC
          (p.2.2.elim (fun _ => []) fun b => p.1.elim [] fun a => [f (a, b)]))
        st L := by
  induction L generalizing st with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · simp [zipScan, streamEmit, encList_nil, ih]
    · cases st <;> simp [zipScan, streamEmit, encList_nil, encList_cons, ih]

private theorem zipScan_bounds {α β γ : Type*} (f : α × β → γ) (st : Option α)
    (L : List (List Bool × (α ⊕ β))) :
    (zipScan f st L).length ≤ L.length ∧
      ∀ c ∈ zipScan f st L, ∃ a b,
        (st = some a ∨ ∃ k, (k, Sum.inl a) ∈ L) ∧ (∃ k, (k, Sum.inr b) ∈ L) ∧ c = f (a, b) := by
  induction L generalizing st with
  | nil => simp [zipScan]
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · obtain ⟨hl, hm⟩ := ih (some a)
      refine ⟨by simp only [zipScan, List.length_cons]; omega, fun c hc => ?_⟩
      obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
      refine ⟨a', b', ?_, ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
      rcases ha' with h | ⟨k'', h''⟩
      · injection h with h; subst h; exact Or.inr ⟨k, List.mem_cons_self ..⟩
      · exact Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩
    · cases st with
      | none =>
        obtain ⟨hl, hm⟩ := ih none
        refine ⟨by simp only [zipScan, List.length_cons]; omega, fun c hc => ?_⟩
        obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
        exact ⟨a', b', ha'.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩,
          ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
      | some a0 =>
        obtain ⟨hl, hm⟩ := ih none
        refine ⟨by simpa only [zipScan, List.length_cons] using Nat.succ_le_succ hl, fun c hc => ?_⟩
        simp only [zipScan, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨a0, b, Or.inl rfl, ⟨k, List.mem_cons_self ..⟩, rfl⟩
        · obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
          rcases ha' with h | ⟨k'', h''⟩
          · cases h
          · exact ⟨a', b', Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩,
              ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩

private def zipWithImpl {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) : List γ :=
  let aItems : List (List Bool × (α ⊕ β)) :=
    xs.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)
  let bItems : List (List Bool × (α ⊕ β)) :=
    ys.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1)
  let sorted := radixSortLSB (Nat.size (2 * (xs.length + ys.length) + 1)) (aItems ++ bItems)
  zipScan f none sorted

private theorem zipIdx_tagged_evalBits {τ σ : Type*} (bKey r : ℕ) (hr : r < 2)
    (g : τ → σ) (L : List τ) (hL : 2 * L.length ≤ 2 ^ bKey) :
    (∀ p ∈ L.zipIdx.map (fun p => (Nat.bits (2 * p.2 + r), g p.1)),
      evalBits bKey p.1 = 2 * (evalBits bKey p.1 / 2) + r) ∧
    (∀ i : ℕ, (L.zipIdx.map (fun p => (Nat.bits (2 * p.2 + r), g p.1))).filter
        (fun p => evalBits bKey p.1 / 2 == i) =
      if hi : i < L.length then [(Nat.bits (2 * i + r), g L[i])] else []) := by
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨⟨_, j⟩, hj, rfl⟩ := List.mem_map.mp hp
    have hj_lt : j < L.length := by simpa using List.snd_lt_of_mem_zipIdx hj
    rw [evalBits_bits bKey (2 * j + r) (by omega)]
    omega
  · rw [List.filter_map]
    have hcongr : L.zipIdx.filter ((fun p : List Bool × σ =>
        evalBits bKey p.1 / 2 == i) ∘ fun p => (Nat.bits (2 * p.2 + r), g p.1)) =
        L.zipIdx.filter (fun p => p.2 == i) :=
      List.filter_congr fun p hp => by
        have hlt : p.2 < L.length := by simpa using List.snd_lt_of_mem_zipIdx hp
        simp only [Function.comp_apply, evalBits_bits bKey (2 * p.2 + r) (by omega),
          show (2 * p.2 + r) / 2 = p.2 by omega]
    rw [hcongr, List.zipIdx_filter_snd_beq]
    split_ifs <;> rfl

private theorem zipWithImpl_eq {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) :
    zipWithImpl f xs ys = List.zipWith (Function.curry f) xs ys := by
  let bKey := Nat.size (2 * (xs.length + ys.length) + 1)
  have hb_pos : 0 < bKey := Nat.size_pos.mpr (by omega)
  have hlt_b : 2 * (xs.length + ys.length) + 1 < 2 ^ bKey := Nat.lt_size_self _
  have h2b : 2 ^ bKey = 2 * 2 ^ (bKey - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb_pos, pow_succ, Nat.mul_comm]
  let aItems : List (List Bool × (α ⊕ β)) :=
    xs.zipIdx.map fun p => (Nat.bits (2 * p.2 + 0), Sum.inl p.1)
  let bItems : List (List Bool × (α ⊕ β)) :=
    ys.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1)
  let pairBucket (i : ℕ) : List (List Bool × (α ⊕ β)) :=
    (if hi : i < xs.length then [(Nat.bits (2 * i), Sum.inl xs[i])] else []) ++
    (if hi : i < ys.length then [(Nat.bits (2 * i + 1), Sum.inr ys[i])] else [])
  obtain ⟨ha_mod, ha_filt⟩ :=
    zipIdx_tagged_evalBits bKey 0 (by omega) (Sum.inl : α → α ⊕ β) xs (by omega)
  obtain ⟨hb_mod, hb_filt⟩ :=
    zipIdx_tagged_evalBits bKey 1 (by omega) (Sum.inr : β → α ⊕ β) ys (by omega)
  have hsorted : radixSortLSB bKey (aItems ++ bItems) =
      (List.range (2 ^ (bKey - 1))).flatMap pairBucket := by
    rw [radixSortLSB_interleaved_even_odd bKey aItems bItems
      (fun p => evalBits bKey p.1 / 2) (fun p => evalBits bKey p.1 / 2) ha_mod hb_mod]
    exact List.flatMap_congr fun i _ => congrArg₂ (· ++ ·) (ha_filt i) (hb_filt i)
  let m := min xs.length ys.length
  let tail := ((List.range (2 ^ (bKey - 1) - m)).map (m + ·)).flatMap pairBucket
  have hsplit : List.range (2 ^ (bKey - 1)) =
      List.range m ++ (List.range (2 ^ (bKey - 1) - m)).map (m + ·) := by
    conv_lhs => rw [show 2 ^ (bKey - 1) = m + (2 ^ (bKey - 1) - m) by omega, List.range_add]
  have htail_nil : zipScan f none tail = [] := by
    have hmem {p} (hp : p ∈ tail) : ∃ u, p ∈ pairBucket (m + u) := by
      obtain ⟨_, hi, hp'⟩ := List.mem_flatMap.mp hp
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
      exact ⟨u, hp'⟩
    rcases le_total xs.length ys.length with hxy | hyx
    · refine zipScan_no_inl f _ fun p hp => ?_
      obtain ⟨u, hp'⟩ := hmem hp
      simp only [pairBucket, dite_eq_right (by omega : ¬ m + u < xs.length), List.nil_append] at hp'
      split_ifs at hp' <;> simp_all
    · refine zipScan_no_inr f none _ fun p hp => ?_
      obtain ⟨u, hp'⟩ := hmem hp
      simp only [pairBucket, dite_eq_right (by omega : ¬ m + u < ys.length), List.append_nil] at hp'
      split_ifs at hp' <;> simp_all
  have hprefix : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < m),
      zipScan f none (l.flatMap pairBucket ++ tail) =
      l.pmap (fun i hi => f (xs[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)),
        ys[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)))) hl := by
    intro l hl
    induction l with
    | nil => simpa only [List.flatMap_nil, List.nil_append, List.pmap_nil] using htail_nil
    | cons i rest ih =>
      have hi : i < m := hl i (List.mem_cons_self ..)
      simp only [List.flatMap_cons, pairBucket,
        dite_eq_left (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)),
        dite_eq_left (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)),
        List.cons_append, List.nil_append, zipScan, List.pmap_cons,
        ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
  change zipScan f none (radixSortLSB bKey (aItems ++ bItems)) = _
  rw [hsorted, hsplit, List.flatMap_append, hprefix (List.range m) fun _ hi => List.mem_range.mp hi]
  exact List.ext_getElem (by simp [m]) fun _ _ _ => by simp [Function.curry]

private theorem computableInO_zipScan {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    ∃ dz df_out,
      ComputableInOWithOutput (fun p : Option α × List (List Bool × (α ⊕ β)) => zipScan f p.1 p.2)
      (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))))
      (encList encC)
      (fun p => (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))) p).length +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz)
      (fun p => ((encOption encA p.1).length +
          listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^
            df_out) := by
  let encVal := encSum encA encB
  let encItem := encProd encBits encVal
  let zNext : Option α × (List Bool × (α ⊕ β)) → Option α :=
    fun p => p.2.2.elim some fun _ => none
  let zEmit : Option α × (List Bool × (α ⊕ β)) → List γ :=
    fun p => p.2.2.elim (fun _ => []) fun b => p.1.elim [] fun a => [f (a, b)]
  have hzNext : ComputableInPolyTime zNext (encProd (encOption encA) encItem) (encOption encA) := by
    polytime [zNext]
  have hzEmit : ComputableInPolyTime zEmit (encProd (encOption encA) encItem) (encList encC) := by
    polytime [zEmit]
  have hzState_le := streamState_length_le (encOption encA) encItem (next := zNext) fun _ p => by
    rcases p with ⟨k, a | b⟩
    · enc_len [zNext, Sum.elim_inl, encItem, encVal]
    · enc_len [zNext, Sum.elim_inr]
  obtain ⟨df_out, _, hdeg_f⟩ := hf.exists_degree
  obtain ⟨cf_out, hcf_out⟩ := hdeg_f.inO.length_le
  let lMaxZ : Option α × List (List Bool × (α ⊕ β)) → ℕ :=
    fun p => (encOption encA p.1).length + listMax (fun r => (encItem r).length) p.2
  obtain ⟨dz, hzsf⟩ := ComputableInOWithOutput.streamFold (encA := encItem) (encS := encOption encA)
    (encB := encC) Prod.fst Prod.snd (fun _ => rfl) hzNext hzEmit
    (g := fun p : Option α × List (List Bool × (α ⊕ β)) => zipScan f p.1 p.2)
    (fun p => zipScan_streamEmit encC f p.1 p.2)
    (lMax := lMaxZ)
    (B := fun p => (p.2.length + 1) * (lMaxZ p + 1) ^ df_out) 1
    (fun p j _ => (hzState_le p.1 p.2 j).trans (by dsimp only [lMaxZ]; omega))
    (fun p j hj => (le_listMax (f := fun r => (encItem r).length) (List.getElem_mem hj)).trans
      (by dsimp only [lMaxZ]; omega))
    ⟨4 * cf_out * 3 ^ df_out + 2, fun p => by
      obtain ⟨hl, hm⟩ := zipScan_bounds f p.1 p.2
      have hitem_le : ∀ r ∈ p.2,
          r.2.elim (fun a => (encA a).length) (fun b => (encB b).length) ≤ lMaxZ p := by
        rintro ⟨k, a | b⟩ hr <;>
        · have h1 := le_listMax (f := fun r => (encItem r).length) hr
          enc_len [encItem, encVal, lMaxZ, Sum.elim] at h1 ⊢
      have hmem : ∀ c ∈ zipScan f p.1 p.2,
          (encC c).length ≤ 2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out := by
        intro c hc
        obtain ⟨a, b, ha, ⟨k', hb⟩, rfl⟩ := hm c hc
        have ha_le : (encA a).length ≤ lMaxZ p := by
          rcases ha with heq | ⟨k, ha_mem⟩
          · enc_len [lMaxZ, heq]
          · exact hitem_le (k, Sum.inl a) ha_mem
        have hb_le : (encB b).length ≤ lMaxZ p := hitem_le (k', Sum.inr b) hb
        have hp : ((encProd encA encB (a, b)).length + 1) ^ df_out ≤
            3 ^ df_out * (lMaxZ p + 1) ^ df_out :=
          (Nat.pow_le_pow_left (by enc_len) df_out).trans_eq (Nat.mul_pow _ _ _)
        have h1 := (hcf_out (a, b)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp 1))
        have hpos : 1 ≤ 3 ^ df_out * (lMaxZ p + 1) ^ df_out :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
        nlinarith
      have hlen := (length_encList_le encC (zipScan f p.1 p.2) hmem).trans
        (Nat.mul_le_mul_right _ hl)
      have hpos : 1 ≤ (lMaxZ p + 1) ^ df_out := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hcoef : 2 * (2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out) + 1 ≤
          (4 * cf_out * 3 ^ df_out + 2) * (lMaxZ p + 1) ^ df_out := by nlinarith
      exact ((hlen.trans (Nat.mul_le_mul_left _ hcoef)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_succ _)))⟩
  exact ⟨dz, df_out, hzsf⟩

private abbrev zipBox {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (d : ℕ)
    (q : List α × List β) : ℕ :=
  linearPolyBox
    (encProd (encList encA) (encList encB) q).length
    (q.1.length + q.2.length)
    (Nat.log2 (q.1.length + q.2.length + 1) +
      listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
    d

private def zipTagged {α β : Type*} (q : List α × List β) : List (List Bool × (α ⊕ β)) :=
  (q.1.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
    (q.2.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1))

private theorem zipTagged_len {α β : Type*} (q : List α × List β) :
    (zipTagged q).length = q.1.length + q.2.length := by
  simp [zipTagged]

private theorem zipTagged_mem_len {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (q : List α × List β) {p : List Bool × (α ⊕ β)} (hp : p ∈ zipTagged q) :
    (encProd encBits (encSum encA encB) p).length ≤
      3 * (Nat.log2 (q.1.length + q.2.length + 1) +
        listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2) + 6 := by
  let n := q.1.length + q.2.length
  let w := Nat.log2 (n + 1) +
    listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2
  dsimp only [zipTagged] at hp
  rcases List.mem_append.mp hp with ha | hb
  · obtain ⟨⟨a, i⟩, hi, rfl⟩ := List.mem_map.mp ha
    exact length_encTagged_le encA encB (n := n) (w := w) (c := 0)
      (by have : i < q.1.length := (by simpa using List.snd_lt_of_mem_zipIdx hi); omega)
      (by dsimp only [w]; omega)
      ((le_listMax (f := fun a => (encA a).length) (List.fst_mem_of_mem_zipIdx hi)).trans
        (by dsimp only [w]; omega))
  · obtain ⟨⟨b, i⟩, hi, rfl⟩ := List.mem_map.mp hb
    exact length_encTagged_le encA encB (n := n) (w := w) (c := 0)
      (by have : i < q.2.length := (by simpa using List.snd_lt_of_mem_zipIdx hi); omega)
      (by dsimp only [w]; omega)
      ((le_listMax (f := fun b => (encB b).length) (List.fst_mem_of_mem_zipIdx hi)).trans
        (by dsimp only [w]; omega))

private theorem zipBox_fst {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInOWithOutput (Prod.fst : List α × List β → List α)
      (encProd (encList encA) (encList encB)) (encList encA)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInOWithOutput.fst _ _).weaken
    ⟨2, fun _ => by dsimp only [zipBox, linearPolyBox]; omega⟩
    ⟨2, fun _ => by dsimp only [zipBox, linearPolyBox]; omega⟩

private theorem zipBox_snd {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInOWithOutput (Prod.snd : List α × List β → List β)
      (encProd (encList encA) (encList encB)) (encList encB)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInOWithOutput.snd _ _).weaken
    ⟨2, fun _ => by dsimp only [zipBox, linearPolyBox]; omega⟩
    ⟨2, fun _ => by dsimp only [zipBox, linearPolyBox]; omega⟩

private theorem computableInO_zipTagged {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (zipTagged (α := α) (β := β))
      (encProd (encList encA) (encList encB))
      (encList (encProd encBits (encSum encA encB)))
      (zipBox encA encB d) (zipBox encA encB d) := by
  let encIn := encProd (encList encA) (encList encB)
  obtain ⟨dza, hza_raw⟩ := computableInO_listZipIdx encA
  obtain ⟨dzb, hzb_raw⟩ := computableInO_listZipIdx encB
  have hza := computableInO_comp_listBox (zipBox_fst encA encB) hza_raw
    (fun q => by enc_len)
    (fun _ => by omega) (fun _ => by omega)
  have hzb := computableInO_comp_listBox (zipBox_snd encA encB) hzb_raw
    (fun q => by enc_len)
    (fun _ => by omega) (fun _ => by omega)
  obtain ⟨dma, hma⟩ := computableInO_streamMap_box hza
    (f := fun p : α × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInl encA encB).comp (fst _ _)))
    (BigOLe.of_le fun _ => by rw [List.length_zipIdx]; omega)
    ⟨2, fun q p hp => by
      have h := mem_zipIdx_encPair_length_le encA hp (n := q.1.length + q.2.length)
        (w := Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
        (by omega) (by omega)
      omega⟩
  obtain ⟨dmb, hmb⟩ := computableInO_streamMap_box hzb
    (f := fun p : β × ℕ => (Nat.bits (2 * p.2 + 1), (Sum.inr p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInr encA encB).comp (fst _ _)))
    (BigOLe.of_le fun _ => by rw [List.length_zipIdx]; omega)
    ⟨2, fun q p hp => by
      have h := mem_zipIdx_encPair_length_le encB hp (n := q.1.length + q.2.length)
        (w := Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
        (by omega) (by omega)
      omega⟩
  exact ⟨max dma dmb, computableInO_append_box hma hmb⟩

/-- Linear-times-polylog pointwise `List.zipWith` via one LSB radix sort and one streaming scan,
avoiding the quadratic time bound of `ComputableInOWithOutput.zipFold`. -/
theorem computableInO_listZipWith {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    ∃ d,
      ComputableInOWithOutput (fun q : List α × List β => List.zipWith (Function.curry f) q.1 q.2)
      (encProd (encList encA) (encList encB)) (encList encC)
      (fun q => (encProd (encList encA) (encList encB) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encA a).length) q.1 +
            listMax (fun b => (encB b).length) q.2 + 1) ^ d)
      (fun q => (encProd (encList encA) (encList encB) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encA a).length) q.1 +
            listMax (fun b => (encB b).length) q.2 + 1) ^ d) := by
  let encIn := encProd (encList encA) (encList encB)
  let encItem := encProd encBits (encSum encA encB)
  have hal : ComputableInOWithOutput (fun q : List α × List β => q.1.length) encIn encNat
      (zipBox encA encB 1) (zipBox encA encB 1) :=
    (ComputableInOWithOutput.listLengthBin encA).comp_linear (zipBox_fst encA encB)
  have hbl : ComputableInOWithOutput (fun q : List α × List β => q.2.length) encIn encNat
      (zipBox encA encB 1) (zipBox encA encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (zipBox_snd encA encB)
  have hbk_poly : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (2 * (p.1 + p.2) + 1))
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_size.comp (by fun_prop))
  obtain ⟨dbk, _, hbk_deg⟩ := hbk_poly.exists_degree
  have hbkey := computableInO_comp_polyBox (computableInO_prod_box hal hbl) hbk_deg.inO
    ⟨5, fun q => by
      have h1 := length_encNat_le_log2 (by omega : q.1.length ≤ q.1.length + q.2.length + 1)
      have h2 := length_encNat_le_log2 (by omega : q.2.length ≤ q.1.length + q.2.length + 1)
      enc_len⟩
  obtain ⟨dtag, htag⟩ := computableInO_zipTagged encA encB
  obtain ⟨d_s, hd_s, hsort⟩ := computableInO_radixSortLSB_box hbkey htag (BigOLe.refl _)
    ⟨3, fun q => by
      dsimp only
      have := nat_size_two_mul_add_one_le (n := q.1.length + q.2.length)
        (by omega : 2 * (q.1.length + q.2.length) + 1 ≤ 2 * (q.1.length + q.2.length + 1))
      omega⟩
    (BigOLe.of_le fun q => by rw [zipTagged_len])
    ⟨6, fun q r hr => (zipTagged_mem_len encA encB q hr).trans (by omega)⟩
  let sorted (q : List α × List β) :=
    radixSortLSB (Nat.size (2 * (q.1.length + q.2.length) + 1)) (zipTagged q)
  obtain ⟨dz, df_out, hzsf⟩ := computableInO_zipScan f hf
  let D := max d_s (max dz df_out)
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hsm : ∀ (q : List α × List β), ∀ r ∈ sorted q,
      (encItem r).length ≤ 6 * (Nat.log2 (q.1.length + q.2.length + 1) +
        listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2 + 1) :=
    fun q r hr =>
      (zipTagged_mem_len encA encB q ((perm_radixSortLSB _ _).mem_iff.mp hr)).trans (by omega)
  have hsl : (fun q : List α × List β => (sorted q).length) ≼
      fun q => q.1.length + q.2.length :=
    BigOLe.of_le fun q => by rw [(perm_radixSortLSB _ _).length_eq, zipTagged_len]
  have hu : (fun q : List α × List β => (encOption encA none).length +
      listMax (fun r => (encItem r).length) (sorted q) + 1) ≼
      fun q => Nat.log2 (q.1.length + q.2.length + 1) +
        listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2 :=
    ⟨7, fun q => by have := listMax_le (hsm q); enc_len⟩
  have henc_s : (fun q => (encList encItem (sorted q)).length) ≼ zipBox encA encB D :=
    BigOLe.encList_linearPolyBox encItem hsl ⟨6, hsm⟩ hD1
  have hpair_l : (fun q => (encProd (encOption encA) (encList encItem) (none, sorted q)).length) ≼
      zipBox encA encB D :=
    (BigOLe.of_le fun q => by enc_len).trans
      (henc_s.add (BigOLe.const 1 _))
  have hb : zipBox encA encB d_s ≼ zipBox encA encB D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)
  have hdz : dz ≤ D := by dsimp only [D]; omega
  have hdf : df_out ≤ D := by dsimp only [D]; omega
  refine ⟨D, ((hzsf.comp ((computableInO_pair_const_id (encS := encOption encA)
      (none : Option α)).comp hsort)).of_enc_eq
    fun q => congrArg (encList encC) (zipWithImpl_eq f q.1 q.2).symm).weaken ?_ ?_⟩
  · exact (hb.add henc_s).add (hpair_l.add (BigOLe.mul_pow_linearPolyBox
      (hsl.add (BigOLe.const 1 _)) hu hdz))
  · exact (hb.add henc_s).add ((BigOLe.pow_linearPolyBox hu hdz).add
      (BigOLe.mul_pow_linearPolyBox (hsl.add (BigOLe.const 1 _)) hu hdf))

end Turing.MultiTapeTM
