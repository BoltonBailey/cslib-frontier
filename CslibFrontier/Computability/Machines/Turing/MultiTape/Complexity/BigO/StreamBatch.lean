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

private theorem log2_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    (encNat k).length ≤ Nat.log2 (n + 1) + 2 := by
  have h1 := length_encNat_le_log2 h
  rwa [Nat.log2_two_mul (Nat.succ_ne_zero n)] at h1

private theorem nat_size_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    Nat.size k ≤ Nat.log2 (n + 1) + 2 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using log2_two_mul_add_one_le h

private theorem range_split_add {m n : ℕ} (h : m ≤ n) :
    List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
  conv_lhs => rw [show n = m + (n - m) by omega, List.range_add]

private theorem size_two_mul_add_one_half (n : ℕ) :
    n + 1 ≤ 2 ^ (Nat.size (2 * n + 1) - 1) ∧ 2 * n + 1 < 2 ^ Nat.size (2 * n + 1) := by
  have hlt := Nat.lt_size_self (2 * n + 1)
  have h2 : 2 ^ Nat.size (2 * n + 1) = 2 * 2 ^ (Nat.size (2 * n + 1) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.size_pos.mpr (by omega))]
  omega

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
  exact ⟨d, hd.of_enc_eq fun q => congrArg (encList encB) List.map_eq_flatMap⟩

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
  let W (L : List α) := Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_const (encA := encA) (encS := encNat)
    (encB := encProd encA encNat) (0 : ℕ) (by polytime) (by polytime)
    (g := fun L : List α => L.zipIdx) (zipIdx_streamEmit encA 0) (lMax := W)
    (B := fun L => (L.length + 1) * (W L + 1)) 1
    (fun L j _ => (length_encNat_le_log2 (by simp [streamState] :
        streamState 0 (fun p : ℕ × α => p.1 + 1) L j ≤ L.length + 1)).trans
      (by dsimp only [W]; omega))
    (fun L j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (by dsimp only [W]; omega))
    ⟨6, fun L => by
      have hl := (length_encList_le (encProd encA encNat) L.zipIdx fun p hp =>
        mem_zipIdx_encPair_length_le encA hp le_rfl le_rfl).trans_eq (by rw [List.length_zipIdx])
      dsimp only [W]
      nlinarith⟩
  refine ⟨max d 1, hsf.weaken
    (linearPolyBox_exp_le (le_max_left d 1))
    ((BigOLe.linearPolyBox_base.add
      (BigOLe.pow_linearPolyBox (by bigO) (le_max_left d 1))).add
      (BigOLe.mul_linearPolyBox (by bigO) (by bigO) (le_max_right d 1)))⟩

private def rangeStep (q : ℕ × List ℕ) : ℕ × List ℕ :=
  (2 * q.1, q.2 ++ q.2.map (· + q.1))

private theorem iterate_rangeStep (k : ℕ) :
    rangeStep^[k] (1, [0]) = (2 ^ k, List.range (2 ^ k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rangeStep, pow_succ, Nat.mul_two, List.range_add]
    exact Prod.ext (by dsimp only; ring) (congrArg (List.range (2 ^ k) ++ ·)
      (List.map_congr_left fun _ _ => Nat.add_comm _ _))

private theorem range_filter_lt_eq (n m : ℕ) (h : n ≤ m) :
    (List.range m).filter (fun i => decide (i < n)) = List.range n := by
  rw [range_split_add h, List.filter_append,
    List.filter_eq_self.2 (fun i hi => by simp [List.mem_range.1 hi]),
    List.filter_eq_nil_iff.2 (fun i hi => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
      simp),
    List.append_nil]

/-- Compute `List.range n` in time and space `O((n + 1) * ((encNat n).length + 1) ^ d)`. -/
theorem computableInO_listRange :
    ∃ d, ComputableInOWithOutput List.range encNat (encList encNat)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d) := by
  obtain ⟨dsz, _, hsz⟩ := (by polytime : ComputableInPolyTime Nat.size encNat encNat).exists_degree
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith (encS := encNat) (encA := encNat)
    (encB := encNat) (fun q : ℕ × ℕ => q.2 + q.1) (by polytime)
  obtain ⟨dflt, hflt⟩ := ComputableInOWithOutput.streamFilterWith (encP := encNat) (encA := encNat)
    (p := fun q : ℕ × ℕ => decide (q.2 < q.1)) (by fun_prop)
  obtain ⟨dm2, _, hm2⟩ :=
    (by fun_prop : ComputableInPolyTime (fun p : ℕ => 2 * p) encNat encNat).exists_degree
  let encSt := encProd encNat (encList encNat)
  let W (q : ℕ × List ℕ) := (encNat q.1).length + listMax (fun a => (encNat a).length) q.2
  let d1 := max (max dmap dm2) 2
  have hstep : ComputableInOWithOutput rangeStep encSt encSt
      (fun q => linearPolyBox (encSt q).length q.2.length (W q) d1)
      (fun q => linearPolyBox (encSt q).length q.2.length (W q) d1) := by
    refine (fun hle => ((hm2.inO.comp (ComputableInOWithOutput.fst encNat (encList encNat))).prod
      ((ComputableInOWithOutput.snd encNat (encList encNat)).append hmap fun _ =>
        encList_append ..)).weaken hle hle) ?_
    exact (BigOLe.linearPolyBox_base.add (BigOLe.pow_linearPolyBox
      ⟨1, fun _ => by dsimp only [W]; omega⟩ (by omega))).add
      (BigOLe.linearPolyBox_base.add (BigOLe.linearPolyBox_base.add
        (BigOLe.mul_pow_linearPolyBox (by bigO) (by bigO) (by omega))))
  let s (n : ℕ) := (encNat n).length + 1
  let U (n : ℕ) := (n + 1) * s n ^ d1
  have hel (k : ℕ) : ∀ a ∈ List.range (2 ^ k), (encNat a).length ≤ k :=
    fun a ha => length_encNat_eq_size a ▸ Nat.size_le.mpr (List.mem_range.1 ha)
  have hbox (n e : ℕ) {a b : ℕ} (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * s n) :
      a * b ^ e ≤ 2 ^ (e + 1) * ((n + 1) * s n ^ e) :=
    (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb e)).trans_eq
      (by simp only [Nat.mul_pow, pow_succ']; ring)
  have hinv (n k : ℕ) (hk : k ≤ Nat.size n) :
      (encSt (rangeStep^[k] (1, [0]))).length ≤ 7 * U n ∧
        linearPolyBox (encSt (rangeStep^[k] (1, [0]))).length (rangeStep^[k] (1, [0])).2.length
          (W (rangeStep^[k] (1, [0]))) d1 ≤ (7 + 2 ^ (d1 + 1)) * U n := by
    rw [iterate_rangeStep]
    have h2k : 2 ^ k ≤ 2 * n + 1 :=
      (Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le n)
    have hpow_k : (encNat (2 ^ k)).length ≤ k + 1 :=
      length_encNat_eq_size _ ▸ Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
    have hlist := (length_encList_le encNat (List.range (2 ^ k)) (hel k)).trans_eq
      (by rw [List.length_range])
    have hst : (encSt (2 ^ k, List.range (2 ^ k))).length ≤ 7 * U n := by
      have hst1 : (encSt (2 ^ k, List.range (2 ^ k))).length ≤
          2 * (k + 1) + 1 + 2 ^ k * (2 * k + 1) := by enc_len [encSt]
      have hsn_le : (n + 1) * s n ≤ U n :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by dsimp only [d1]; omega) (s n))
      have hprod := Nat.mul_le_mul (by omega : 2 ^ k ≤ 2 * (n + 1))
        (by dsimp only [s]; linarith [length_encNat_eq_size n] : 2 * k + 1 ≤ 2 * s n)
      dsimp only [s] at *
      nlinarith [length_encNat_eq_size n]
    refine ⟨hst, (Nat.add_le_add hst (hbox n d1 (by simp only [List.length_range]; omega)
      (by dsimp only [W, s]; linarith [listMax_le (hel k), length_encNat_eq_size n]))).trans_eq
      (add_mul ..).symm⟩
  have hit := ComputableInOWithOutput.iterate hsz.inO
    (ComputableInOWithOutput.const ((1 : ℕ), [(0 : ℕ)])) hstep
    (R := fun n => (7 + 2 ^ (d1 + 1)) * U n) (Q := fun n => (7 + 2 ^ (d1 + 1)) * U n)
    (B := fun n => 7 * U n) (fun n k hk => (hinv n k hk).2) (fun n k hk => (hinv n k hk).2)
    (fun n k hk => (hinv n k hk).1)
  have hcomp := hflt.comp (ComputableInOWithOutput.id'.prod (ComputableInOWithOutput.snd' hit))
  let D := max (max (d1 + 1) dflt) dsz
  let Tgt (n : ℕ) := (n + 1) * s n ^ D
  have hle_Tgt (n : ℕ) {e : ℕ} (he : e ≤ D) : (n + 1) * s n ^ e ≤ Tgt n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  refine ⟨D, ?_⟩
  suffices hT : _ ≼ Tgt from
    (hcomp.of_enc_eq fun n => congrArg (encList encNat) <| by
      simp only [Function.comp_apply, iterate_rangeStep]
      exact (range_filter_lt_eq n _ (Nat.lt_size_self n).le).symm).weaken hT
      ((BigOLe.of_le fun n => by
        simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one, sq]
        omega).trans hT)
  refine ⟨25 + 2 ^ (d1 + 1) + 2 ^ (dflt + 1), fun n => ?_⟩
  have h1 : (encNat n).length ≤ Tgt n :=
    ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have h2 : ((encNat n).length + 1) ^ dsz ≤ Tgt n :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (hle_Tgt n (by omega))
  have hsq : ((encNat (Nat.size n)).length + 1) ^ 2 ≤ U n :=
    ((Nat.pow_le_pow_left
      (by simp only [length_encNat_eq_size]; exact Nat.succ_le_succ (Nat.size_le_self _)) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [d1]; omega))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hst := (hinv n (Nat.size n) le_rfl).1
  have hlist : (encList encNat (rangeStep^[Nat.size n] (1, [0])).2).length ≤ 7 * Tgt n :=
    (by enc_len [encSt] at hst : _ ≤ 7 * U n).trans (Nat.mul_le_mul_left 7 (hle_Tgt n (by omega)))
  have hiter : (Nat.size n + 1) * ((7 + 2 ^ (d1 + 1)) * U n + 7 * U n +
      ((encNat (Nat.size n)).length + 1) ^ 2) ≤ (15 + 2 ^ (d1 + 1)) * Tgt n :=
    ((Nat.mul_le_mul_left _ (by nlinarith : _ ≤ (15 + 2 ^ (d1 + 1)) * U n)).trans_eq
      (by simp only [U, s, length_encNat_eq_size, pow_succ']; ring)).trans
      (Nat.mul_le_mul_left _ (hle_Tgt n (e := d1 + 1) (by omega)))
  have hflt_le : ((rangeStep^[Nat.size n] (1, [0])).2.length + 1) *
      ((encNat n).length + listMax (fun a => (encNat a).length)
        (rangeStep^[Nat.size n] (1, [0])).2 + 1) ^ dflt ≤ 2 ^ (dflt + 1) * Tgt n := by
    rw [iterate_rangeStep, List.length_range]
    exact (hbox n dflt (by linarith [Nat.two_pow_size_le n])
      (by dsimp only [s]; linarith [listMax_le (hel (Nat.size n)), length_encNat_eq_size n])).trans
      (Nat.mul_le_mul_left _ (hle_Tgt n (by omega)))
  exact ((by dsimp only; omega : _ ≤ Tgt n + (Tgt n + Tgt n + (15 + 2 ^ (d1 + 1)) * Tgt n) +
      (7 * Tgt n + 2 ^ (dflt + 1) * Tgt n)).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-! ### Radix-sort-backed batch indexed lookup (`List.map (table.getD · dflt)`) -/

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
  · rw [List.filter_map, List.filter_congr (q := fun p : τ × ℕ => p.2 == i) fun p hp => by
        have hlt : p.2 < L.length := by simpa using List.snd_lt_of_mem_zipIdx hp
        simp only [Function.comp_apply, evalBits_bits bKey (2 * p.2 + r) (by omega),
          show (2 * p.2 + r) / 2 = p.2 by omega],
      List.zipIdx_filter_snd_beq]
    split_ifs <;> rfl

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
    rcases a with ⟨k, v | q⟩ <;> simp [gatherScan, streamEmit, encList_cons, encList_nil, ih]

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
      refine ⟨by simp only [gatherScan, List.length_cons]; omega, fun r hr => ?_⟩
      obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
      exact ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩,
        hv.elim (fun h => Or.inr ⟨k, h ▸ List.mem_cons_self ..⟩)
          fun ⟨k'', h''⟩ => Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩⟩
    · obtain ⟨hl, hm⟩ := ih cur
      refine ⟨Nat.succ_le_succ hl, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨⟨k, q, List.mem_cons_self .., rfl⟩, Or.inl rfl⟩
      · obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
        exact ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩,
          hv.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩⟩

private theorem gatherScan_mem_enc_len {β : Type} (encB : β ↪ List Bool)
    {dflt : β} {L : List (List Bool × (β ⊕ ℕ))} {M : ℕ}
    (hd : (encB dflt).length ≤ M)
    (hL : ∀ p ∈ L, (encProd encBits (encSum encB encNat) p).length ≤ M)
    {r : List Bool × β} (hr : r ∈ gatherScan dflt L) :
    (encProd encBits encB r).length ≤ 3 * M + 1 := by
  obtain ⟨⟨k, q, hq, hk⟩, hv⟩ := (gatherScan_bounds dflt L).2 r hr
  have hq_le : (Nat.bits q).length ≤ M := by
    have := hL _ hq
    enc_len [encNat_apply] at this ⊢
  have hv_le : (encB r.2).length ≤ M := by
    rcases hv with rfl | ⟨k', hv'⟩
    · exact hd
    · have := hL _ hv'
      enc_len at this ⊢
  enc_len [hk]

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
  obtain ⟨hhalf, hlt_b⟩ := size_two_mul_add_one_half table.length
  set bKey := Nat.size (2 * table.length + 1)
  let tab := table ++ [dflt]
  let tableItems : List (List Bool × (β ⊕ ℕ)) :=
    (table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
      [(Nat.bits (2 * table.length), Sum.inl dflt)]
  let queryItems : List (List Bool × (β ⊕ ℕ)) :=
    queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  let qB (t : ℕ) := queries.zipIdx.filter fun p => min p.1 table.length == t
  let bucket (t : ℕ) : List (List Bool × (β ⊕ ℕ)) :=
    (if t ≤ table.length then [(Nat.bits (2 * t), Sum.inl (table.getD t dflt))] else []) ++
      (qB t).map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  have htab_eq : tableItems = tab.zipIdx.map fun p => (Nat.bits (2 * p.2 + 0), Sum.inl p.1) := by
    simp [tableItems, tab, List.zipIdx_append]
  obtain ⟨ht_mod, ht_filt⟩ := zipIdx_tagged_evalBits bKey 0 (by decide) (Sum.inl : β → β ⊕ ℕ) tab
    (by simp only [tab, List.length_append, List.length_singleton]; omega)
  have hsorted : radixSortLSB bKey (tableItems ++ queryItems) =
      (List.range (2 ^ (bKey - 1))).flatMap bucket := by
    rw [radixSortLSB_interleaved_even_odd bKey tableItems queryItems
      (fun p => evalBits bKey p.1 / 2) (fun p => evalBits bKey p.1 / 2)
      (htab_eq ▸ ht_mod) fun p hp => by
        obtain ⟨⟨idx, _⟩, _, rfl⟩ := List.mem_map.mp hp
        have := Nat.min_le_right idx table.length
        rw [evalBits_bits bKey _ (by omega)]
        omega]
    refine List.flatMap_congr fun t _ => congrArg₂ (· ++ ·) ?_ ?_
    · rw [htab_eq, ht_filt t]
      by_cases ht : t ≤ table.length
      · rw [dite_eq_left (by simp only [tab, List.length_append, List.length_singleton]; omega),
          ite_eq_left ht]
        rcases Nat.lt_or_eq_of_le ht with h | rfl
        · simp [tab, List.getElem_append_left h, h]
        · simp [tab, List.getD_eq_getElem?_getD]
      · rw [dite_eq_right (by simp only [tab, List.length_append, List.length_singleton]; omega),
          ite_eq_right ht]
    · rw [List.filter_map]
      exact congrArg (List.map _) <| List.filter_congr fun p _ => by
        have := Nat.min_le_right p.1 table.length
        dsimp only [Function.comp_apply]
        rw [evalBits_bits bKey _ (by omega),
          show (2 * min p.1 table.length + 1) / 2 = min p.1 table.length by omega]
  have hhi_nil : ((List.range (2 ^ (bKey - 1) - (table.length + 1))).map
      (table.length + 1 + ·)).flatMap bucket = [] :=
    List.flatMap_eq_nil_iff.mpr fun t ht => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      dsimp only [bucket]
      rw [ite_eq_right (by omega), List.nil_append, List.map_eq_nil_iff]
      exact List.filter_eq_nil_iff.mpr fun p _ => by
        have := Nat.min_le_right p.1 table.length
        simp only [beq_iff_eq]
        omega
  have hscan : ∀ (cur : β) (ts : List ℕ), (∀ t ∈ ts, t ≤ table.length) →
      gatherScan cur (ts.flatMap bucket) =
        ts.flatMap fun t => (qB t).map fun p => (Nat.bits p.2, table.getD t dflt) := by
    intro cur ts hts
    induction ts generalizing cur with
    | nil => rfl
    | cons t rest ih =>
      have hstep := gatherScan_inl_inr_append cur (table.getD t dflt) (Nat.bits (2 * t))
        ((qB t).map fun p => (Nat.bits (2 * min p.1 table.length + 1), p.2)) (rest.flatMap bucket)
      simp only [List.flatMap_cons, bucket, ite_eq_left (hts t (List.mem_cons_self ..)),
        List.cons_append, List.map_map, Function.comp_def] at hstep ⊢
      exact hstep.trans (congrArg (_ ++ ·)
        (ih (table.getD t dflt) fun u hu => hts u (List.mem_cons_of_mem _ hu)))
  change (radixSortLSB (Nat.size queries.length)
      (gatherScan dflt (radixSortLSB bKey (tableItems ++ queryItems)))).map Prod.snd = _
  rw [hsorted, range_split_add hhalf, List.flatMap_append, hhi_nil, List.append_nil,
    hscan dflt _ fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht),
    radixSortLSB_reassemble_zipIdx queries (fun idx => min idx table.length)
      (fun t => table.getD t dflt) (table.length + 1) (Nat.size queries.length)
      (fun idx _ => Nat.lt_succ_of_le (Nat.min_le_right idx table.length)) (Nat.lt_size_self _).le]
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
      have := ih (next (s, a))
      have := hstep s a
      have := le_listMax (f := fun p => (encI p).length) (List.mem_cons_self (a := a) (l := t))
      have : listMax (fun p => (encI p).length) t ≤
          listMax (fun p => (encI p).length) (a :: t) :=
        listMax_le fun _ hp =>
          le_listMax (f := fun p => (encI p).length) (List.mem_cons_of_mem _ hp)
      omega
  have : listMax (fun p => (encI p).length) (L.take j) ≤ listMax (fun p => (encI p).length) L :=
    listMax_le fun p hp => le_listMax (f := fun p => (encI p).length) (List.mem_of_mem_take hp)
  exact (hrec (L.take j) st).trans (by omega)

private theorem computableInO_streamScan {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → List β} {g : σ × List α → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ p, encList encB (g p) = streamEmit next (fun q => encList encB (emit q)) p.1 p.2)
    (hstep : ∀ s a, (encS (next (s, a))).length ≤ max (encS s).length (encA a).length)
    (dOut : ℕ)
    (hout : (fun p => (encList encB (g p)).length) ≼
      fun p => (p.2.length + 1) *
        ((encS p.1).length + listMax (fun r => (encA r).length) p.2 + 1) ^ dOut) :
    ∃ d, ComputableInOWithOutput g (encProd encS (encList encA)) (encList encB)
      (fun p => (encProd encS (encList encA) p).length +
        (p.2.length + 1) * ((encS p.1).length + listMax (fun r => (encA r).length) p.2 + 1) ^ d)
      (fun p => (encProd encS (encList encA) p).length +
        (p.2.length + 1) *
          ((encS p.1).length + listMax (fun r => (encA r).length) p.2 + 1) ^ d) := by
  let W (p : σ × List α) := (encS p.1).length + listMax (fun r => (encA r).length) p.2
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold (encA := encA) (encS := encS) (encB := encB)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit hg (lMax := W)
    (B := fun p => (p.2.length + 1) * (W p + 1) ^ dOut) 1
    (fun p j _ => (streamState_length_le encS encA hstep _ _ j).trans (by dsimp only [W]; omega))
    (fun p j hj => (le_listMax (f := fun r => (encA r).length) (List.getElem_mem hj)).trans
      (by dsimp only [W]; omega))
    hout
  exact ⟨max d dOut, hsf.weaken (linearPolyBox_exp_le (le_max_left d dOut))
    ((BigOLe.pow_linearPolyBox (by bigO) (le_max_left d dOut)).add
      (BigOLe.mul_pow_linearPolyBox (by bigO) (by bigO) (le_max_right d dOut)))⟩

private theorem computableInO_streamPass_box {ι σ α γ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {E N W : ι → ℕ} {dS dL dp : ℕ} {sFn : ι → σ} {LFn : ι → List α} {pass : σ × List α → γ}
    (hs : ComputableInOWithOutput sFn encIn encS
      (fun q => linearPolyBox (E q) (N q) (W q) dS)
      (fun q => linearPolyBox (E q) (N q) (W q) dS))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun q => linearPolyBox (E q) (N q) (W q) dL)
      (fun q => linearPolyBox (E q) (N q) (W q) dL))
    (hpass : ComputableInOWithOutput pass (encProd encS (encList encA)) encOut
      (fun p => (encProd encS (encList encA) p).length +
        (p.2.length + 1) * ((encS p.1).length + listMax (fun r => (encA r).length) p.2 + 1) ^ dp)
      (fun p => (encProd encS (encList encA) p).length +
        (p.2.length + 1) * ((encS p.1).length + listMax (fun r => (encA r).length) p.2 + 1) ^ dp))
    (hS_w : (fun q => (encS (sFn q)).length) ≼ W)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ r ∈ LFn q, (encA r).length ≤ c * (W q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => pass (sFn q, LFn q)) encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max (max dS dL) dp) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun q => (encProd encS (encList encA) (sFn q, LFn q)).length) ≼
      fun q => linearPolyBox (E q) (N q) (W q) D :=
    (BigOLe.of_le fun q => by enc_len).trans
      (((BigOLe.width_linearPolyBox hS_w hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ hD1).add (BigOLe.const 1 _)))
  have hstep := (linearPolyBox_exp_le (E := E) (N := N) (W := W) (d₁ := max dS dL) (d₂ := D)
    (by omega)).add (hpair.add (BigOLe.mul_pow_linearPolyBox (d₁ := dp) (d₂ := D)
      (hL_len.add (BigOLe.const 1 N))
      ((hS_w.add (BigOLe.listMax_of_mem_le hc)).add (BigOLe.const 1 W)) (by omega)))
  exact ⟨D, (hpass.comp (computableInO_prod_box hs hL)).weaken hstep hstep⟩

private theorem computableInO_comp_polyTime_box {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {E N W : ι → ℕ} {d₁ : ℕ} {g : ι → α} {h : α → γ}
    (hg : ComputableInOWithOutput g encIn encA
      (fun q => linearPolyBox (E q) (N q) (W q) d₁)
      (fun q => linearPolyBox (E q) (N q) (W q) d₁))
    (hh : ComputableInPolyTime h encA encOut)
    (hbound : (fun q => (encA (g q)).length) ≼ W) :
    ∃ d, ComputableInOWithOutput (fun q => h (g q)) encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  obtain ⟨d₂, _, hdeg⟩ := hh.exists_degree
  exact ⟨_, computableInO_comp_polyBox hg hdeg.inO (hbound.add (BigOLe.const 1 W))⟩

private theorem computableInO_gatherScan {β : Type} (encB : β ↪ List Bool) :
    ∃ dg, ComputableInOWithOutput (fun p : β × List (List Bool × (β ⊕ ℕ)) => gatherScan p.1 p.2)
      (encProd encB (encList (encProd encBits (encSum encB encNat))))
      (encList (encProd encBits encB))
      (fun p => (encProd encB (encList (encProd encBits (encSum encB encNat))) p).length +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg)
      (fun p => (encProd encB (encList (encProd encBits (encSum encB encNat))) p).length +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg) :=
  computableInO_streamScan
    (next := fun p : β × (List Bool × (β ⊕ ℕ)) => p.2.2.elim id fun _ => p.1)
    (emit := fun p => p.2.2.elim (fun _ => []) fun q => [(Nat.bits q, p.1)])
    (by polytime) (by polytime) (fun p => gatherScan_streamEmit encB p.1 p.2)
    (fun s a => by
      rcases a with ⟨k, v | q⟩
      · enc_len [Sum.elim_inl, id_eq]
      · simp only [Sum.elim_inr]
        exact le_max_left _ _) 1
    ⟨7, fun p => by
      have hlen := length_encList_le (encProd encBits encB) (gatherScan p.1 p.2) fun r hr =>
        gatherScan_mem_enc_len encB (Nat.le_add_right _ _)
          (fun _ hx =>
            (le_listMax (f := fun r => (encProd encBits (encSum encB encNat) r).length) hx).trans
              (Nat.le_add_left _ _)) hr
      have := (gatherScan_bounds p.1 p.2).1
      dsimp only
      rw [pow_one]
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
  simp only [gatherTagged, List.length_append, List.length_map, List.length_zipIdx,
    List.length_singleton]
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
  dsimp only [gatherTagged] at hp
  rcases List.mem_append.mp hp with ht | hq
  · rcases List.mem_append.mp ht with ht' | ht'
    · obtain ⟨⟨b, t⟩, hmem, rfl⟩ := List.mem_map.mp ht'
      have : t < q.src.table.length := by simpa using List.snd_lt_of_mem_zipIdx hmem
      have : (encB b).length ≤ listMax (fun b => (encB b).length) q.src.table :=
        le_listMax (f := fun b => (encB b).length) (List.fst_mem_of_mem_zipIdx hmem)
      exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 0) (by omega) (by omega)
        (by dsimp only [Sum.elim]; omega)).trans (by omega)
    · rcases List.mem_singleton.mp ht' with rfl
      exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 0) (by omega) (by omega)
        (by dsimp only [Sum.elim]; omega)).trans (by omega)
  · obtain ⟨⟨idx, i⟩, hi, rfl⟩ := List.mem_map.mp hq
    have : i < q.queries.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    have := Nat.min_le_right idx q.src.table.length
    have := length_encNat_le_log2 (by omega : i ≤ n + 1)
    exact (length_encTagged_le encB encNat (n := n) (w := w) (c := 1) (by omega) (by omega)
      (by dsimp only [Sum.elim]; omega)).trans (by omega)

private theorem gatherBox_dflt {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.src.dflt) (encGatherInput β encB) encB
      (gatherBox encB 1) (gatherBox encB 1) :=
  ((encGatherTable_dflt_inO β encB).comp_linear (encGatherInput_src_inO β encB)).weaken
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem gatherBox_table {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.src.table) (encGatherInput β encB)
      (encList encB) (gatherBox encB 1) (gatherBox encB 1) :=
  ((encGatherTable_table_inO β encB).comp_linear (encGatherInput_src_inO β encB)).weaken
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem gatherBox_queries {β : Type} (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun q : GatherInput β => q.queries) (encGatherInput β encB)
      (encList encNat) (gatherBox encB 1) (gatherBox encB 1) :=
  (encGatherInput_queries_inO β encB).weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem computableInO_zipIdx_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {N W : ι → ℕ} {proj : ι → List α}
    (hproj : ComputableInOWithOutput proj encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1))
    (henc : ∀ q, (encList encA (proj q)).length ≤ (encIn q).length)
    (hlen : ∀ q, (proj q).length ≤ N q)
    (hW : ∀ q, Nat.log2 (N q + 1) + listMax (fun a => (encA a).length) (proj q) ≤ W q) :
    ∃ d, ComputableInOWithOutput (fun q => (proj q).zipIdx) encIn (encList (encProd encA encNat))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d) := by
  obtain ⟨d, hf⟩ := computableInO_listZipIdx encA
  have hstep : (fun q => linearPolyBox (encIn q).length (N q) (W q) 1 +
      ((encList encA (proj q)).length + ((proj q).length + 1) *
        (Nat.log2 ((proj q).length + 1) + listMax (fun a => (encA a).length) (proj q) + 1) ^ d)) ≼
      fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1) :=
    (linearPolyBox_exp_le (le_max_right d 1)).add
      (((BigOLe.of_le henc).trans BigOLe.linearPolyBox_base).add
        (BigOLe.mul_pow_linearPolyBox
          ⟨1, fun q => by dsimp only; have := hlen q; omega⟩
          ⟨1, fun q => by
            dsimp only
            have := log2_mono (by have := hlen q; omega : (proj q).length + 1 ≤ N q + 1)
            have := hW q; omega⟩
          (le_max_left d 1)))
  exact ⟨max d 1, (hf.comp hproj).weaken hstep hstep⟩

private theorem computableInO_zipIdxMap_box {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {N W : ι → ℕ} {proj : ι → List α} {f : α × ℕ → γ}
    (hproj : ComputableInOWithOutput proj encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1))
    (hf : ComputableInPolyTime f (encProd encA encNat) encOut)
    (henc : ∀ q, (encList encA (proj q)).length ≤ (encIn q).length)
    (hlen : ∀ q, (proj q).length ≤ N q)
    (hW : ∀ q, Nat.log2 (N q + 1) + listMax (fun a => (encA a).length) (proj q) ≤ W q) :
    ∃ d, ComputableInOWithOutput (fun q => (proj q).zipIdx.map f) encIn (encList encOut)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d) := by
  obtain ⟨dz, hz⟩ := computableInO_zipIdx_box hproj henc hlen hW
  exact computableInO_streamMap_box hz hf
    (BigOLe.of_le fun q => by rw [List.length_zipIdx]; exact hlen q)
    ⟨2, fun q p hp => (mem_zipIdx_encPair_length_le encA hp (hlen q) (hW q)).trans (by omega)⟩

private theorem computableInO_gatherTagged {β : Type} (encB : β ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (gatherTagged (β := β)) (encGatherInput β encB)
      (encList (encProd encBits (encSum encB encNat)))
      (gatherBox encB d) (gatherBox encB d) := by
  let encItem := encProd encBits (encSum encB encNat)
  have htlen : ComputableInOWithOutput (fun q : GatherInput β => q.src.table.length)
      (encGatherInput β encB) encNat (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (gatherBox_table encB)
  obtain ⟨dmt, hmt⟩ := computableInO_zipIdxMap_box (gatherBox_table encB)
    (f := fun p : β × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : β ⊕ ℕ)))
    ((natBits.comp (by fun_prop)).prod ((sumInl encB encNat).comp (fst encB encNat)))
    (fun _ => by
      enc_len [encGatherInput_apply, encGatherInputFields, encGatherTable_apply,
        encGatherTableFields])
    (fun _ => Nat.le_add_right _ _) (fun _ => by omega)
  obtain ⟨dsent, hsent⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box htlen (gatherBox_dflt encB))
    (((natBits.comp (by fun_prop)).prod ((sumInl encB encNat).comp (snd encNat encB))).cons'
      (const []) : ComputableInPolyTime
      (fun p : ℕ × β => [(Nat.bits (2 * p.1), (Sum.inl p.2 : β ⊕ ℕ))])
      (encProd encNat encB) (encList encItem))
    ⟨4, fun q => by
      have := length_encNat_le_log2
        (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)
      enc_len⟩
  obtain ⟨dzq, hzq⟩ := computableInO_zipIdx_box (gatherBox_queries encB)
    (fun _ => by enc_len [encGatherInput_apply, encGatherInputFields])
    (fun _ => Nat.le_add_left _ _) (fun _ => by omega)
  obtain ⟨dmq, hmq_raw⟩ := computableInO_streamMapWith _
    (((natBits.comp (binary_add' (binary_mul' (const 2)
      (binary_min' ((fst _ _).comp (snd _ _)) (fst _ _))) (const 1))).prod
      ((sumInr encB encNat).comp ((snd _ _).comp (snd _ _)))) :
      ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => (Nat.bits (2 * min p.2.1 p.1 + 1), (Sum.inr p.2.2 : β ⊕ ℕ)))
        (encProd encNat (encProd encNat encNat)) encItem)
  obtain ⟨d_q, hmq⟩ := computableInO_streamPass_box htlen hzq hmq_raw
    ⟨2, fun q => (length_encNat_le_log2
      (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)).trans
      (by dsimp only; omega)⟩
    (BigOLe.of_le fun _ => by rw [List.length_zipIdx]; exact Nat.le_add_left _ _)
    ⟨2, fun q p hp => by
      rw [Nat.mul_add, mul_one]
      exact mem_zipIdx_encPair_length_le encNat hp
        (Nat.le_add_left q.queries.length q.src.table.length) (by omega)⟩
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
  let W (q : GatherInput β) :=
    Nat.log2 (q.src.table.length + q.queries.length + 1) + (encB q.src.dflt).length +
      listMax (fun b => (encB b).length) q.src.table +
      listMax (fun i => (encNat i).length) q.queries
  have htlen : ComputableInOWithOutput (fun q : GatherInput β => q.src.table.length) encIn encNat
      (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (gatherBox_table encB)
  have hqlen : ComputableInOWithOutput (fun q : GatherInput β => q.queries.length) encIn encNat
      (gatherBox encB 1) (gatherBox encB 1) :=
    (ComputableInOWithOutput.listLengthBin encNat).comp_linear (gatherBox_queries encB)
  obtain ⟨dbk, hbkey⟩ := computableInO_comp_polyTime_box htlen
    (h := fun t : ℕ => Nat.size (2 * t + 1))
    (unary_to_binary.comp (binary_size.comp (by fun_prop)))
    ⟨2, fun q => (length_encNat_le_log2
      (by omega : q.src.table.length ≤ q.src.table.length + q.queries.length + 1)).trans
      (by dsimp only; omega)⟩
  obtain ⟨dbq, hbq⟩ := computableInO_comp_polyTime_box hqlen
    (by polytime : ComputableInPolyTime Nat.size encNat encNat)
    ⟨2, fun q => (length_encNat_le_log2
      (by omega : q.queries.length ≤ q.src.table.length + q.queries.length + 1)).trans
      (by dsimp only; omega)⟩
  obtain ⟨dtag, htag⟩ := computableInO_gatherTagged encB
  obtain ⟨d_s1, _, hsort1⟩ := computableInO_radixSortLSB_box hbkey htag (BigOLe.refl _)
    ⟨3, fun q => (nat_size_two_mul_add_one_le (n := q.src.table.length + q.queries.length)
      (by omega)).trans (by dsimp only; omega)⟩
    (BigOLe.of_le_linear 1 1 fun q => by rw [gatherTagged_len, one_mul])
    ⟨8, fun q r hr => (gatherTagged_mem_len encB q hr).trans (by omega)⟩
  let sorted (q : GatherInput β) :=
    radixSortLSB (Nat.size (2 * q.src.table.length + 1)) (gatherTagged q)
  have hlen_sort (q : GatherInput β) :
      (sorted q).length = q.src.table.length + q.queries.length + 1 :=
    (perm_radixSortLSB _ _).length_eq.trans (gatherTagged_len q)
  have hsm (q : GatherInput β) {r} (hr : r ∈ sorted q) : (encItem r).length ≤ 8 * (W q + 1) :=
    (gatherTagged_mem_len encB q ((perm_radixSortLSB _ _).mem_iff.mp hr)).trans
      (by dsimp only [W]; omega)
  obtain ⟨dg, hgsf⟩ := computableInO_gatherScan encB
  obtain ⟨d_mat, hmat⟩ := computableInO_streamPass_box (gatherBox_dflt encB) hsort1 hgsf
    (BigOLe.of_le fun _ => by omega)
    (BigOLe.of_le_linear 1 1 fun q => by rw [hlen_sort q, one_mul])
    ⟨8, fun q _ hr => hsm q hr⟩
  let matched (q : GatherInput β) := gatherScan q.src.dflt (sorted q)
  have hM_mat (q : GatherInput β) (r : List Bool × β) (hr : r ∈ matched q) :
      (encProd encBits encB r).length ≤ 25 * (W q + 1) :=
    (gatherScan_mem_enc_len encB (by dsimp only [W]; omega) (fun _ hp => hsm q hp) hr).trans
      (by omega)
  have hlen_mat (q : GatherInput β) :
      (matched q).length ≤ q.src.table.length + q.queries.length + 1 :=
    ((gatherScan_bounds _ _).1).trans (hlen_sort q).le
  obtain ⟨d_s2, _, hsort2⟩ := computableInO_radixSortLSB_box hbq hmat (BigOLe.refl _)
    ⟨2, fun q => (nat_size_two_mul_add_one_le (n := q.src.table.length + q.queries.length)
      (by omega)).trans (by dsimp only; omega)⟩
    (BigOLe.of_le_linear 1 1 fun q => by simpa [one_mul] using hlen_mat q)
    ⟨25, hM_mat⟩
  obtain ⟨D, hstrip⟩ := computableInO_streamMap_box hsort2 (snd encBits encB)
    (BigOLe.of_le_linear 1 1 fun q => by
      simpa [one_mul, (perm_radixSortLSB _ _).length_eq] using hlen_mat q)
    ⟨25, fun q r hr => hM_mat q r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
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
      exact ⟨a', b', ha'.elim (fun h => by cases h; exact Or.inr ⟨k, List.mem_cons_self ..⟩)
          fun ⟨k'', h''⟩ => Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩,
        ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
    · obtain ⟨hl, hm⟩ := ih none
      cases st with
      | none =>
        refine ⟨by simp only [zipScan, List.length_cons]; omega, fun c hc => ?_⟩
        obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
        exact ⟨a', b', ha'.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩,
          ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
      | some a0 =>
        refine ⟨by simpa only [zipScan, List.length_cons] using Nat.succ_le_succ hl, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨a0, b, Or.inl rfl, ⟨k, List.mem_cons_self ..⟩, rfl⟩
        · obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
          exact ⟨a', b', ha'.elim (fun h => by cases h)
              fun ⟨k'', h''⟩ => Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩,
            ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩

private def zipWithImpl {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) : List γ :=
  let aItems : List (List Bool × (α ⊕ β)) :=
    xs.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)
  let bItems : List (List Bool × (α ⊕ β)) :=
    ys.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1)
  let sorted := radixSortLSB (Nat.size (2 * (xs.length + ys.length) + 1)) (aItems ++ bItems)
  zipScan f none sorted

private theorem zipWithImpl_eq {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) :
    zipWithImpl f xs ys = List.zipWith (Function.curry f) xs ys := by
  obtain ⟨hhalf, hlt_b⟩ := size_two_mul_add_one_half (xs.length + ys.length)
  set bKey := Nat.size (2 * (xs.length + ys.length) + 1)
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
  rw [hsorted, range_split_add (by omega : m ≤ 2 ^ (bKey - 1)), List.flatMap_append,
    hprefix (List.range m) fun _ hi => List.mem_range.mp hi]
  exact List.ext_getElem (by simp [m]) fun _ _ _ => by simp [Function.curry]

private theorem computableInO_zipScan {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    ∃ dz,
      ComputableInOWithOutput (fun p : Option α × List (List Bool × (α ⊕ β)) => zipScan f p.1 p.2)
      (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))))
      (encList encC)
      (fun p => (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))) p).length +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz)
      (fun p => (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))) p).length +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz) := by
  let encItem := encProd encBits (encSum encA encB)
  obtain ⟨df_out, _, hdeg_f⟩ := hf.exists_degree
  obtain ⟨cf_out, hcf_out⟩ := hdeg_f.inO.length_le
  refine computableInO_streamScan
    (next := fun p : Option α × (List Bool × (α ⊕ β)) => p.2.2.elim some fun _ => none)
    (emit := fun p => p.2.2.elim (fun _ => []) fun b => p.1.elim [] fun a => [f (a, b)])
    (by polytime) (by polytime) (fun p => zipScan_streamEmit encC f p.1 p.2)
    (fun _ p => by rcases p with ⟨k, a | b⟩ <;> enc_len [Sum.elim_inl, Sum.elim_inr]) df_out
    ⟨4 * cf_out * 3 ^ df_out + 2, fun p => ?_⟩
  set lMaxZ := (encOption encA p.1).length + listMax (fun r => (encItem r).length) p.2
  obtain ⟨hl, hm⟩ := zipScan_bounds f p.1 p.2
  have hitem_le : ∀ r ∈ p.2,
      r.2.elim (fun a => (encA a).length) (fun b => (encB b).length) ≤ lMaxZ := by
    rintro ⟨k, a | b⟩ hr <;>
      (have h1 := le_listMax (f := fun r => (encItem r).length) hr
       enc_len [encItem, lMaxZ, Sum.elim] at h1 ⊢)
  have hmem : ∀ c ∈ zipScan f p.1 p.2,
      (encC c).length ≤ 2 * cf_out * 3 ^ df_out * (lMaxZ + 1) ^ df_out := fun c hc => by
    obtain ⟨a, b, ha, ⟨k', hb⟩, rfl⟩ := hm c hc
    have ha_le : (encA a).length ≤ lMaxZ :=
      ha.elim (fun heq => by enc_len [lMaxZ, heq]) fun ⟨k, h⟩ => hitem_le (k, Sum.inl a) h
    have hb_le : (encB b).length ≤ lMaxZ := hitem_le (k', Sum.inr b) hb
    have hp : ((encProd encA encB (a, b)).length + 1) ^ df_out ≤
        3 ^ df_out * (lMaxZ + 1) ^ df_out :=
      (Nat.pow_le_pow_left (by enc_len) df_out).trans_eq (Nat.mul_pow _ _ _)
    have h1 := (hcf_out (a, b)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp 1))
    have hpos : 1 ≤ 3 ^ df_out * (lMaxZ + 1) ^ df_out :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    nlinarith
  have hlen := (length_encList_le encC (zipScan f p.1 p.2) hmem).trans (Nat.mul_le_mul_right _ hl)
  have hpos : 1 ≤ (lMaxZ + 1) ^ df_out := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcoef : 2 * (2 * cf_out * 3 ^ df_out * (lMaxZ + 1) ^ df_out) + 1 ≤
      (4 * cf_out * 3 ^ df_out + 2) * (lMaxZ + 1) ^ df_out := by nlinarith
  exact ((hlen.trans (Nat.mul_le_mul_left _ hcoef)).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_succ _)))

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
  set n := q.1.length + q.2.length
  set w := Nat.log2 (n + 1) +
    listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2
  rcases List.mem_append.mp hp with ha | hb
  · obtain ⟨⟨a, i⟩, hi, rfl⟩ := List.mem_map.mp ha
    have : i < q.1.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    exact length_encTagged_le encA encB (n := n) (w := w) (c := 0) (by omega) (by omega)
      ((le_listMax (f := fun a => (encA a).length) (List.fst_mem_of_mem_zipIdx hi)).trans
        (by omega))
  · obtain ⟨⟨b, i⟩, hi, rfl⟩ := List.mem_map.mp hb
    have : i < q.2.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    exact length_encTagged_le encA encB (n := n) (w := w) (c := 0) (by omega) (by omega)
      ((le_listMax (f := fun b => (encB b).length) (List.fst_mem_of_mem_zipIdx hi)).trans
        (by omega))

private theorem zipBox_fst {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInOWithOutput (Prod.fst : List α × List β → List α)
      (encProd (encList encA) (encList encB)) (encList encA)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInOWithOutput.fst _ _).weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem zipBox_snd {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInOWithOutput (Prod.snd : List α × List β → List β)
      (encProd (encList encA) (encList encB)) (encList encB)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInOWithOutput.snd _ _).weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem computableInO_zipTagged {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ∃ d, ComputableInOWithOutput (zipTagged (α := α) (β := β))
      (encProd (encList encA) (encList encB))
      (encList (encProd encBits (encSum encA encB)))
      (zipBox encA encB d) (zipBox encA encB d) := by
  obtain ⟨dma, hma⟩ := computableInO_zipIdxMap_box (zipBox_fst encA encB)
    (f := fun p : α × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInl encA encB).comp (fst _ _)))
    (fun q => by enc_len) (fun _ => by omega) (fun _ => by omega)
  obtain ⟨dmb, hmb⟩ := computableInO_zipIdxMap_box (zipBox_snd encA encB)
    (f := fun p : β × ℕ => (Nat.bits (2 * p.2 + 1), (Sum.inr p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInr encA encB).comp (fst _ _)))
    (fun q => by enc_len) (fun _ => by omega) (fun _ => by omega)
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
  have hal : ComputableInOWithOutput (fun q : List α × List β => q.1.length) encIn encNat
      (zipBox encA encB 1) (zipBox encA encB 1) :=
    (ComputableInOWithOutput.listLengthBin encA).comp_linear (zipBox_fst encA encB)
  have hbl : ComputableInOWithOutput (fun q : List α × List β => q.2.length) encIn encNat
      (zipBox encA encB 1) (zipBox encA encB 1) :=
    (ComputableInOWithOutput.listLengthBin encB).comp_linear (zipBox_snd encA encB)
  obtain ⟨dbk, hbkey⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hal hbl)
    (h := fun p : ℕ × ℕ => Nat.size (2 * (p.1 + p.2) + 1))
    (unary_to_binary.comp (binary_size.comp (by fun_prop)))
    ⟨5, fun q => by
      have h1 := length_encNat_le_log2 (by omega : q.1.length ≤ q.1.length + q.2.length + 1)
      have h2 := length_encNat_le_log2 (by omega : q.2.length ≤ q.1.length + q.2.length + 1)
      enc_len⟩
  obtain ⟨dtag, htag⟩ := computableInO_zipTagged encA encB
  obtain ⟨d_s, _, hsort⟩ := computableInO_radixSortLSB_box hbkey htag (BigOLe.refl _)
    ⟨3, fun q => by
      have := nat_size_two_mul_add_one_le (n := q.1.length + q.2.length)
        (by omega : 2 * (q.1.length + q.2.length) + 1 ≤ 2 * (q.1.length + q.2.length + 1))
      dsimp only; omega⟩
    (BigOLe.of_le fun q => by rw [zipTagged_len])
    ⟨6, fun q r hr => (zipTagged_mem_len encA encB q hr).trans (by omega)⟩
  obtain ⟨dz, hzsf⟩ := computableInO_zipScan f hf
  have hnone : ComputableInOWithOutput (fun _ : List α × List β => (none : Option α))
      encIn (encOption encA) (zipBox encA encB 1) (zipBox encA encB 1) :=
    (ComputableInOWithOutput.constZero none).weaken BigOLe.linearPolyBox_base
      (BigOLe.of_le fun _ => Nat.zero_le _)
  obtain ⟨D, hres⟩ := computableInO_streamPass_box hnone hsort hzsf (BigOLe.const _ _)
    (BigOLe.of_le fun q => by rw [(perm_radixSortLSB _ _).length_eq, zipTagged_len])
    ⟨6, fun q r hr =>
      (zipTagged_mem_len encA encB q ((perm_radixSortLSB _ _).mem_iff.mp hr)).trans (by omega)⟩
  exact ⟨D, hres.of_enc_eq fun q => congrArg (encList encC) (zipWithImpl_eq f q.1 q.2).symm⟩

end Turing.MultiTapeTM
