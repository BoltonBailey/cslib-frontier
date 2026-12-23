/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Forms
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Self-Clocked Growth, Polynomial-Time `slowInverse`, and `BlockInfinitelyOften`

This module formalizes self-clocked total growth functions (`IsTotalGrowthDesc`, `TotalGrowthDesc`,
`clockedGrowth`), their unary polynomial-time computable slow inverse (`slowInverse`, Galois
characterization `lt_slowInverse_iff_clockedGrowth_le`), arbitrary computable and exponential
self-clocked growth constructions (`exists_totalGrowthDesc_of_isComputable`,
`exists_expGrowthDesc`), and massive-interval `BlockInfinitelyOften` closure properties
(`BlockInfinitelyOften.mem_infinitelyOften`, `BlockInfinitelyOften.polyTimeReducible_subinterval`,
`mem_NP_subinterval_of_SAT_blockIO`).
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Cslib.Logic.PL Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Self-clocked growth functions and polynomial-time `slowInverse` -/

/-- A machine description `d` is a total growth description when it halts on every binary-encoded
natural number `k`. -/
@[expose] def IsTotalGrowthDesc (d : Universal.Desc) : Prop :=
  ∀ k : ℕ, ∃ t o, Universal.runWord d (encNat k) t = some o

private def haltsWithin (d : Universal.Desc) (j bound : ℕ) : Bool :=
  (Universal.runWord d (encNat j) bound).elim false fun o =>
    decide (Decoder.nat.decode o + j + 1 ≤ bound)

@[local grind =]
private theorem haltsWithin_eq_true_iff {d : Universal.Desc} {j bound : ℕ} :
    haltsWithin d j bound = true ↔
      ∃ o, Universal.runWord d (encNat j) bound = some o ∧
        Decoder.nat.decode o + j + 1 ≤ bound := by
  unfold haltsWithin
  cases Universal.runWord d (encNat j) bound <;> simp

private theorem haltsWithin_mono {d : Universal.Desc} {j b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : haltsWithin d j b₁ = true) :
    haltsWithin d j b₂ = true :=
  let ⟨o, hrun, _⟩ := haltsWithin_eq_true_iff.mp h
  haltsWithin_eq_true_iff.mpr ⟨o, Universal.runWord_mono hb hrun, by omega⟩

private def fitsClocked (d : Universal.Desc) (k n : ℕ) : Bool :=
  (List.range (k + 1)).all fun j =>
    decide (k - j + 1 ≤ n) && haltsWithin d j (n - (k - j + 1))

@[local grind =]
private theorem fitsClocked_eq_true_iff {d : Universal.Desc} {k n : ℕ} :
    fitsClocked d k n = true ↔
      ∀ j ≤ k, k - j + 1 ≤ n ∧ haltsWithin d j (n - (k - j + 1)) = true := by
  simp only [fitsClocked, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, decide_eq_true_eq]

private theorem fitsClocked_anti_left {d : Universal.Desc} {k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) (h : fitsClocked d k₂ n = true) :
    fitsClocked d k₁ n = true :=
  fitsClocked_eq_true_iff.mpr fun j hj =>
    let ⟨_, hhw⟩ := (fitsClocked_eq_true_iff.mp h) j (hj.trans hk)
    ⟨by omega, haltsWithin_mono (by omega) hhw⟩

private theorem exists_fitsClocked {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    ∃ n : ℕ, fitsClocked d k n = true := by
  choose t o hrun using htot
  let f := fun j => max (t j) (Decoder.nat.decode (o j) + j + 1)
  let M := (Finset.range (k + 1)).sup f
  refine ⟨M + k + 1, fitsClocked_eq_true_iff.mpr fun j hj => ?_⟩
  have hle : f j ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  dsimp only [f] at hle
  exact ⟨by omega, haltsWithin_eq_true_iff.mpr
    ⟨o j, Universal.runWord_mono (by omega) (hrun j), by omega⟩⟩

/-- The strictly increasing self-clocked growth function `H̃(k)` of a total machine description `d`:
the least `n` such that for every `j ≤ k`, `d` halts on `encNat j` within `n - (k - j + 1)` steps
emitting `o` with `Decoder.nat.decode o + k + 2 ≤ n`. -/
noncomputable def clockedGrowth (d : Universal.Desc) (htot : IsTotalGrowthDesc d) (k : ℕ) : ℕ :=
  Nat.find (exists_fitsClocked htot k)

private theorem fitsClocked_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    (k : ℕ) : fitsClocked d k (clockedGrowth d htot k) = true :=
  Nat.find_spec (exists_fitsClocked htot k)

@[local grind =]
private theorem clockedGrowth_le_iff {d : Universal.Desc} (htot : IsTotalGrowthDesc d) {k n : ℕ} :
    clockedGrowth d htot k ≤ n ↔ fitsClocked d k n = true :=
  ⟨fun h => fitsClocked_eq_true_iff.mpr fun j hj =>
      let ⟨_, hhw⟩ := (fitsClocked_eq_true_iff.mp (fitsClocked_clockedGrowth htot k)) j hj
      ⟨by omega, haltsWithin_mono (by omega) hhw⟩,
   fun h => Nat.find_min' (exists_fitsClocked htot k) h⟩

/-- Threshold characterization of `clockedGrowth d htot k ≤ n` in terms of `Universal.runWord`. -/
theorem clockedGrowth_le_iff_forall_runWord {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k n : ℕ} :
    clockedGrowth d htot k ≤ n ↔
      ∀ j ≤ k, ∃ o, Universal.runWord d (encNat j) (n - (k - j + 1)) = some o ∧
        Decoder.nat.decode o + k + 2 ≤ n := by
  rw [clockedGrowth_le_iff htot, fitsClocked_eq_true_iff]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [haltsWithin_eq_true_iff]
  exact ⟨fun ⟨_, o, hrun, hb⟩ => ⟨o, hrun, by omega⟩,
    fun ⟨o, hrun, hb⟩ => ⟨by omega, o, hrun, by omega⟩⟩

/-- `clockedGrowth d htot` is strictly increasing. -/
theorem strictMono_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) :
    StrictMono (clockedGrowth d htot) :=
  strictMono_nat_of_lt_succ fun k => by
    have h := fitsClocked_eq_true_iff.mp (fitsClocked_clockedGrowth htot (k + 1))
    have h0 := (h 0 (Nat.zero_le _)).1
    have hle : clockedGrowth d htot k ≤ clockedGrowth d htot (k + 1) - 1 :=
      (clockedGrowth_le_iff htot).mpr <| fitsClocked_eq_true_iff.mpr fun j hj =>
        let ⟨_, hhw⟩ := h j (Nat.le_succ_of_le hj)
        ⟨by omega, (show clockedGrowth d htot (k + 1) - 1 - (k - j + 1) =
          clockedGrowth d htot (k + 1) - (k + 1 - j + 1) by omega) ▸ hhw⟩
    omega

/-- Every `clockedGrowth d htot k` is at least `k + 2`. -/
theorem add_two_le_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    k + 2 ≤ clockedGrowth d htot k := by
  have hfit := (fitsClocked_eq_true_iff.mp (fitsClocked_clockedGrowth htot k)) 0 (Nat.zero_le k)
  obtain ⟨_, _, _⟩ := haltsWithin_eq_true_iff.mp hfit.2
  omega

scoped grind_pattern add_two_le_clockedGrowth => clockedGrowth d htot k

/-- `clockedGrowth d htot k ≤ clockedGrowth d htot (clockedGrowth d htot k)` for every `k`. -/
theorem clockedGrowth_le_self_comp {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    clockedGrowth d htot k ≤ clockedGrowth d htot (clockedGrowth d htot k) :=
  (strictMono_clockedGrowth htot).id_le (clockedGrowth d htot k)

scoped grind_pattern clockedGrowth_le_self_comp => clockedGrowth d htot k

/-- `clockedGrowth d htot k` dominates the decoded output of `d` on `encNat k` plus `k + 2`. -/
theorem clockedGrowth_ge_decoded_output {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k t : ℕ} {o : List Bool} (hrun : Universal.runWord d (encNat k) t = some o) :
    Decoder.nat.decode o + k + 2 ≤ clockedGrowth d htot k := by
  have hfit := (fitsClocked_eq_true_iff.mp (fitsClocked_clockedGrowth htot k)) k le_rfl
  obtain ⟨o', hrun', hle'⟩ := haltsWithin_eq_true_iff.mp hfit.2
  have ho : o = o' := Option.some.inj
    ((Universal.runWord_mono (le_max_left t _) hrun).symm.trans
      (Universal.runWord_mono (le_max_right t _) hrun'))
  subst ho
  omega

/-- The slow inverse of `clockedGrowth d`: counts the indices `k < n` whose self-clocked prefix
budget fits within `n`. Equals `0` below `clockedGrowth d htot 0` and `k + 1` at
`n = clockedGrowth d htot k`. -/
def slowInverse (d : Universal.Desc) (n : ℕ) : ℕ :=
  (List.range n).countP (fun k => fitsClocked d k n)

/-- At length `0`, `slowInverse d 0 = 0`. -/
@[simp, scoped grind =]
theorem slowInverse_zero (d : Universal.Desc) : slowInverse d 0 = 0 := by rfl

/-- `slowInverse d n` never exceeds `n`. -/
theorem slowInverse_le_self (d : Universal.Desc) (n : ℕ) : slowInverse d n ≤ n := by
  simpa only [slowInverse, List.length_range] using
    List.countP_le_length (p := fun k => fitsClocked d k n) (l := List.range n)

scoped grind_pattern slowInverse_le_self => slowInverse d n

private theorem countP_range_of_downward {p : ℕ → Bool} {n m : ℕ}
    (hm : m ≤ n) (hanti : ∀ a b, a ≤ b → p b = true → p a = true) :
    ((List.range n).countP p ≥ m ↔ ∀ j < m, p j = true) := by
  have hsplit (a : ℕ) (ha : a ≤ n) :
      List.range n = List.range a ++ (List.range (n - a)).map (a + ·) := by
    rw [← List.range_add, Nat.add_sub_cancel' ha]
  refine ⟨fun hge j hj => by_contra fun hfalse => ?_, fun hall => ?_⟩
  · have hzero : ((List.range (n - j)).map (j + ·)).countP p = 0 :=
      List.countP_eq_zero.mpr fun _ hx hpx => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
        exact hfalse (hanti j (j + r) (Nat.le_add_right j r) hpx)
    have hle : (List.range n).countP p ≤ j := by
      rw [hsplit j (by omega), List.countP_append, hzero, Nat.add_zero]
      simpa only [List.length_range] using List.countP_le_length (p := p) (l := List.range j)
    omega
  · rw [hsplit m hm, List.countP_append,
      List.countP_eq_length.mpr fun x hx => hall x (List.mem_range.mp hx), List.length_range]
    omega

/-- Galois connection between `slowInverse` and `clockedGrowth`:
`k < slowInverse d n ↔ clockedGrowth d htot k ≤ n`. -/
@[scoped grind =_]
theorem lt_slowInverse_iff_clockedGrowth_le {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k n : ℕ} :
    k < slowInverse d n ↔ clockedGrowth d htot k ≤ n := by
  refine ⟨fun hlt => (clockedGrowth_le_iff htot).mpr <|
      (countP_range_of_downward (by have := slowInverse_le_self d n; omega)
        fun _ _ => fitsClocked_anti_left).mp hlt k (Nat.lt_succ_self k),
    fun hle => (countP_range_of_downward (by grind : k + 1 ≤ n)
        fun _ _ => fitsClocked_anti_left).mpr fun j hj =>
      fitsClocked_anti_left (Nat.lt_succ_iff.mp hj) ((clockedGrowth_le_iff htot).mp hle)⟩

/-- Evaluating `slowInverse d` at `clockedGrowth d htot k` returns `k + 1`. -/
@[simp, scoped grind =]
theorem slowInverse_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    slowInverse d (clockedGrowth d htot k) = k + 1 := by
  have h1 : k < slowInverse d (clockedGrowth d htot k) :=
    (lt_slowInverse_iff_clockedGrowth_le htot).mpr le_rfl
  have h2 : ¬ (k + 1 < slowInverse d (clockedGrowth d htot k)) := by
    rw [lt_slowInverse_iff_clockedGrowth_le htot]
    exact not_le.mpr (strictMono_clockedGrowth htot (Nat.lt_succ_self k))
  omega

private theorem computableInPolyTime_fitsClocked (d : Universal.Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fitsClocked d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => haltsWithin d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => encNat p.1)
        (encProd encUnary encUnary) encBits := encoding_comp (by polytime)
    have _ := Decoder.nat.computableInPolyTime
    polytime [haltsWithin]
  polytime [fitsClocked]

/-- `slowInverse d` is computable in polynomial time with both input and output in unary `encUnary`
(with no totality assumption on `d` needed for the polynomial-time certificate). -/
theorem computableInPolyTime_slowInverse (d : Universal.Desc) :
    ComputableInPolyTime (slowInverse d) encUnary encUnary := by
  have _ := computableInPolyTime_fitsClocked d
  polytime [slowInverse]

/-- `clockedGrowth d htot` is computable in unary `encUnary` (by linear search via
`exists_unboundedSearch`). -/
theorem isComputable_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) :
    IsComputable (clockedGrowth d htot) encUnary encUnary :=
  isComputable_of_first_unboundedSearch
    (g := fun k n => if fitsClocked d k n then some n else none)
    ((computableInPolyTime_fitsClocked d).ite'
      ((optionSome encUnary).comp (snd encUnary encUnary)) (.const none))
    fun k => ⟨clockedGrowth d htot k, fun s hs => by
        simp [Bool.eq_false_iff.mpr fun h =>
          Nat.not_lt_of_ge ((clockedGrowth_le_iff htot).mpr h) hs],
      by simp [fitsClocked_clockedGrowth htot k]⟩

/-- Every computable function `f : ℕ → ℕ` on binary encodings is dominated by `clockedGrowth d htot`
for a total universal machine description `d` satisfying `f k + k + 2 ≤ clockedGrowth d htot k` for
every `k : ℕ`. -/
theorem exists_totalGrowthDesc_of_isComputable {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    ∃ (d : Universal.Desc) (htot : IsTotalGrowthDesc d),
      ∀ k : ℕ, f k + k + 2 ≤ clockedGrowth d htot k := by
  obtain ⟨_, State, _, tm, htm⟩ := isComputable_iff.mp hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Universal.Desc := Universal.desc eS Universal.eBit tm
  have hrun : ∀ n, ∃ t, Universal.runWord d (encNat n) t = some (encNat (f n)) := fun n =>
    let ⟨t, hhalt, hout⟩ := htm n
    ⟨t, by simpa only [hout] using Universal.runWord_desc_of_halted eS tm hhalt le_rfl⟩
  have htot : IsTotalGrowthDesc d := fun n => let ⟨t, ht⟩ := hrun n; ⟨t, encNat (f n), ht⟩
  exact ⟨d, htot, fun n => let ⟨_, ht⟩ := hrun n
    by simpa only [Decoder.nat.decode_enc] using clockedGrowth_ge_decoded_output htot ht⟩

/-- Concrete exponential growth description: there exists a total description `d` whose
self-clocked growth satisfies `2 ^ k + k + 2 ≤ clockedGrowth d htot k` for every `k : ℕ`. -/
theorem exists_expGrowthDesc :
    ∃ (d : Universal.Desc) (htot : IsTotalGrowthDesc d),
      ∀ k : ℕ, 2 ^ k + k + 2 ≤ clockedGrowth d htot k :=
  exists_totalGrowthDesc_of_isComputable
    (ComputableInPolyTime.binary_two_pow.isComputable.comp isComputable_natToUnary)

/-- A universal machine description paired with semantic totality `IsTotalGrowthDesc` in `ℕ`. -/
structure TotalGrowthDesc where
  /-- Universal machine description computing the growth function. -/
  desc : Universal.Desc
  /-- Semantic totality of `desc` in `ℕ`. -/
  total : IsTotalGrowthDesc desc

/-- The strictly increasing self-clocked growth function `H̃` of `H : TotalGrowthDesc`. -/
@[expose] noncomputable def TotalGrowthDesc.clockedGrowth (H : TotalGrowthDesc) : ℕ → ℕ :=
  Independence.clockedGrowth H.desc H.total

/-- Reusable block-hardness checker computability combinator: any threshold-guarded scan
`(M, k) ↦ if decide (M ≤ k) then scan (k, H̃ k, H̃ (H̃ k)) else true` is computable on
`encProd encNat encNat` whenever `scan` is computable on unary triples. -/
theorem isComputable_clockedBlock_check (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    {scan : ℕ × ℕ × ℕ → Bool}
    (hscan : IsComputable scan (encProd encUnary (encProd encUnary encUnary)) encBool) :
    IsComputable (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then
        scan (p.2, clockedGrowth d_H htot p.2, clockedGrowth d_H htot (clockedGrowth d_H htot p.2))
      else true) (encProd encNat encNat) encBool := by
  let encU := encProd encUnary encUnary
  let encP := encProd encUnary encU
  have hlo := isComputable_clockedGrowth htot
  exact isComputable_of_unaryPair <| IsComputable.ite
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) encU encBool
      ).isComputable
    ((hscan.comp ((isComputable_id encUnary).prod (enc := encP) (hlo.prod (enc := encU)
      (hlo.comp hlo)))).comp (snd encUnary encUnary).isComputable)
    (ComputableInPolyTime.const true).isComputable

/-! ### Massive-interval `BlockInfinitelyOften` and sub-interval reduction closure -/

/-- **Massive-interval infinitely-often class `BlockInfinitelyOften enc H C`**:
`A` agrees with some `B ∈ C` on infinitely many slice-inhabited intervals `[H k, H (H k)]` with
`M ≤ H k` and at least one encoded instance of length in `[H k, H (H k)]` (after Ben-David and
Halevi 1992, unrefereed Technion TR 714, locator not verified, and Aaronson 2003, unrefereed survey
column, §5, p. 15 of author PDF). Including `M ≤ H k` and interval inhabitation matches upstream
`Cslib.Complexity.InfinitelyOften` and prevents vacuous collapse on bounded or non-divergent `H`. -/
@[expose] def BlockInfinitelyOften {α : Type*} (enc : α ↪ List Bool) (H : ℕ → ℕ)
    (C : Set (Set α)) : Set (Set α) :=
  {A | ∃ B ∈ C, ∀ M : ℕ, ∃ k ≥ M,
    M ≤ H k ∧
    (∃ a : α, H k ≤ (enc a).length ∧ (enc a).length ≤ H (H k)) ∧
    ∀ a : α, H k ≤ (enc a).length → (enc a).length ≤ H (H k) → (a ∈ A ↔ a ∈ B)}

/-- Every problem in `BlockInfinitelyOften enc H C` lies in `InfinitelyOften enc C`. -/
theorem BlockInfinitelyOften.mem_infinitelyOften {α : Type*} {enc : α ↪ List Bool}
    {H : ℕ → ℕ} {C : Set (Set α)} :
    BlockInfinitelyOften enc H C ⊆ InfinitelyOften enc C := by
  rintro A ⟨B, hB, hblk⟩
  refine ⟨B, hB, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨k, -, hNHk, ⟨a₀, hlo, hhi⟩, hagree⟩ := hblk N
  exact ⟨(enc a₀).length, le_trans hNHk hlo, ⟨a₀, rfl⟩,
    fun a ha => hagree a (ha ▸ hlo) (ha ▸ hhi)⟩

/-- Polynomial-reduction sub-interval transfer for `BlockInfinitelyOften`: if `encA` eventually
inhabits all lengths, `H` eventually dominates every polynomial (`∀ c d, ∀ᶠ m in atTop,
c * (m + 1) ^ d ≤ H m`), `f` reduces `A` to `B` in polynomial time without shrinking encoded
length (`|encA a| ≤ |encB (f a)|`), and `B` belongs to `BlockInfinitelyOften encB H (DTIME encB t)`
for monotone `t`, then there exist constants `c, d` and a set
`A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d))` agreeing with `A` on infinitely
many inhabited sub-intervals `{a | H k ≤ |encA a| ∧ c * (|encA a| + 1) ^ d ≤ H (H k)}` with
`M ≤ H k`. -/
theorem BlockInfinitelyOften.polyTimeReducible_subinterval
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {H t : ℕ → ℕ} (ht : Monotone t)
    (hInhab : ∀ᶠ n in atTop, ∃ a : α, (encA a).length = n)
    (hSuper : ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    (hred : ∀ a, a ∈ A ↔ f a ∈ B)
    (hnonshrink : ∀ a, (encA a).length ≤ (encB (f a)).length)
    (hB : B ∈ BlockInfinitelyOften encB H (DTIME encB t)) :
    ∃ (c d : ℕ) (A' : Set α),
      A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ H k ∧
        (∃ a : α, H k ≤ (encA a).length ∧ c * ((encA a).length + 1) ^ d ≤ H (H k)) ∧
        ∀ a : α,
          H k ≤ (encA a).length →
          c * ((encA a).length + 1) ^ d ≤ H (H k) →
          (a ∈ A ↔ a ∈ A') := by
  obtain ⟨B', hB'DT, hblk⟩ := hB
  obtain ⟨T, _, hT, -, hfO⟩ := hf.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hf.polyBounded_length).exists_le
  have hpre : f ⁻¹' B' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) :=
    preimage_mem_DTIME (C := 1) hB'DT hfO fun a => by
      have hca := hcd a
      have htb := ht (show (encB (f a)).length ≤ c * ((encA a).length + 1) ^ d by omega)
      omega
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hInhab
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hSuper c d)
  refine ⟨c, d, f ⁻¹' B', hpre, fun M => ?_⟩
  obtain ⟨k, hk, hM'Hk, -, hagree⟩ := hblk (max M (max N₁ N₂))
  obtain ⟨a₀, ha₀⟩ := hN₁ (H k) (by grind)
  refine ⟨k, by grind, by grind, ⟨a₀, le_of_eq ha₀.symm, ha₀.symm ▸ hN₂ (H k) (by grind)⟩,
    fun a hlo hhi => ?_⟩
  have hca := hcd a
  exact (hred a).trans (hagree (f a) (hlo.trans (hnonshrink a)) (by omega))

private theorem padSAT_satisfiable_iff (n : ℕ) (φ : CNF ℕ) :
    ((List.replicate n [(0, true), (0, false)] ++ φ : CNF ℕ)).Satisfiable ↔ φ.Satisfiable :=
  ⟨fun ⟨σ, hσ⟩ => ⟨σ, by
      simp only [CNF.eval, List.all_append, Bool.and_eq_true] at hσ; exact hσ.2⟩,
   fun ⟨σ, hσ⟩ => ⟨σ, by
     simp only [CNF.eval, List.all_append, Bool.and_eq_true]
     exact ⟨by simp [Clause.eval, Literal.eval], hσ⟩⟩⟩

/-- Unconditional `NP` sub-interval transfer from `SAT`: if `encA` eventually inhabits all lengths,
`H` eventually dominates every polynomial (`∀ c d, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m`), and
`SAT ∈ BlockInfinitelyOften encCNF H (DTIME encCNF t)` for monotone `t`, then every `A ∈ NP encA`
admits a set `A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d))` agreeing with `A`
on infinitely many inhabited sub-intervals `{a | H k ≤ |encA a| ∧ c * (|encA a| + 1) ^ d ≤ H (H k)}`
with `M ≤ H k` (via `CookLevin.SAT_npComplete` padded with tautological clauses). -/
theorem mem_NP_subinterval_of_SAT_blockIO {α : Type} {encA : α ↪ List Bool}
    {A : Set α} {H t : ℕ → ℕ} (ht : Monotone t)
    (hInhab : ∀ᶠ n in atTop, ∃ a : α, (encA a).length = n)
    (hSuper : ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m)
    (hA : A ∈ NP encA)
    (hSAT : SAT ∈ BlockInfinitelyOften encCNF H (DTIME encCNF t)) :
    ∃ (c d : ℕ) (A' : Set α),
      A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ H k ∧
        (∃ a : α, H k ≤ (encA a).length ∧ c * ((encA a).length + 1) ^ d ≤ H (H k)) ∧
        ∀ a : α,
          H k ≤ (encA a).length →
          c * ((encA a).length + 1) ^ d ≤ H (H k) →
          (a ∈ A ↔ a ∈ A') := by
  obtain ⟨f, hf, hred⟩ := CookLevin.SAT_npComplete.2 encA A hA
  let taut : Clause ℕ := [(0, true), (0, false)]
  let fPad : α → CNF ℕ := fun a => List.replicate (encA a).length taut ++ f a
  have hfPad : ComputableInPolyTime fPad encA encCNF := by
    have _ : ComputableInPolyTime (fun a : α => List.replicate (encA a).length taut)
        encA encCNF := by
      have hmap : (fun a : α => List.replicate (encA a).length taut) =
          fun a => (List.range (encA a).length).map fun _ => taut := funext fun a => by simp
      have _ := encoding_length encA
      rw [hmap]; polytime
    polytime [fPad]
  exact BlockInfinitelyOften.polyTimeReducible_subinterval (B := SAT) ht hInhab hSuper hfPad
    (fun a => (hred a).trans (padSAT_satisfiable_iff (encA a).length (f a)).symm)
    (fun a => (show (encA a).length ≤ (fPad a).length by simp [fPad]).trans
      (length_le_length_encList _ _))
    hSAT

end Cslib.Complexity.Independence
