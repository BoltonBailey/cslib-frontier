/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
import Mathlib.Order.Interval.Set.Nat

/-!
# The deletion channels `δ(m, l)` are P-channels

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.1, p. 535] state, citing
their reference [59], that every SID channel is a P-channel. This file proves it for the
deletion channels `δ(m, l)` (`Channel.deletion`, our own formalization of the chapter's
informal description), on finite and right-infinite word schemata, so for messages with
`η ∈ {*, ω}`. The proof is ours; [59] was not consulted.

The conditions `𝒫₁` and `𝒫₂` hold for every `m` and `l`: an admissible output factorization
deletes from each input factor the letters at the positions of the same deletion set, and a
deletion inside a context is a deletion with the deletion set shifted. Only `𝒫₀` needs `m < l`,
the hypothesis of the chapter (p. 534); for `m ≥ l` it fails.

## Main results

* `Channel.hasAdmissibleFactorizations_deletion`: `δ(m, l)` satisfies `𝒫₁`.
* `Channel.isContextIndependent_deletion`: `δ(m, l)` satisfies `𝒫₂`.
* `Channel.isPChannel_deletion`: **[JurgensenKonstantinidis1997, Theorem 4.1]** for the
  deletion channels: `δ(m, l)` is a P-channel when `m < l`.
* `Channel.isPChannel_deletion_iff`: original converse: `δ(m, l)` is a P-channel exactly when
  `m < l`.
* `Channel.not_preservesFiniteness_deletion`: for `l ≤ m`, `δ(m, l)` violates `𝒫₀`.
* `isDeletion_inf_inf_iff`, `IsDeletion.unique`: the deletion of the positions of `D` from a
  right-infinite word, described by prefixes, and its uniqueness.
-/

public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-! ### Deleting from words -/

/-- Deleting with the positions shifted by `o`. -/
theorem eraseFrom_preimage_add (D : Set ℕ) (o : ℕ) :
    ∀ (k : ℕ) (w : List α), eraseFrom ((· + o) ⁻¹' D) k w = eraseFrom D (k + o) w
  | _, [] => rfl
  | k, a :: w => by
    have ih := eraseFrom_preimage_add D o (k + 1) w
    rw [Nat.add_right_comm] at ih
    by_cases hk : k + o ∈ D
    · rw [eraseFrom_cons_of_mem a w (show k ∈ (· + o) ⁻¹' D from hk),
        eraseFrom_cons_of_mem a w hk, ih]
    · rw [eraseFrom_cons_of_notMem a w (show k ∉ (· + o) ⁻¹' D from hk),
        eraseFrom_cons_of_notMem a w hk, ih]

/-- All letters of `w` are deleted exactly when all positions of `w` belong to `D`. -/
theorem eraseFrom_eq_nil_iff {D : Set ℕ} :
    ∀ {k : ℕ} {w : List α}, eraseFrom D k w = [] ↔ ∀ i, k ≤ i → i < k + w.length → i ∈ D
  | _, [] => by simpa using fun i h₁ h₂ => absurd h₂ (by omega)
  | k, a :: w => by
    by_cases hk : k ∈ D
    · rw [eraseFrom_cons_of_mem a w hk, eraseFrom_eq_nil_iff]
      refine ⟨fun h i h₁ h₂ => ?_, fun h i h₁ h₂ => h i (by omega) (by simp; omega)⟩
      rcases Nat.eq_or_lt_of_le h₁ with rfl | h₁
      · exact hk
      · exact h i h₁ (by simp at h₂; omega)
    · simp only [eraseFrom_cons_of_notMem a w hk, reduceCtorEq, false_iff, not_forall]
      exact ⟨k, le_rfl, by simp, hk⟩

/-! ### Deletion sets -/

/-- A subset of a windowed deletion set is windowed. -/
theorem IsWindowed.mono {m l : ℕ} {D D' : Set ℕ} (h : IsWindowed m l D) (hD : D' ⊆ D) :
    IsWindowed m l D' := fun a =>
  (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hD)
    ((Set.finite_Ico _ _).subset Set.inter_subset_right)).trans (h a)

/-- Shifting a windowed deletion set to the left keeps it windowed. -/
theorem IsWindowed.preimage_add {m l : ℕ} {D : Set ℕ} (h : IsWindowed m l D) (o : ℕ) :
    IsWindowed m l ((· + o) ⁻¹' D) := by
  intro a
  have himage : (· + o) '' ((· + o) ⁻¹' D ∩ Set.Ico a (a + l)) =
      D ∩ Set.Ico (a + o) (a + o + l) := by
    ext i
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hj, hj₁, hj₂⟩, rfl⟩
      exact ⟨hj, by omega, by omega⟩
    · rintro ⟨hi, hi₁, hi₂⟩
      exact ⟨i - o, ⟨by rwa [Nat.sub_add_cancel (by omega)], by omega, by omega⟩, by omega⟩
  rw [← Set.ncard_image_of_injective _ (add_left_injective o), himage]
  exact h (a + o)

/-- Shifting a windowed deletion set to the right keeps it windowed. -/
theorem IsWindowed.image_add {m l : ℕ} {D : Set ℕ} (h : IsWindowed m l D) (o : ℕ) :
    IsWindowed m l ((· + o) '' D) := by
  intro a
  have hsub : (· + o) '' D ∩ Set.Ico a (a + l) ⊆ (· + o) '' (D ∩ Set.Ico (a - o) (a - o + l)) := by
    rintro _ ⟨⟨j, hj, rfl⟩, hj₁, hj₂⟩
    exact ⟨j, ⟨hj, by simp at hj₁ hj₂ ⊢; omega⟩, rfl⟩
  refine (Set.ncard_le_ncard hsub (((Set.finite_Ico _ _).subset
    Set.inter_subset_right).image _)).trans ?_
  rw [Set.ncard_image_of_injective _ (add_left_injective o)]
  exact h (a - o)

/-! ### Deletion from right-infinite words -/

open Classical in
/-- The letters of `s` that `D` keeps, in order. -/
private noncomputable def keptLetters (D : Set ℕ) (s : ωSequence α) : ωSequence α :=
  ⟨fun k => s (Nat.nth (· ∉ D) k)⟩

open Classical in
private theorem eraseFrom_take (D : Set ℕ) (s : ωSequence α) :
    ∀ M, eraseFrom D 0 (s.take M) = (keptLetters D s).take (Nat.count (· ∉ D) M)
  | 0 => rfl
  | M + 1 => by
    rw [take_succ', eraseFrom_append, eraseFrom_take D s M, length_take, zero_add,
      Nat.count_succ]
    by_cases hM : M ∈ D
    · simp [eraseFrom_cons_of_mem _ _ hM, hM]
    · have hn := Nat.nth_count (p := (· ∉ D)) hM
      simp only [eraseFrom_cons_of_notMem _ _ hM, eraseFrom_nil, hM, not_false_eq_true,
        ite_true, take_succ']
      simp [keptLetters, hn]

private theorem compl_infinite_of_isDeletion {D : Set ℕ} {s t : ωSequence α}
    (h : IsDeletion D (.inf s) (.inf t)) : Dᶜ.Infinite := by
  obtain ⟨g, hg, hr, -⟩ := h
  exact hr ▸ Set.infinite_range_of_injective hg.injective

private theorem isDeletion_inf_inf_iff_eq {D : Set ℕ} {s t : ωSequence α} :
    IsDeletion D (.inf s) (.inf t) ↔ Dᶜ.Infinite ∧ t = keptLetters D s := by
  classical
  constructor
  · intro h
    have hinf := compl_infinite_of_isDeletion h
    obtain ⟨g, hg, hr, ht⟩ := h
    have hinf' : (Set.ofPred (· ∉ D)).Infinite := hinf
    have hgn : g = Nat.nth (· ∉ D) := (hg.range_inj_of_wellFoundedLT
      (Nat.nth_strictMono hinf')).mp (hr.trans (Nat.range_nth_of_infinite hinf').symm)
    refine ⟨hinf, DFunLike.ext _ _ fun k => ?_⟩
    rw [ht, hgn]
    rfl
  · rintro ⟨hinf, rfl⟩
    have hinf' : (Set.ofPred (· ∉ D)).Infinite := hinf
    exact ⟨_, Nat.nth_strictMono hinf', Nat.range_nth_of_infinite hinf', fun _ => rfl⟩

/-- The deletion of the positions of `D` from a right-infinite word `s` is the right-infinite
word `t` exactly when `D` misses infinitely many positions and, beyond any point, there are
prefixes of `s` whose remainders are prefixes of `t`. -/
theorem isDeletion_inf_inf_iff {D : Set ℕ} {s t : ωSequence α} :
    IsDeletion D (.inf s) (.inf t) ↔
      Dᶜ.Infinite ∧ ∀ n, ∃ M, n ≤ M ∧ ∃ k, eraseFrom D 0 (s.take M) = t.take k := by
  classical
  rw [isDeletion_inf_inf_iff_eq]
  refine ⟨fun ⟨hinf, ht⟩ => ⟨hinf, fun n => ⟨n, le_rfl, _, ht ▸ eraseFrom_take D s n⟩⟩, ?_⟩
  rintro ⟨hinf, hpre⟩
  refine ⟨hinf, take_theorem _ _ fun n => ?_⟩
  have hinf' : (Set.ofPred (· ∉ D)).Infinite := hinf
  obtain ⟨M, hM, k, hk⟩ := hpre (Nat.nth (· ∉ D) n + 1)
  have hcount : n + 1 ≤ Nat.count (· ∉ D) M := by
    refine le_trans ?_ (Nat.count_monotone _ hM)
    simp [Nat.count_succ, Nat.count_nth_of_infinite hinf', Nat.nth_mem_of_infinite hinf' n]
  rw [eraseFrom_take] at hk
  have hlen := congrArg List.length hk
  simp only [length_take] at hlen
  subst hlen
  rw [← min_eq_right (show n ≤ Nat.count (· ∉ D) M by omega), ← take_take, ← hk, take_take]

/-- Deletion is deterministic: the deletion of the positions of `D` from `y` is unique. -/
theorem IsDeletion.unique {D : Set ℕ} :
    ∀ {y y₁ y₂ : WordSchema α}, IsDeletion D y y₁ → IsDeletion D y y₂ → y₁ = y₂
  | .fin _, .fin _, .fin _, h₁, h₂ => congrArg _ (h₁.trans h₂.symm)
  | .inf s, .fin _, .fin _, ⟨N₁, hN₁, h₁⟩, ⟨N₂, hN₂, h₂⟩ => by
    have key : ∀ {N N'}, N ≤ N' → (∀ k, N ≤ k → k ∈ D) →
        eraseFrom D 0 (s.take N') = eraseFrom D 0 (s.take N) := by
      intro N N' hNN' hN
      rw [show N' = N + (N' - N) by omega, take_add, eraseFrom_append, length_take,
        eraseFrom_eq_nil_iff (k := 0 + N) (w := (s.drop N).take (N' - N)) |>.mpr
          fun i hi _ => hN i (by omega), List.append_nil]
    refine congrArg _ (h₁.trans (h₂.trans ?_).symm)
    rcases le_total N₁ N₂ with h | h
    · exact key h hN₁
    · exact (key h hN₂).symm
  | .inf _, .fin _, .inf _, ⟨N, hN, _⟩, h₂ => by
    refine absurd ((Set.finite_Iio N).subset fun k hk => ?_) (compl_infinite_of_isDeletion h₂)
    by_contra hkN
    exact hk (hN k (not_lt.mp hkN))
  | .inf _, .inf _, .fin _, h₁, ⟨N, hN, _⟩ => by
    refine absurd ((Set.finite_Iio N).subset fun k hk => ?_) (compl_infinite_of_isDeletion h₁)
    by_contra hkN
    exact hk (hN k (not_lt.mp hkN))
  | .inf _, .inf _, .inf _, h₁, h₂ => by
    rw [(isDeletion_inf_inf_iff_eq.mp h₁).2, (isDeletion_inf_inf_iff_eq.mp h₂).2]
  | .fin _, .inf _, _, h₁, _ => h₁.elim
  | .fin _, _, .inf _, _, h₂ => h₂.elim

/-- Deleting nothing. -/
theorem isDeletion_empty : ∀ y : WordSchema α, IsDeletion ∅ y y
  | .fin w => (eraseFrom_empty 0 w).symm
  | .inf _ => ⟨id, strictMono_id, by simp, fun _ => rfl⟩

/-- Deletion from a finite word followed by a word schema. The positions of the second deletion
set are shifted past the first factor. -/
theorem IsDeletion.fin_append {D₁ D₂ : Set ℕ} {x : List α} {y y' : WordSchema α}
    (h₂ : IsDeletion D₂ y y') :
    IsDeletion (D₁ ∩ Set.Iio x.length ∪ (· + x.length) '' D₂) (.fin x ++ y)
      (.fin (eraseFrom D₁ 0 x) ++ y') := by
  set E := D₁ ∩ Set.Iio x.length ∪ (· + x.length) '' D₂
  have hx : eraseFrom E 0 x = eraseFrom D₁ 0 x := eraseFrom_congr fun i _ hi => by
    have hi' : i < x.length := by simpa using hi
    simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, hi', and_true, Set.mem_image]
    exact ⟨fun h => h.elim id fun ⟨j, _, hj⟩ => by omega, .inl⟩
  have hpre : (· + x.length) ⁻¹' E = D₂ := by
    ext i
    simp [E, Set.mem_preimage]
  have hy : ∀ z : List α, eraseFrom E x.length z = eraseFrom D₂ 0 z := fun z => by
    rw [← hpre, eraseFrom_preimage_add, zero_add]
  have happ : ∀ z : List α, eraseFrom E 0 (x ++ z) = eraseFrom D₁ 0 x ++ eraseFrom D₂ 0 z :=
    fun z => by rw [eraseFrom_append, hx, zero_add, hy]
  match y, y', h₂ with
  | .fin z, .fin z', h₂ => exact (congrArg _ h₂).trans (happ z).symm
  | .inf s, .fin z', ⟨N, hN, h₂⟩ =>
    refine ⟨x.length + N, fun k hk => .inr ⟨k - x.length, hN _ (by omega), by simp; omega⟩, ?_⟩
    rw [← append_take, happ, h₂]
  | .inf s, .inf t, h₂ =>
    obtain ⟨hinf, hpre₂⟩ := isDeletion_inf_inf_iff.mp h₂
    refine isDeletion_inf_inf_iff.mpr
      ⟨Set.Infinite.mono ?_ (hinf.image (add_left_injective x.length).injOn), fun n => ?_⟩
    · rintro _ ⟨j, hj, rfl⟩ (⟨-, hlt⟩ | ⟨j', hj', hjj⟩)
      · simp at hlt
      · exact hj ((add_left_injective _ hjj) ▸ hj')
    · obtain ⟨M, hM, k, hk⟩ := hpre₂ n
      exact ⟨x.length + M, by omega, (eraseFrom D₁ 0 x).length + k, by
        rw [← append_take, happ, hk, append_take]⟩

/-! ### Deleting from factorizations -/

/-- Deletes from each factor of `L`, the first of which starts at position `k`, the letters at
the positions in `D`. -/
private noncomputable def eraseFactors (D : Set ℕ) : ℕ → List (List α) → List (List α)
  | _, [] => []
  | k, x :: L => eraseFrom D k x :: eraseFactors D (k + x.length) L

private theorem length_eraseFactors (D : Set ℕ) :
    ∀ (k : ℕ) (L : List (List α)), (eraseFactors D k L).length = L.length
  | _, [] => rfl
  | k, x :: L => by simp [eraseFactors, length_eraseFactors D (k + x.length) L]

private theorem flatten_eraseFactors (D : Set ℕ) :
    ∀ (k : ℕ) (L : List (List α)), (eraseFactors D k L).flatten = eraseFrom D k L.flatten
  | _, [] => rfl
  | k, x :: L => by
    rw [eraseFactors, List.flatten_cons, List.flatten_cons, eraseFrom_append,
      flatten_eraseFactors D (k + x.length) L]

private theorem eraseFactors_append (D : Set ℕ) :
    ∀ (k : ℕ) (L L' : List (List α)),
      eraseFactors D k (L ++ L') = eraseFactors D k L ++ eraseFactors D (k + L.flatten.length) L'
  | _, [], _ => by simp [eraseFactors]
  | k, x :: L, L' => by
    simp only [List.cons_append, eraseFactors, eraseFactors_append D (k + x.length) L L',
      List.flatten_cons, List.length_append, Nat.add_assoc]

private theorem take_eraseFactors (D : Set ℕ) :
    ∀ (k p : ℕ) (L : List (List α)), (eraseFactors D k L).take p = eraseFactors D k (L.take p)
  | _, 0, _ => by simp [eraseFactors]
  | _, _ + 1, [] => rfl
  | k, p + 1, x :: L => by
    simp only [eraseFactors, List.take_succ_cons, take_eraseFactors D (k + x.length) p L]

private theorem drop_eraseFactors (D : Set ℕ) :
    ∀ (k s : ℕ) (L : List (List α)),
      (eraseFactors D k L).drop s = eraseFactors D (k + (L.take s).flatten.length) (L.drop s)
  | _, 0, _ => by simp
  | _, _ + 1, [] => rfl
  | k, s + 1, x :: L => by
    simp only [eraseFactors, List.drop_succ_cons, drop_eraseFactors D (k + x.length) s L,
      List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc]

private theorem exists_of_mem_eraseFactors {D : Set ℕ} :
    ∀ {k : ℕ} {L : List (List α)} {x' : List α}, x' ∈ eraseFactors D k L →
      ∃ x ∈ L, ∃ o, x' = eraseFrom D o x
  | _, [], _, h => by simp [eraseFactors] at h
  | k, x :: L, x', h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self, k, rfl⟩
    · obtain ⟨y, hy, o, rfl⟩ := exists_of_mem_eraseFactors h
      exact ⟨y, List.mem_cons_of_mem _ hy, o, rfl⟩

/-- Deletes from each factor of `f` the letters at the positions in `D`, counting positions in
the concatenation of `f`. -/
private noncomputable def eraseSeq (D : Set ℕ) (f : ωSequence (List α)) : ωSequence (List α) :=
  ⟨fun k => eraseFrom D (f.cumLen k) (f k)⟩

private theorem length_flatten_take (f : ωSequence (List α)) (k : ℕ) :
    (f.take k).flatten.length = f.cumLen k := by
  rw [List.length_flatten, ← map_length_take_sum]

private theorem take_eraseSeq (D : Set ℕ) (f : ωSequence (List α)) :
    ∀ K, (eraseSeq D f).take K = eraseFactors D 0 (f.take K)
  | 0 => rfl
  | K + 1 => by
    rw [take_succ', take_succ', eraseFactors_append, take_eraseSeq D f K, zero_add,
      length_flatten_take]
    rfl

private theorem cumLen_add (f : ωSequence (List α)) (s : ℕ) :
    ∀ k, f.cumLen (s + k) = (f.drop s).cumLen k + f.cumLen s
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, cumLen_succ, cumLen_succ, cumLen_add f s k, get_drop]
    omega

private theorem drop_eraseSeq (D : Set ℕ) (f : ωSequence (List α)) (s : ℕ) :
    (eraseSeq D f).drop s = eraseSeq ((· + f.cumLen s) ⁻¹' D) (f.drop s) := by
  refine DFunLike.ext _ _ fun k => ?_
  change eraseFrom D (f.cumLen (k + s)) (f (k + s)) =
    eraseFrom ((· + f.cumLen s) ⁻¹' D) ((f.drop s).cumLen k) (f (k + s))
  rw [eraseFrom_preimage_add, Nat.add_comm k s, cumLen_add]

private theorem take_drop_eraseSeq (D : Set ℕ) (f : ωSequence (List α)) (s p : ℕ) :
    ((eraseSeq D f).drop s).take p = eraseFactors D (f.cumLen s) ((f.drop s).take p) := by
  rw [take_drop, take_eraseSeq, drop_eraseFactors, take_take, min_eq_right (by omega),
    zero_add, ← take_drop, length_flatten_take]

open Classical in
/-- Dropping the empty factors from a sequence of factors does not change the concatenation of
its prefixes. -/
private theorem flatten_take_nth (f : ωSequence (List α)) :
    ∀ K, (f.take K).flatten = ((⟨fun k => f (Nat.nth (fun k => f k ≠ []) k)⟩ :
      ωSequence (List α)).take (Nat.count (fun k => f k ≠ []) K)).flatten
  | 0 => rfl
  | K + 1 => by
    rw [take_succ', List.flatten_append, flatten_take_nth f K, Nat.count_succ]
    by_cases hK : f K = []
    · simp [hK]
    · have hn := Nat.nth_count (p := fun k => f k ≠ []) hK
      rw [show (if f K ≠ [] then 1 else 0) = 1 by simp [hK], take_succ', List.flatten_append]
      exact congrArg (_ ++ List.flatten [·]) (congrArg f hn).symm

/-- Deleting from the factors of a right-infinite word deletes from the word. -/
private theorem isDeletion_flatten_eraseSeq [Inhabited α] (D : Set ℕ) {f : ωSequence (List α)}
    (hf : ∀ k, f k ≠ []) :
    IsDeletion D (.inf f.flatten) (WordSchema.flatten (.inf (eraseSeq D f))) := by
  classical
  have hpos : ∀ k, 0 < (f k).length := fun k => List.length_pos_iff.mpr (hf k)
  have hmono := cumLen_strictMono hpos
  have htake : ∀ K, ((eraseSeq D f).take K).flatten = eraseFrom D 0 (f.flatten.take (f.cumLen K)) :=
    fun K => by rw [take_eraseSeq, flatten_eraseFactors, flatten_take hpos]
  -- If `eraseSeq D f` is empty from `N` on, all positions from `f.cumLen N` on are in `D`.
  have hcof : ∀ N, (∀ k, N ≤ k → eraseSeq D f k = []) → ∀ i, f.cumLen N ≤ i → i ∈ D := by
    intro N hN i hi
    have hlo := Nat.segment_lower_bound hmono cumLen_zero i
    have hup := Nat.segment_upper_bound hmono cumLen_zero i
    set j := Nat.segment f.cumLen i
    have hj : N ≤ j := by
      by_contra hj
      have := hmono.monotone (show j + 1 ≤ N by omega)
      omega
    rw [cumLen_succ] at hup
    exact eraseFrom_eq_nil_iff.mp (hN j hj) i hlo hup
  rw [WordSchema.flatten]
  split_ifs with h
  · have hc := h.choose_spec
    exact ⟨f.cumLen h.choose, hcof _ hc, htake _⟩
  · refine isDeletion_inf_inf_iff.mpr ⟨fun hfin => h ?_, fun n => ?_⟩
    · obtain ⟨B, hB⟩ := hfin.bddAbove
      refine ⟨B + 1, fun k hk => eraseFrom_eq_nil_iff.mpr fun i hi _ => ?_⟩
      by_contra hiD
      have := hB hiD
      have : k ≤ f.cumLen k := hmono.id_le k
      omega
    · have hq : (Set.ofPred fun k => eraseSeq D f k ≠ []).Infinite := fun hfin => h (by
        obtain ⟨B, hB⟩ := hfin.bddAbove
        exact ⟨B + 1, fun k hk => by_contra fun hk' => absurd (hB hk') (by omega)⟩)
      have hg : ∀ k, 0 < (eraseSeq D f (Nat.nth (fun k => eraseSeq D f k ≠ []) k)).length :=
        fun k => List.length_pos_iff.mpr (Nat.nth_mem_of_infinite hq k)
      refine ⟨f.cumLen n, hmono.id_le n, ?_⟩
      rw [← htake, flatten_take_nth, flatten_take hg]
      exact ⟨_, rfl⟩

/-! ### `δ(m, l)` is a P-channel -/

/-- Concatenation of word schemata is associative when the first factor is finite. -/
private theorem WordSchema.fin_append_assoc (u : List α) :
    ∀ v w : WordSchema α, .fin u ++ v ++ w = .fin u ++ (v ++ w)
  | .fin x, .fin z => congrArg WordSchema.fin (List.append_assoc u x z)
  | .fin x, .inf t => congrArg WordSchema.inf (append_append_ωSequence u x t)
  | .inf _, _ => rfl

namespace Channel

private theorem deletion_fin_eraseFactors {m l : ℕ} {D : Set ℕ} (hD : IsWindowed m l D)
    (o : ℕ) (X : List (List α)) (n n' : ℤ) :
    deletion m l ((WordSchema.fin (eraseFactors D o X).flatten).atTime n')
      ((WordSchema.fin X.flatten).atTime n) := by
  refine ⟨_, hD.preimage_add o, ?_⟩
  simp only [WordSchema.schema_atTime]
  change (eraseFactors D o X).flatten = eraseFrom ((· + o) ⁻¹' D) 0 X.flatten
  rw [flatten_eraseFactors, eraseFrom_preimage_add, zero_add]

/-- `δ(m, l)` satisfies `𝒫₁`: if `y'` is obtained from `y` by deleting the letters at the
positions of `D`, then deleting from each factor of a factorization of `y` the letters at the
positions of `D` gives an admissible factorization of `y'`. -/
theorem hasAdmissibleFactorizations_deletion [Inhabited α] (m l : ℕ) :
    (deletion m l : Channel α).HasAdmissibleFactorizations := by
  intro y y' hy Y hY φ hφY _ hφy
  obtain ⟨D, hD, hDel⟩ := mem_outputs_deletion.mp hy
  have hout : ∀ x o, x ∈ Y → WordSchema.fin (eraseFrom D o x) ∈ (deletion m l).outputsOf Y :=
    fun x o hx => Set.mem_biUnion hx (mem_outputs_deletion.mpr
      ⟨_, hD.preimage_add o, show eraseFrom D o x = _ by rw [eraseFrom_preimage_add, zero_add]⟩)
  cases φ with
  | fin L =>
    subst hφy
    cases y' with
    | inf _ => exact hDel.elim
    | fin w' =>
      change w' = eraseFrom D 0 L.flatten at hDel
      refine ⟨.fin (eraseFactors D 0 L), fun x' hx' => ?_, ?_,
        by simp [WordSchema.SameIndex, length_eraseFactors], fun _ _ _ s p hb => ?_⟩
      · obtain ⟨x, hx, o, rfl⟩ := exists_of_mem_eraseFactors hx'
        exact hout x o (hφY x hx)
      · exact congrArg WordSchema.fin ((flatten_eraseFactors D 0 L).trans hDel.symm)
      · cases p with
        | none => exact hb.elim
        | some p =>
          change deletion m l
            ((WordSchema.fin (((eraseFactors D 0 L).drop s).take p).flatten).atTime _)
            ((WordSchema.fin ((L.drop s).take p).flatten).atTime _)
          rw [drop_eraseFactors, take_eraseFactors]
          exact deletion_fin_eraseFactors hD _ _ _ _
  | inf f =>
    have hne : ∀ k, f k ≠ [] := fun k h0 => hY (h0 ▸ hφY k)
    obtain rfl : y = .inf f.flatten := hφy.symm.trans (WordSchema.flatten_inf_of_forall_ne_nil hne)
    refine ⟨.inf (eraseSeq D f), fun k => hout (f k) _ (hφY k),
      (isDeletion_flatten_eraseSeq D hne).unique hDel, trivial, fun _ _ _ s p _ => ?_⟩
    cases p with
    | some p =>
      change deletion m l ((WordSchema.fin (((eraseSeq D f).drop s).take p).flatten).atTime _)
        ((WordSchema.fin ((f.drop s).take p).flatten).atTime _)
      rw [take_drop_eraseSeq]
      exact deletion_fin_eraseFactors hD _ _ _ _
    | none =>
      change deletion m l ((WordSchema.flatten (.inf ((eraseSeq D f).drop s))).atTime _)
        ((WordSchema.flatten (.inf (f.drop s))).atTime _)
      rw [drop_eraseSeq, WordSchema.flatten_inf_of_forall_ne_nil (f := f.drop s) fun k => hne _]
      refine ⟨_, hD.preimage_add (f.cumLen s), ?_⟩
      simp only [WordSchema.schema_atTime]
      exact isDeletion_flatten_eraseSeq _ fun k => hne _

/-- `δ(m, l)` satisfies `𝒫₂`: a deletion inside a context is a deletion with the deletion set
shifted past the left context. -/
theorem isContextIndependent_deletion (m l : ℕ) :
    (deletion m l : Channel α).IsContextIndependent := by
  rintro u v v' w n n' hv ⟨D, hD, hDel⟩
  simp only [WordSchema.schema_atTime] at hDel
  obtain ⟨E, hE, hDelE⟩ : ∃ E ⊆ (· + u.length) '' D,
      IsDeletion E (.fin u ++ v ++ w) (.fin u ++ v' ++ w) := by
    rw [WordSchema.fin_append_assoc, WordSchema.fin_append_assoc]
    match v, v', hDel, hv with
    | .fin x, .fin x', hDel, _ =>
      have h := (IsDeletion.fin_append (D₁ := D) (x := x) (isDeletion_empty w)).fin_append
        (D₁ := ∅) (x := u)
      rw [eraseFrom_empty, ← show x' = eraseFrom D 0 x from hDel] at h
      refine ⟨_, ?_, h⟩
      rintro _ (⟨hm, -⟩ | ⟨j, (⟨hj, -⟩ | ⟨_, hm, -⟩), rfl⟩)
      · exact absurd hm (Set.notMem_empty _)
      · exact ⟨j, hj, rfl⟩
      · exact absurd hm (Set.notMem_empty _)
    | .fin _, .inf _, hDel, _ => exact hDel.elim
    | .inf s, v', hDel, hv =>
      obtain rfl : w = .fin [] := hv.resolve_left id
      have h := IsDeletion.fin_append (D₁ := ∅) (x := u) hDel
      rw [eraseFrom_empty] at h
      refine ⟨∅ ∩ Set.Iio u.length ∪ (· + u.length) '' D, fun a ha => ?_, by simpa using h⟩
      rcases ha with hm | hm
      · exact absurd hm.1 (Set.notMem_empty _)
      · exact hm
  exact ⟨E, (hD.image_add _).mono hE, by simpa using hDelE⟩

/-- For `l ≤ m`, `δ(m, l)` violates `𝒫₀`: it can delete every letter of an infinite word. -/
theorem not_preservesFiniteness_deletion [Nonempty α] {m l : ℕ} (h : l ≤ m) :
    ¬(deletion m l : Channel α).PreservesFiniteness := by
  intro hP
  have := hP (.inf (ωSequence.const (Classical.arbitrary α))) (.fin [])
    (mem_outputs_deletion.mpr ⟨Set.univ, fun a => by simpa using h, 0,
      fun _ _ => trivial, rfl⟩)
  simp [WordSchema.IsFin] at this

/-- **[JurgensenKonstantinidis1997, Theorem 4.1]** for the deletion channels, on finite and
right-infinite word schemata: `δ(m, l)` is a P-channel when `m < l`, the hypothesis of the
chapter (p. 534). Our own proof; the chapter cites [59]. -/
theorem isPChannel_deletion [Inhabited α] {m l : ℕ} (hml : m < l) :
    (deletion m l : Channel α).IsPChannel where
  isStationary := isStationary_deletion m l
  forall_exists_output y := ⟨y, ∅, fun _ => by simp, isDeletion_empty _⟩
  preservesFiniteness := preservesFiniteness_deletion hml
  hasAdmissibleFactorizations := hasAdmissibleFactorizations_deletion m l
  isContextIndependent := isContextIndependent_deletion m l
  emptyToEmpty := emptyToEmpty_deletion m l

/-- `δ(m, l)` is a P-channel exactly when `m < l`: for `m ≥ l` only `𝒫₀` fails. -/
theorem isPChannel_deletion_iff [Inhabited α] {m l : ℕ} :
    (deletion m l : Channel α).IsPChannel ↔ m < l :=
  ⟨fun h => not_le.mp fun h' => not_preservesFiniteness_deletion h' h.preservesFiniteness,
    isPChannel_deletion⟩

end Channel

end Cslib.Language
