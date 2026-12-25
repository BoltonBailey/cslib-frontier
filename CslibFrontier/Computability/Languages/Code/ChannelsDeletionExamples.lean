/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionPChannel
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# The remaining claims of Example 4.1 for the deletion channel `δ(1, l)`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Example 4.1, pp. 532–533] illustrate
`(γ, η)`-correcting codes with the deletion channels `δ(1, l)`, which delete at most one letter
in any `l` consecutive letters (module ChannelsDeletion). This file proves the claims of the
example that ChannelsDeletion leaves open.

## Main results

* `Channel.disjoint_outputs_deletion_example412`: Example 4.1(2): for `γ = δ(1, 4)` and
  `K = {0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}`, different words of `K` have disjoint output sets.
  The proof enumerates the outputs of `δ(1, l)` on a finite word.
* `Channel.isOmegaCorrecting_deletion_example413`: Example 4.1(3): `K = {0001, 01011}` is
  `(δ(1, 5), ω)`-correcting. The source sketches a greedy left-to-right decoding that relies on
  `γ` being a P-channel; the proof here is original and direct: reading two factorizations of a
  common output codeword by codeword, the output of the next codeword and the first letter
  after it determine the codeword and the length of its output, so both factorizations stay
  synchronized.
* `Channel.isCorrecting_deletion_example414`: Example 4.1(4): `K = {0011, 010111}` is
  `(δ(1, 6), *)`-correcting. The source gives no proof; the proof here is original: it decodes
  from the right end, where the outputs of the last two codewords determine the last codeword and
  the length of its output.
* `Channel.not_isOmegaCorrecting_deletion_example414`: Example 4.1(4): `K` is not
  `(δ(1, 6), ω)`-correcting, with the source's witness `(0011)(10111)^ω = (00111)(01111)^ω`, an
  output on both `(0011)(010111)^ω` and `(010111)^ω`; `Channel.isOmegaCode_example414`: `K` is
  an ω-code.

The claim of Example 4.1(3) that `K` is even `(γ, ζ)`-correcting is not formalized: the channel
model here has no bi-infinite messages.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*}

/-! ### Outputs of `δ(1, l)` on finite words -/

/-- The words obtained from `w` by deleting letters at positions at least `l` apart, where the
first `c` letters may not be deleted. -/
private def delOuts (l : ℕ) : ℕ → List α → List (List α)
  | _, [] => [[]]
  | c + 1, a :: w => (delOuts l c w).map (a :: ·)
  | 0, a :: w => (delOuts l 0 w).map (a :: ·) ++ delOuts l (l - 1) w

private theorem eraseFrom_mem_delOuts {l : ℕ} {D : Set ℕ}
    (hD : ∀ i ∈ D, ∀ j ∈ D, i < j → i + l ≤ j) :
    ∀ (c k : ℕ) (w : List α), (∀ i ∈ D, k ≤ i → k + c ≤ i) → eraseFrom D k w ∈ delOuts l c w
  | _, _, [], _ => by simp [delOuts]
  | c + 1, k, a :: w, h => by
    rw [eraseFrom_cons_of_notMem a w fun hk => by have := h k hk le_rfl; omega]
    exact List.mem_map_of_mem (f := (a :: ·)) (eraseFrom_mem_delOuts hD c (k + 1) w
      fun i hi hki => by have := h i hi (by omega); omega)
  | 0, k, a :: w, h => by
    by_cases hk : k ∈ D
    · rw [eraseFrom_cons_of_mem a w hk]
      exact List.mem_append_right _ (eraseFrom_mem_delOuts hD (l - 1) (k + 1) w
        fun i hi hki => by have := hD k hk i hi (by omega); omega)
    · rw [eraseFrom_cons_of_notMem a w hk]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := (a :: ·))
        (eraseFrom_mem_delOuts hD 0 (k + 1) w fun i _ _ => by omega))

private theorem exists_of_mem_delOuts {l : ℕ} :
    ∀ (c k : ℕ) (w w' : List α), w' ∈ delOuts l c w →
      ∃ D : Set ℕ, (∀ i ∈ D, ∀ j ∈ D, i < j → i + l ≤ j) ∧ (∀ i ∈ D, k + c ≤ i) ∧
        eraseFrom D k w = w'
  | _, _, [], w', h => ⟨∅, by simp, by simp, by simpa [delOuts, eq_comm] using h⟩
  | c + 1, k, a :: w, w', h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts c (k + 1) w x hx
    exact ⟨D, hD, fun i hi => by have := hDk i hi; omega,
      eraseFrom_cons_of_notMem a w fun hk => by have := hDk k hk; omega⟩
  | 0, k, a :: w, w', h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts 0 (k + 1) w x hx
      exact ⟨D, hD, fun i hi => by have := hDk i hi; omega,
        eraseFrom_cons_of_notMem a w fun hk => by have := hDk k hk; omega⟩
    · obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts (l - 1) (k + 1) w w' h
      refine ⟨insert k D, ?_, ?_, ?_⟩
      · rintro i (rfl | hi) j (rfl | hj) hij
        · omega
        · have := hDk j hj; omega
        · have := hDk i hi; omega
        · exact hD i hi j hj hij
      · rintro i (rfl | hi)
        · omega
        · have := hDk i hi; omega
      · rw [eraseFrom_cons_of_mem a w (Set.mem_insert k D)]
        exact eraseFrom_congr fun i hi _ =>
          ⟨fun h => (Set.mem_insert_iff.mp h).resolve_left (by omega), Set.mem_insert_of_mem k⟩

/-! ### Codewords with at most one deleted letter -/

/-- The codeword `cw a` with the letter at position `t` deleted, if any. -/
private abbrev delBlock (cw : Bool → List Bool) {n : ℕ} (a : Bool) (t : Option (Fin n)) :
    List Bool :=
  eraseIdxOpt (cw a) t

/-- The deleted position `t`, if any, lies in the codeword `cw a`. -/
private def delValid (cw : Bool → List Bool) {n : ℕ} (a : Bool) (t : Option (Fin n)) : Bool :=
  t.all fun i => i.val < (cw a).length

/-- A deletion at position `t` of `cw a` and one at position `u` of the next codeword are at
least `l` positions apart. -/
private def delGap (cw : Bool → List Bool) (l : ℕ) {n : ℕ} (a : Bool) :
    Option (Fin n) → Option (Fin n) → Bool
  | some i, some i' => l ≤ (cw a).length - i + i'
  | _, _ => true

private theorem delGap_of {l : ℕ} {D : Set ℕ} (hD : IsWindowed 1 l D) {cw : Bool → List Bool}
    {k : ℕ} {a : Bool} {t u : Option (Fin l)} (hv : delValid cw a t)
    (ht : ∀ i : Fin l, t = some i → k + i ∈ D)
    (hu : ∀ i : Fin l, u = some i → k + (cw a).length + i ∈ D) : delGap cw l a t u := by
  rcases t with _ | i
  · rfl
  rcases u with _ | i'
  · rfl
  have hi : i.val < (cw a).length := by simpa [delValid] using hv
  have := isWindowed_one_iff.mp hD _ (ht i rfl) _ (hu i' rfl) (by omega)
  simp only [delGap, decide_eq_true_eq]
  omega

/-- The outputs of the `j`-th and `(j + 1)`-th codewords of an ω-message. -/
private theorem two_blocks {l : ℕ} {cw : Bool → List Bool} (hcw : ∀ a, (cw a).length ≤ l)
    (hpos : ∀ a, 0 < (cw a).length) {ls : ωSequence (List Bool)} (h : ∀ k, ∃ a, ls k = cw a)
    {D : Set ℕ} (hD : IsWindowed 1 l D) {s : ωSequence Bool}
    (hs : IsDeletion D (.inf ls.flatten) (.inf s)) {j L : ℕ}
    (hL : eraseFrom D 0 (ls.take j).flatten = s.take L) :
    ∃ (a b : Bool) (t u : Option (Fin l)), ls j = cw a ∧ delValid cw a t ∧ delGap cw l a t u ∧
      eraseFrom D 0 (ls.take (j + 1)).flatten = s.take L ++ delBlock cw a t ∧
      ∃ m, s.take L ++ (delBlock cw a t ++ (delBlock cw b u).take 1) <+: s.take m := by
  have hne : ∀ k, 0 < (ls k).length := fun k => by
    obtain ⟨a, ha⟩ := h k
    exact ha ▸ hpos a
  obtain ⟨a, ha⟩ := h j
  obtain ⟨b, hb⟩ := h (j + 1)
  obtain ⟨t, hv, het, ht⟩ := exists_eraseFrom_eq_eraseIdxOpt hD (ls.take j).flatten.length (hcw a)
  obtain ⟨u, -, heu, hu⟩ :=
    exists_eraseFrom_eq_eraseIdxOpt hD ((ls.take j).flatten.length + (cw a).length) (hcw b)
  have h1 : eraseFrom D 0 (ls.take (j + 1)).flatten = s.take L ++ delBlock cw a t := by
    rw [take_succ', List.flatten_append, List.flatten_singleton, eraseFrom_append, zero_add, hL,
      ha, het]
  have hlen : (ls.take (j + 1)).flatten.length = (ls.take j).flatten.length + (cw a).length :=
    by rw [take_succ', List.flatten_append, List.length_append, List.flatten_singleton, ha]
  have h2 : eraseFrom D 0 (ls.take (j + 2)).flatten =
      s.take L ++ (delBlock cw a t ++ delBlock cw b u) := by
    rw [take_succ' (j + 1), List.flatten_append, List.flatten_singleton, eraseFrom_append, h1,
      zero_add, hlen, hb, heu, List.append_assoc]
  obtain ⟨m, hm⟩ := hs.exists_eraseFrom_take_eq (ls.cumLen (j + 2))
  rw [← flatten_take hne, h2] at hm
  refine ⟨a, b, t, u, ha, hv, delGap_of hD hv ht hu, h1, m, hm ▸ ?_⟩
  exact (List.prefix_append_right_inj _).mpr
    ((List.prefix_append_right_inj _).mpr (List.take_prefix 1 _))

/-- A word followed by `B` that is a prefix of a prefix of `s` is itself a prefix of `s`. -/
private theorem take_append_eq_take {s : ωSequence α} {L m : ℕ} {B : List α}
    (h : s.take L ++ B <+: s.take m) : s.take L ++ B = s.take (L + B.length) := by
  have hlen := h.length_le
  simp only [List.length_append, length_take] at hlen
  rw [List.prefix_iff_eq_take.mp h, take_take, List.length_append, length_take,
    Nat.min_eq_right hlen]

/-- Two ω-messages over the codewords `cw a` with a common output under `δ(1, l)` coincide,
provided that the output of a codeword and the first output letter after it determine the
codeword and the length of its output (`hstep`). -/
private theorem eq_of_isDeletion {l : ℕ} {cw : Bool → List Bool}
    (hcw : ∀ a, (cw a).length ≤ l) (hpos : ∀ a, 0 < (cw a).length)
    (hstep : ∀ (a₁ a₂ b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : Option (Fin l)),
      delValid cw a₁ t₁ → delValid cw a₂ t₂ → delGap cw l a₁ t₁ u₁ → delGap cw l a₂ t₂ u₂ →
      (delBlock cw a₁ t₁ ++ (delBlock cw b₁ u₁).take 1 <+:
          delBlock cw a₂ t₂ ++ (delBlock cw b₂ u₂).take 1 ∨
        delBlock cw a₂ t₂ ++ (delBlock cw b₂ u₂).take 1 <+:
          delBlock cw a₁ t₁ ++ (delBlock cw b₁ u₁).take 1) →
      a₁ = a₂ ∧ (delBlock cw a₁ t₁).length = (delBlock cw a₂ t₂).length)
    {ls₁ ls₂ : ωSequence (List Bool)} (h₁ : ∀ k, ∃ a, ls₁ k = cw a)
    (h₂ : ∀ k, ∃ a, ls₂ k = cw a) {D₁ D₂ : Set ℕ} (hD₁ : IsWindowed 1 l D₁)
    (hD₂ : IsWindowed 1 l D₂) {s : ωSequence Bool}
    (hs₁ : IsDeletion D₁ (.inf ls₁.flatten) (.inf s))
    (hs₂ : IsDeletion D₂ (.inf ls₂.flatten) (.inf s)) : ls₁ = ls₂ := by
  have key : ∀ j, ls₁.take j = ls₂.take j ∧ ∃ L,
      eraseFrom D₁ 0 (ls₁.take j).flatten = s.take L ∧
        eraseFrom D₂ 0 (ls₂.take j).flatten = s.take L := by
    intro j
    induction j with
    | zero => exact ⟨by simp [take_zero], 0, by simp [take_zero], by simp [take_zero]⟩
    | succ j ih =>
      obtain ⟨hT, L, hL₁, hL₂⟩ := ih
      obtain ⟨a₁, b₁, t₁, u₁, hc₁, hv₁, hg₁, he₁, m₁, hp₁⟩ := two_blocks hcw hpos h₁ hD₁ hs₁ hL₁
      obtain ⟨a₂, b₂, t₂, u₂, hc₂, hv₂, hg₂, he₂, m₂, hp₂⟩ := two_blocks hcw hpos h₂ hD₂ hs₂ hL₂
      have hq₁ := hp₁.trans (take_prefix_take_left _ _ s (le_max_left m₁ m₂))
      have hq₂ := hp₂.trans (take_prefix_take_left _ _ s (le_max_right m₁ m₂))
      have hcmp := (List.prefix_or_prefix_of_prefix hq₁ hq₂).imp
        (List.prefix_append_right_inj _).mp (List.prefix_append_right_inj _).mp
      obtain ⟨rfl, hlen⟩ := hstep a₁ a₂ b₁ b₂ t₁ t₂ u₁ u₂ hv₁ hv₂ hg₁ hg₂ hcmp
      have hb : ∀ {t : Option (Fin l)} {b : Bool} {u : Option (Fin l)} {m : ℕ},
          s.take L ++ (delBlock cw a₁ t ++ (delBlock cw b u).take 1) <+: s.take m →
            s.take L ++ delBlock cw a₁ t = s.take (L + (delBlock cw a₁ t).length) :=
        fun h => take_append_eq_take
          (((List.prefix_append_right_inj _).mpr (List.prefix_append _ _)).trans h)
      refine ⟨by rw [take_succ', take_succ', hT, hc₁, hc₂], L + (delBlock cw a₁ t₁).length, ?_, ?_⟩
      · rw [he₁, hb hp₁]
      · rw [he₂, hb hp₂, hlen]
  refine ωSequence.ext fun i => ?_
  have h := (key (i + 1)).1
  rw [take_succ', take_succ', (key i).1] at h
  exact List.singleton_inj.mp (List.append_cancel_left h)

namespace Channel

/-- Every output of `δ(m, l)` on a finite word is finite. -/
private theorem exists_eq_fin_of_mem_outputs_deletion {m l : ℕ} {w : List α} {y : WordSchema α}
    (h : y ∈ (deletion m l).outputs (.fin w)) : ∃ w', y = .fin w' := by
  obtain ⟨D, -, hD⟩ := mem_outputs_deletion.mp h
  cases y with
  | fin w' => exact ⟨w', rfl⟩
  | inf s => exact absurd hD id

private theorem mem_outputs_deletion_one_fin_iff {l : ℕ} {w w' : List α} :
    WordSchema.fin w' ∈ (deletion 1 l).outputs (.fin w) ↔ w' ∈ delOuts l 0 w := by
  rw [mem_outputs_deletion]
  constructor
  · rintro ⟨D, hD, h⟩
    change w' = eraseFrom D 0 w at h
    exact h ▸ eraseFrom_mem_delOuts (isWindowed_one_iff.mp hD) 0 0 w fun i _ h => h
  · intro h
    obtain ⟨D, hD, -, rfl⟩ := exists_of_mem_delOuts 0 0 w w' h
    exact ⟨D, isWindowed_one_iff.mpr hD, rfl⟩

/-! ### Example 4.1(2) -/

/-- **[JurgensenKonstantinidis1997, Example 4.1(2)]** For `γ = δ(1, 4)`, different words `u`,
`v` of `K = {0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}` have disjoint output sets:
`⟨u⟩_γ ∩ ⟨v⟩_γ = ∅`. The proof enumerates the outputs. -/
theorem disjoint_outputs_deletion_example412 {u v : List Bool} (hu : u ∈ example412)
    (hv : v ∈ example412) (huv : u ≠ v) :
    Disjoint ((deletion 1 4).outputs (.fin u)) ((deletion 1 4).outputs (.fin v)) := by
  have key : ∀ u ∈ [List.replicate 5 false ++ [true, false, true],
      List.replicate 7 false ++ [true, false, false, true, true],
      List.replicate 8 false ++ [true, true, false, true],
      List.replicate 10 false ++ [true, true, false, false, true, true]], ∀ v ∈ [
      List.replicate 5 false ++ [true, false, true],
      List.replicate 7 false ++ [true, false, false, true, true],
      List.replicate 8 false ++ [true, true, false, true],
      List.replicate 10 false ++ [true, true, false, false, true, true]], u ≠ v →
        ∀ x ∈ delOuts 4 0 u, x ∉ delOuts 4 0 v := by
    decide +kernel
  refine Set.disjoint_left.mpr fun y hyu hyv => ?_
  obtain ⟨x, rfl⟩ := exists_eq_fin_of_mem_outputs_deletion hyu
  exact key u (by simpa [example412] using hu) v (by simpa [example412] using hv) huv x
    (mem_outputs_deletion_one_fin_iff.mp hyu) (mem_outputs_deletion_one_fin_iff.mp hyv)

/-! ### Example 4.1(3) -/

/-- The code `{0001, 01011}` of Example 4.1(3). -/
def example413 : Set (List Bool) :=
  {[false, false, false, true], [false, true, false, true, true]}

/-- The codewords of `example413`. -/
private def cw413 : Bool → List Bool
  | false => [false, false, false, true]
  | true => [false, true, false, true, true]

private theorem mem_example413 {c : List Bool} : c ∈ example413 ↔ ∃ a, c = cw413 a := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨(_ | _), rfl⟩ <;> simp [example413, cw413]

/-- One step of the decoding: the output of a codeword together with the first output letter of
the next codeword determines the codeword and the length of its output. -/
private theorem step413 : ∀ (a₁ a₂ b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : Option (Fin 5)),
    delValid cw413 a₁ t₁ → delValid cw413 a₂ t₂ → delGap cw413 5 a₁ t₁ u₁ →
    delGap cw413 5 a₂ t₂ u₂ →
    (delBlock cw413 a₁ t₁ ++ (delBlock cw413 b₁ u₁).take 1 <+:
        delBlock cw413 a₂ t₂ ++ (delBlock cw413 b₂ u₂).take 1 ∨
      delBlock cw413 a₂ t₂ ++ (delBlock cw413 b₂ u₂).take 1 <+:
        delBlock cw413 a₁ t₁ ++ (delBlock cw413 b₁ u₁).take 1) →
    a₁ = a₂ ∧ (delBlock cw413 a₁ t₁).length = (delBlock cw413 a₂ t₂).length := by
  decide +kernel

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** The code `K = {0001, 01011}` is
`(δ(1, 5), ω)`-correcting. The source sketches a greedy decoding from the left that uses that
`δ(1, 5)` is a P-channel. The proof here is original and does not use `𝒫₁`/`𝒫₂`: reading two
factorizations of a common output codeword by codeword, the output of the next codeword and the
first output letter after it determine the codeword and the length of its output (a finite
check), so the two factorizations stay synchronized and their codewords agree. -/
theorem isOmegaCorrecting_deletion_example413 :
    (deletion 1 5 : Channel Bool).IsOmegaCorrecting example413 := by
  refine ⟨IsPrefixFree.isOmegaCode ?_ (by simp [example413]), ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | exact absurd h (by decide)
  rintro _ ⟨ls₁, h₁, rfl⟩ _ ⟨ls₂, h₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, hdel₁⟩ := mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, hdel₂⟩ := mem_outputs_deletion.mp hz₂
  cases z with
  | fin z =>
    exact absurd ((preservesFiniteness_deletion (by omega) _ _ hz₁).mp trivial)
      (by simp [WordSchema.IsFin])
  | inf s =>
    rw [eq_of_isDeletion (cw := cw413) (by decide) (by decide) step413
      (fun k => mem_example413.mp (h₁ k)) (fun k => mem_example413.mp (h₂ k)) hD₁ hD₂ hdel₁
      hdel₂]

/-! ### Example 4.1(4) -/

/-- The code `{0011, 010111}` of Example 4.1(4). -/
def example414 : Set (List Bool) :=
  {[false, false, true, true], [false, true, false, true, true, true]}

/-- The codewords of `example414`. -/
private def cw414 : Bool → List Bool
  | false => [false, false, true, true]
  | true => [false, true, false, true, true, true]

private theorem mem_example414 {c : List Bool} : c ∈ example414 ↔ ∃ a, c = cw414 a := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨(_ | _), rfl⟩ <;> simp [example414, cw414]

private theorem exists_map_cw414 :
    ∀ L : List (List Bool), (∀ w ∈ L, w ∈ example414) → ∃ cs : List Bool, L = cs.map cw414
  | [], _ => ⟨[], rfl⟩
  | w :: L, h => by
    obtain ⟨a, rfl⟩ := mem_example414.mp (h w (by simp))
    obtain ⟨cs, rfl⟩ := exists_map_cw414 L fun v hv => h v (by simp [hv])
    exact ⟨a :: cs, rfl⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** `K = {0011, 010111}` is an ω-code. -/
theorem isOmegaCode_example414 : IsOmegaCode example414 := by
  refine IsPrefixFree.isOmegaCode ?_ (by simp [example414])
  rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | exact absurd h (by decide)

/-- The output of the last codeword `cw414 a` of a message, preceded by the output of the
codeword before it, if any. -/
private def ctx414 (a : Bool) (t : Option (Fin 6)) : Option (Bool × Option (Fin 6)) → List Bool
  | none => delBlock cw414 a t
  | some (b, u) => delBlock cw414 b u ++ delBlock cw414 a t

/-- The deletion in the codeword before the last one is valid and far enough from `t`. -/
private def prevValid414 (t : Option (Fin 6)) : Option (Bool × Option (Fin 6)) → Bool
  | none => true
  | some (b, u) => delValid cw414 b u && delGap cw414 6 b u t

set_option synthInstance.maxSize 1024 in
/-- One step of the decoding from the right: the outputs of the last two codewords determine the
last codeword and the length of its output. When there is no codeword before the last one
(`p = none`), its output is the whole output. -/
private theorem step414 : ∀ (a₁ a₂ : Bool) (t₁ t₂ : Option (Fin 6))
    (p₁ p₂ : Option (Bool × Option (Fin 6))), delValid cw414 a₁ t₁ → delValid cw414 a₂ t₂ →
    prevValid414 t₁ p₁ → prevValid414 t₂ p₂ →
    (ctx414 a₁ t₁ p₁ <:+ ctx414 a₂ t₂ p₂ ∧ (p₁ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) ∨
      ctx414 a₂ t₂ p₂ <:+ ctx414 a₁ t₁ p₁ ∧ (p₂ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂)) →
    a₁ = a₂ ∧ (delBlock cw414 a₁ t₁).length = (delBlock cw414 a₂ t₂).length := by
  decide +kernel

private theorem delBlock_ne_nil414 :
    ∀ (a : Bool) (t : Option (Fin 6)), delValid cw414 a t → delBlock cw414 a t ≠ [] := by
  decide

/-- The output of a message `cs ++ [a]` ends with the output of its last two codewords. -/
private theorem decomp414 {D : Set ℕ} (hD : IsWindowed 1 6 D) (cs : List Bool) (a : Bool) :
    ∃ (t : Option (Fin 6)) (p : Option (Bool × Option (Fin 6))) (X : List Bool),
      delValid cw414 a t ∧ prevValid414 t p ∧ (p = none → X = []) ∧
      eraseFrom D 0 ((cs ++ [a]).map cw414).flatten =
        eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t ∧
      eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t = X ++ ctx414 a t p := by
  have hcw : ∀ a, (cw414 a).length ≤ 6 := by decide
  obtain ⟨t, (hv : delValid cw414 a t), het, ht⟩ :=
    exists_eraseFrom_eq_eraseIdxOpt hD (cs.map cw414).flatten.length (hcw a)
  have h1 : eraseFrom D 0 ((cs ++ [a]).map cw414).flatten =
      eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t := by
    rw [List.map_append, List.flatten_append, eraseFrom_append, zero_add, List.map_singleton,
      List.flatten_singleton, het]
  rcases List.eq_nil_or_concat cs with rfl | ⟨cs', b, rfl⟩
  · exact ⟨t, none, [], hv, rfl, fun _ => rfl, h1, rfl⟩
  · obtain ⟨u, (hvu : delValid cw414 b u), heu, hu⟩ :=
      exists_eraseFrom_eq_eraseIdxOpt hD (cs'.map cw414).flatten.length (hcw b)
    have hlen : ((cs' ++ [b]).map cw414).flatten.length =
        (cs'.map cw414).flatten.length + (cw414 b).length := by simp
    refine ⟨t, some (b, u), eraseFrom D 0 (cs'.map cw414).flatten, hv, ?_, by simp, h1, ?_⟩
    · simp only [List.concat_eq_append] at ht
      simp only [prevValid414, hvu, Bool.true_and]
      exact delGap_of hD hvu hu fun i hi => hlen ▸ ht i hi
    · rw [List.concat_eq_append, List.map_append, List.flatten_append, eraseFrom_append,
        zero_add, List.map_singleton, List.flatten_singleton, heu, ctx414, List.append_assoc]

/-- Two finite messages over `example414` with a common output under `δ(1, 6)` coincide. -/
private theorem eq_of_eraseFrom_eq414 {D₁ D₂ : Set ℕ} (hD₁ : IsWindowed 1 6 D₁)
    (hD₂ : IsWindowed 1 6 D₂) (cs₁ : List Bool) : ∀ cs₂ : List Bool,
      eraseFrom D₁ 0 (cs₁.map cw414).flatten = eraseFrom D₂ 0 (cs₂.map cw414).flatten →
        cs₁ = cs₂ := by
  induction cs₁ using List.reverseRecOn with
  | nil =>
    intro cs₂ h
    rcases List.eq_nil_or_concat cs₂ with rfl | ⟨cs₂', a₂, rfl⟩
    · rfl
    · obtain ⟨t, -, -, hv, -, -, he, -⟩ := decomp414 hD₂ cs₂' a₂
      rw [List.concat_eq_append, he] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).2 (delBlock_ne_nil414 a₂ t hv)
  | append_singleton cs₁' a₁ ih =>
    intro cs₂ h
    obtain ⟨t₁, p₁, X₁, hv₁, hp₁, hX₁, he₁, hc₁⟩ := decomp414 hD₁ cs₁' a₁
    rcases List.eq_nil_or_concat cs₂ with rfl | ⟨cs₂', a₂, rfl⟩
    · rw [he₁] at h
      exact absurd (List.append_eq_nil_iff.mp h).2 (delBlock_ne_nil414 a₁ t₁ hv₁)
    obtain ⟨t₂, p₂, X₂, hv₂, hp₂, hX₂, he₂, hc₂⟩ := decomp414 hD₂ cs₂' a₂
    rw [List.concat_eq_append] at h ⊢
    set z := eraseFrom D₁ 0 ((cs₁' ++ [a₁]).map cw414).flatten
    have hz₁ : z = X₁ ++ ctx414 a₁ t₁ p₁ := he₁.trans hc₁
    have hz₂ : z = X₂ ++ ctx414 a₂ t₂ p₂ := h.trans (he₂.trans hc₂)
    have hs₁ : ctx414 a₁ t₁ p₁ <:+ z := hz₁ ▸ List.suffix_append _ _
    have hs₂ : ctx414 a₂ t₂ p₂ <:+ z := hz₂ ▸ List.suffix_append _ _
    have hcmp : ctx414 a₁ t₁ p₁ <:+ ctx414 a₂ t₂ p₂ ∧
          (p₁ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) ∨
        ctx414 a₂ t₂ p₂ <:+ ctx414 a₁ t₁ p₁ ∧
          (p₂ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) := by
      rcases le_total (ctx414 a₁ t₁ p₁).length (ctx414 a₂ t₂ p₂).length with hle | hle
      · refine .inl ⟨List.suffix_of_suffix_length_le hs₁ hs₂ hle, fun hp => ?_⟩
        rw [hX₁ hp, List.nil_append] at hz₁
        exact (List.suffix_of_suffix_length_le hs₁ hs₂ hle).eq_of_length
          (le_antisymm hle (hz₁ ▸ hs₂.length_le))
      · refine .inr ⟨List.suffix_of_suffix_length_le hs₂ hs₁ hle, fun hp => ?_⟩
        rw [hX₂ hp, List.nil_append] at hz₂
        exact ((List.suffix_of_suffix_length_le hs₂ hs₁ hle).eq_of_length
          (le_antisymm hle (hz₂ ▸ hs₁.length_le))).symm
    obtain ⟨rfl, hlen⟩ := step414 a₁ a₂ t₁ t₂ p₁ p₂ hv₁ hv₂ hp₁ hp₂ hcmp
    rw [he₁, he₂] at h
    rw [ih cs₂' (List.append_inj' h hlen).1]

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** The code `K = {0011, 010111}` is
`(δ(1, 6), *)`-correcting. The source gives no proof. The proof here is original: reading two
factorizations of a common output codeword by codeword from the right end, the outputs of the
last two codewords determine the last codeword and the length of its output (a finite check). -/
theorem isCorrecting_deletion_example414 :
    (deletion 1 6 : Channel Bool).IsCorrecting example414 := by
  refine ⟨isOmegaCode_example414.isUniquelyDecodable, ?_⟩
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩ hne
  obtain ⟨cs₁, rfl⟩ := exists_map_cw414 L₁ h₁
  obtain ⟨cs₂, rfl⟩ := exists_map_cw414 L₂ h₂
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, hdel₁⟩ := mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, hdel₂⟩ := mem_outputs_deletion.mp hz₂
  cases z with
  | inf s => exact hdel₁.elim
  | fin z =>
    have e₁ : z = eraseFrom D₁ 0 (cs₁.map cw414).flatten := hdel₁
    have e₂ : z = eraseFrom D₂ 0 (cs₂.map cw414).flatten := hdel₂
    rw [eq_of_eraseFrom_eq414 hD₁ hD₂ cs₁ cs₂ (e₁.symm.trans e₂)]

/-- Deleting the same letters from each of `n` consecutive copies of `x`. -/
private theorem eraseFrom_flatten_replicate {D : Set ℕ} {x y : List α} {k : ℕ}
    (h : ∀ i, eraseFrom D (k + i * x.length) x = y) :
    ∀ n, eraseFrom D k (List.replicate n x).flatten = (List.replicate n y).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', List.flatten_append, eraseFrom_append,
      eraseFrom_flatten_replicate h n, List.replicate_succ', List.flatten_append]
    simp [h n]

private theorem take_cons_const (x y : α) (n : ℕ) :
    (x ::ω const y).take (n + 1) = x :: List.replicate n y := by
  rw [take_succ, head_cons, tail_cons, take_const]

private theorem length_cons_const_pos {x y : List α} (hx : 0 < x.length) (hy : 0 < y.length) :
    ∀ k, 0 < ((x ::ω const y) k).length
  | 0 => hx
  | _ + 1 => hy

/-- A prefix of a prefix of `s` is a prefix of `s`. -/
private theorem exists_take_eq_of_prefix {s : ωSequence α} {w : List α} {m : ℕ}
    (h : w <+: s.take m) : ∃ k, w = s.take k :=
  ⟨_, (List.prefix_iff_eq_take.mp h).trans take_take⟩

/-- The common output `(0011)(10111)^ω` of Example 4.1(4), factored as written. -/
private def out414 : ωSequence (List Bool) :=
  [false, false, true, true] ::ω const [true, false, true, true, true]

private theorem flatten_take_out414 (n : ℕ) : (out414.take (n + 1)).flatten =
    [false, false, true, true] ++ (List.replicate n [true, false, true, true, true]).flatten := by
  rw [out414, take_cons_const, List.flatten_cons]

/-- Deleting the first letter of every copy of `010111` turns `(0011)(010111)^ω` into
`(0011)(10111)^ω`. -/
private theorem isDeletion_example414_left :
    IsDeletion {j | 4 ≤ j ∧ j % 6 = 4} (.inf (cw414 false ::ω const (cw414 true)).flatten)
      (.inf out414.flatten) := by
  have hpos := length_cons_const_pos (x := cw414 false) (y := cw414 true) (by decide) (by decide)
  have hpos' : ∀ k, 0 < (out414 k).length :=
    length_cons_const_pos (x := [false, false, true, true]) (y := [true, false, true, true, true])
      (by decide) (by decide)
  refine isDeletion_inf_inf_iff.mpr ⟨Set.infinite_of_forall_exists_gt fun a =>
    ⟨6 * a + 6, by simp, by omega⟩, fun n =>
      ⟨_, (Nat.le_succ n).trans ((cumLen_strictMono hpos).id_le (n + 1)),
      out414.cumLen (n + 1), ?_⟩⟩
  rw [← flatten_take hpos, ← flatten_take hpos', flatten_take_out414, take_cons_const,
    List.flatten_cons, eraseFrom_append]
  congr 1
  · simp [eraseFrom, cw414]
  · refine eraseFrom_flatten_replicate (fun i => ?_) n
    rw [eraseFrom_congr (D' := {0 + (cw414 false).length + i * (cw414 true).length + 0})
      fun j hj hj' => by simp [cw414] at hj hj' ⊢; omega, eraseFrom_singleton]
    rfl

/-- Deleting the second letter of the first `010111` and the third letter of every later copy
turns `(010111)^ω` into `(00111)(01111)^ω = (0011)(10111)^ω`. -/
private theorem isDeletion_example414_right :
    IsDeletion {j | j = 1 ∨ 8 ≤ j ∧ j % 6 = 2} (.inf (const (cw414 true)).flatten)
      (.inf out414.flatten) := by
  have hpos : ∀ k, 0 < (const (cw414 true) k).length := fun k => by rw [get_const]; decide
  have hpos' : ∀ k, 0 < (out414 k).length :=
    length_cons_const_pos (x := [false, false, true, true]) (y := [true, false, true, true, true])
      (by decide) (by decide)
  have hshift : ∀ n, [true] ++ (List.replicate n [false, true, true, true, true]).flatten =
      (List.replicate n [true, false, true, true, true]).flatten ++ [true] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
        ← List.append_assoc, show [true] ++ [false, true, true, true, true] =
          [true, false, true, true, true] ++ [true] from rfl, List.append_assoc, ih,
        List.append_assoc]
  refine isDeletion_inf_inf_iff.mpr ⟨Set.infinite_of_forall_exists_gt fun a =>
    ⟨6 * a + 6, by simp, by omega⟩, fun n =>
      ⟨_, (Nat.le_succ n).trans ((cumLen_strictMono hpos).id_le (n + 1)),
      exists_take_eq_of_prefix (m := out414.cumLen (n + 2)) ?_⟩⟩
  rw [← flatten_take hpos, ← flatten_take hpos', flatten_take_out414, take_const,
    List.replicate_succ, List.flatten_cons, eraseFrom_append,
    eraseFrom_flatten_replicate (y := [false, true, true, true, true]) (fun i => ?_) n]
  · rw [show eraseFrom {j | j = 1 ∨ 8 ≤ j ∧ j % 6 = 2} 0 (cw414 true) =
        [false, false, true, true] ++ [true] by simp [eraseFrom, cw414], List.append_assoc,
      hshift, List.replicate_succ', List.flatten_append, ← List.append_assoc]
    exact (List.prefix_append_right_inj _).mpr (by simp)
  · rw [eraseFrom_congr (D' := {0 + (cw414 true).length + i * (cw414 true).length + 2})
      fun j hj hj' => by simp [cw414] at hj hj' ⊢; omega, eraseFrom_singleton]
    rfl

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** The code `K = {0011, 010111}` is not
`(δ(1, 6), ω)`-correcting: `(0011)(10111)^ω = (00111)(01111)^ω` is an output on both
`(0011)(010111)^ω` and `(010111)^ω`. -/
theorem not_isOmegaCorrecting_deletion_example414 :
    ¬(deletion 1 6 : Channel Bool).IsOmegaCorrecting example414 := by
  intro h
  have hmem : ∀ k, (cw414 false ::ω const (cw414 true)) k ∈ example414
    | 0 => mem_example414.mpr ⟨false, rfl⟩
    | _ + 1 => mem_example414.mpr ⟨true, rfl⟩
  have hne : (WordSchema.inf (cw414 false ::ω const (cw414 true)).flatten) ≠
      .inf (const (cw414 true)).flatten := fun h => by
    injection h with h
    have e₁ : (cw414 false ::ω const (cw414 true)).flatten 1 = false :=
      flatten_get_add (n := 0) (k := 1) _ (by decide)
        (length_cons_const_pos (x := cw414 false) (y := cw414 true) (by decide) (by decide))
    have e₂ : (const (cw414 true)).flatten 1 = true :=
      flatten_get_add (n := 0) (k := 1) _ (by decide) fun k => by rw [get_const]; decide
    exact absurd (e₁.symm.trans (h ▸ e₂)) (by decide)
  refine Set.disjoint_left.mp (h.2 _ ⟨_, hmem, rfl⟩ _
    ⟨_, fun _ => mem_example414.mpr ⟨true, rfl⟩, rfl⟩ hne)
    (mem_outputs_deletion.mpr ⟨_, isWindowed_one_iff.mpr fun i hi j hj hij => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega, isDeletion_example414_left⟩)
    (mem_outputs_deletion.mpr ⟨_, isWindowed_one_iff.mpr fun i hi j hj hij => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega, isDeletion_example414_right⟩)

end Channel

end Cslib.Language
