/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TrellisEncoder
public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Block rates of trellis codes

For a lossless encoder, tags determine the path and labels determine it once both endpoints
are fixed. Thus splitting paths by terminal state costs at most a constant factor in the word
count. Some state realizes the largest class infinitely often. Appending one fixed return
path from this state gives the lower bound for cycles, even in a periodic graph.

## Main results

* `Cslib.Code.Trellis.Encoder.blockCode_rates` proves [Roth2006], Proposition 14.1.
-/

public section

namespace Cslib.Code.Trellis.Encoder

open Filter Finset Real Topology

variable {σ α β : Type*} (G : Encoder σ α β) (s : σ)

/-- The length-`l` path encoder [Roth2006], (14.4), in block-code coordinates. -/
@[expose] def encodeBlock {l : ℕ} (u : List.Vector α l) : Fin l → β :=
  Equiv.vectorEquivFin β l ⟨G.encode s u.toList, by rw [length_encode, u.toList_length]⟩

/-- The labels of all paths of length `l` from `s` to a state in `T`.
Choosing `univ` gives Roth's unrestricted block code and `{s}` gives the cycle code. -/
@[expose] def blockCode (T : Set σ) (l : ℕ) : Set (Fin l → β) :=
  G.encodeBlock s '' {u : List.Vector α l | G.mtr s u.toList ∈ T}

private theorem card_blockCode_le [Fintype α] (T : Set σ) (l : ℕ) :
    Nat.card (G.blockCode s T l) ≤ Fintype.card α ^ l := by
  have hsub : G.blockCode s T l ⊆ Set.range (G.encodeBlock s) :=
    Set.image_subset_range _ _
  refine (Nat.card_mono (Set.toFinite _) hsub).trans ?_
  refine (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans_eq ?_
  rw [Nat.card_eq_fintype_card, card_vector]

private def pathsTo (t : σ) (l : ℕ) := {u : List.Vector α l // G.mtr s u.toList = t}

private theorem exists_large_class [Fintype σ] [Fintype α] (l : ℕ) :
    ∃ t : σ, Fintype.card α ^ l ≤ Fintype.card σ * Nat.card (G.pathsTo s t l) := by
  classical
  let : Nonempty σ := ⟨s⟩
  let f := fun u : List.Vector α l => G.mtr s u.toList
  let c := fun t => Fintype.card {u // f u = t}
  obtain ⟨t, _, ht⟩ := univ.exists_max_image c univ_nonempty
  refine ⟨t, ?_⟩
  calc
    Fintype.card α ^ l = Fintype.card (List.Vector α l) := (card_vector l).symm
    _ = ∑ t, c t := by rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    _ ≤ #(@univ σ _) • c t := sum_le_card_nsmul _ _ _ ht
    _ = _ := by rw [card_univ, smul_eq_mul, pathsTo, Nat.card_eq_fintype_card]

private theorem card_pathsTo_le [Finite β] (hG : G.Lossless) (T : Set σ) (t : σ) (l : ℕ)
    (v : List α) (hv : G.mtr t v ∈ T) :
    Nat.card (G.pathsTo s t l) ≤ Nat.card (G.blockCode s T (l + v.length)) := by
  let u (w : G.pathsTo s t l) : List.Vector α (l + v.length) :=
    ⟨w.val.toList ++ v, by rw [List.length_append, List.Vector.toList_length]⟩
  have hu (w) : G.mtr s (u w).toList = G.mtr t v := by
    simp only [u, List.Vector.toList_mk, FLTS.mtr_append_eq]
    rw [show G.mtr s w.val.toList = t from w.property]
  let f (w : G.pathsTo s t l) : G.blockCode s T (l + v.length) :=
    ⟨_, u w, show G.mtr s (u w).toList ∈ T from (hu w).symm ▸ hv, rfl⟩
  refine Nat.card_le_card_of_injective f fun w w' heq => ?_
  have h := (Equiv.vectorEquivFin β _).injective (congrArg Subtype.val heq)
  have h' := hG s _ _ ((hu w).trans (hu w').symm) (congrArg List.Vector.toList h)
  simp only [u, List.Vector.toList_mk] at h'
  exact Subtype.ext (List.Vector.toList_injective (List.append_cancel_right h'))

variable [Fintype α] [Fintype β] [Nonempty α] [Nontrivial β]

private theorem rate_bounds (T : Set σ) (l : ℕ) :
    0 ≤ rate (G.blockCode s T l) ∧
      rate (G.blockCode s T l) ≤ logb (Fintype.card β) (Fintype.card α) := by
  have hb : (1 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.one_lt_card
  have ha : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [rate, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [logb_nonneg hb ha]
  rcases Nat.eq_zero_or_pos (Nat.card (G.blockCode s T l)) with h | h
  · simp [h, logb_nonneg hb ha]
  refine ⟨div_nonneg (logb_nonneg hb (by exact_mod_cast h)) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm, ← logb_pow]
  exact logb_le_logb_of_le hb (by positivity) (by exact_mod_cast G.card_blockCode_le s T l)

variable [Fintype σ]

private theorem lower_rate (T : Set σ) {l d : ℕ} (hl : 0 < l)
    (hc : Fintype.card α ^ l ≤ Fintype.card σ * Nat.card (G.blockCode s T (l + d))) :
    logb (Fintype.card β) (Fintype.card α) -
        (d * logb (Fintype.card β) (Fintype.card α) + logb (Fintype.card β) (Fintype.card σ)) /
        (l + d : ℝ) ≤ rate (G.blockCode s T (l + d)) := by
  have hb : (1 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.one_lt_card
  have hpos := lt_of_lt_of_le (pow_pos (Fintype.card_pos (α := α)) l) hc
  have hσ := Nat.pos_of_mul_pos_right hpos
  have hC := Nat.pos_of_mul_pos_left hpos
  have ha : 0 < Fintype.card α := Fintype.card_pos
  have h := logb_le_logb_of_le hb (by positivity : (0 : ℝ) < (Fintype.card α : ℝ) ^ l)
    (by exact_mod_cast hc :
      (Fintype.card α : ℝ) ^ l ≤ Fintype.card σ * (Nat.card (G.blockCode s T (l + d)) : ℝ))
  rw [logb_pow, logb_mul (by positivity) (by positivity)] at h
  rw [rate, Fintype.card_fin, Nat.cast_add]
  field_simp
  linarith

omit [Fintype σ] in
private theorem rates [Finite σ] (hG : G.Lossless) (hr : ∀ u, ∃ v, G.mtr (G.mtr s u) v = s) :
    Tendsto (fun l => rate (G.blockCode s Set.univ l)) atTop
      (𝓝 (logb (Fintype.card β) (Fintype.card α))) ∧
    (∃ᶠ l in atTop, (G.blockCode s {s} l).Nonempty) ∧
    limsup (fun l => rate (G.blockCode s {s} l))
      (atTop ⊓ 𝓟 {l | (G.blockCode s {s} l).Nonempty}) =
      logb (Fintype.card β) (Fintype.card α) := by
  let _ := Fintype.ofFinite σ
  let R := logb (Fintype.card β) (Fintype.card α)
  let L (d l : ℕ) := R - (d * R + logb (Fintype.card β) (Fintype.card σ)) / (l + d : ℝ)
  have hL (d : ℕ) : Tendsto (L d) atTop (𝓝 R) := by
    have h : Tendsto (fun l : ℕ => (l + d : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun l => le_add_of_nonneg_right (Nat.cast_nonneg d))
        tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub
      (h.const_div_atTop (d * R + logb (Fintype.card β) (Fintype.card σ)))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL 0) tendsto_const_nhds ?_
      (Eventually.of_forall fun l => (G.rate_bounds s Set.univ l).2)
    filter_upwards [eventually_gt_atTop 0] with l hl
    obtain ⟨t, ht⟩ := G.exists_large_class s l
    exact G.lower_rate s Set.univ (d := 0) hl (ht.trans (Nat.mul_le_mul_left _
      (G.card_pathsTo_le s hG Set.univ t l [] (Set.mem_univ _))))
  obtain ⟨t, ht⟩ := frequently_exists.mp
    ((Eventually.of_forall (f := atTop) (G.exists_large_class s)).frequently)
  obtain ⟨l, hl⟩ := ht.exists
  have hp := lt_of_lt_of_le (pow_pos (Fintype.card_pos (α := α)) l) hl
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left hp)).1
  obtain ⟨v, hv⟩ := hr u.val.toList
  rw [u.property] at hv
  have hfreq (r : ℝ) (hR : r < R) :
      ∃ᶠ m in atTop, (G.blockCode s {s} m).Nonempty ∧ r < rate (G.blockCode s {s} m) := by
    refine frequently_atTop.mpr fun k => ?_
    obtain ⟨m, hm, hm', hm0, hLm⟩ := (ht.and_eventually
      ((eventually_ge_atTop k).and ((eventually_gt_atTop 0).and
        ((hL v.length).eventually_const_lt hR)))).exists
    have hc := hm.trans (Nat.mul_le_mul_left _ (G.card_pathsTo_le s hG {s} t m v hv))
    have hpos := lt_of_lt_of_le (pow_pos (Fintype.card_pos (α := α)) m) hc
    exact ⟨m + v.length, by omega,
      Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left hpos)).1,
      hLm.trans_le (G.lower_rate s {s} hm0 hc)⟩
  have hne := (hfreq (R - 1) (sub_one_lt R)).mono fun _ h => h.1
  refine ⟨hne, ?_⟩
  let f := atTop ⊓ 𝓟 {l | (G.blockCode s {s} l).Nonempty}
  have : f.NeBot := frequently_iff_neBot.mp hne
  have hle := Eventually.of_forall (f := f) fun l => (G.rate_bounds s {s} l).2
  have hco := isCoboundedUnder_le_of_le f fun l => (G.rate_bounds s {s} l).1
  exact le_antisymm (limsup_le_of_le hco hle)
    ((le_limsup_iff hco (isBoundedUnder_of_eventually_le hle)).mpr fun r hR =>
      frequently_inf_principal.mpr (hfreq r hR))

omit [Fintype σ] in
/-- **Rates of trellis block codes** [Roth2006], Proposition 14.1, p. 462.
The tag alphabet has size `M`, the symbol alphabet `F` has size `q ≥ 2`, and each edge
outputs a block in `Fⁿ` with `n > 0`. The return hypothesis puts the initial state `s`
in an irreducible sink as on pp. 457 and 461. The unrestricted block rates converge
to `(log_q M)/n`. For cycles, the same number is the upper limit along nonempty cycle
codes. These lengths occur arbitrarily far out, even when the graph is periodic. -/
theorem blockCode_rates [Finite σ] {F : Type*} [Fintype F] [Nontrivial F] {n : ℕ} (hn : 0 < n)
    (E : Encoder σ α (Fin n → F)) (hE : E.Lossless) (hr : ∀ u, ∃ v, E.mtr (E.mtr s u) v = s) :
    Tendsto (fun l => rate (E.blockCode s Set.univ l)) atTop
      (𝓝 (logb (Fintype.card F) (Fintype.card α) / n)) ∧
    (∃ᶠ l in atTop, (E.blockCode s {s} l).Nonempty) ∧
    limsup (fun l => rate (E.blockCode s {s} l))
      (atTop ⊓ 𝓟 {l | (E.blockCode s {s} l).Nonempty}) =
        logb (Fintype.card F) (Fintype.card α) / n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := E.rates s hE hr
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb, log_pow, mul_comm,
    div_mul_eq_div_div] at h

/-! ### A period-two trellis -/

private def toggle : Encoder Bool Bool (Fin 1 → Bool) where
  tr s _ := !s
  label _ a _ := a

private theorem toggle_ok : toggle.Lossless := by
  have recover (s : Bool) (u : List Bool) :
      (toggle.encode s u).map (· 0) = u := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => exact congrArg (List.cons a) (ih (!s))
  intro s u v _ h
  rw [← recover s u, h, recover]

-- A period-two presentation has no length-one returns.
private example : toggle.blockCode false {false} 1 = ∅ := by
  ext x
  simp only [blockCode, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.notMem_empty, iff_false, not_exists]
  rintro ⟨u, hu⟩ ⟨hr, _⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
  contradiction

private example : Filter.limsup (fun l => Cslib.Code.rate (toggle.blockCode false {false} l))
    (atTop ⊓ 𝓟 {l | (toggle.blockCode false {false} l).Nonempty}) = 1 := by
  have hreturn (u) : ∃ v, toggle.mtr (toggle.mtr false u) v = false := by
    cases toggle.mtr false u
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
  have h := (toggle.blockCode_rates false (by decide) toggle_ok hreturn).2.2
  simpa [Real.logb, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h

end Cslib.Code.Trellis.Encoder
