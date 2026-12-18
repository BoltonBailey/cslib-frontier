/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FunctionTime
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.OutputBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional simultaneous time and space classes and write-once streaming laws

`Cslib.Complexity.FTISP encIn encOut t s` is the class of functions `α → β` computable by one
deterministic multi-tape Turing machine in simultaneous time `O(t n)` and work-tape space `O(s n)`
on inputs of encoded length `n` [Arora and Barak, Ch. 4 & §5.4][AroraBarak09]
[Papadimitriou, §2.5][Papadimitriou94]. Because the output tape is write-only and append-only,
work-tape space excludes output length (`FTISP` matches uncharged `ComputableInO`).

## Main definitions and results

* `Cslib.Complexity.FTISP`: simultaneous functional time and work-tape space classes, with
  monotonicity, `ComputableInO`/`TISP`/`FTIME` bridges, output-length bound, and zero-space `id`.
* `Turing.MultiTapeTM.step_prependOutput`, `runFrom_prependOutput`, `runFrom_withOutput`,
  `runFrom_workState_indep_output`, `space_runFrom_prependOutput`, `space_runFrom_withOutput`,
  `output_runFrom_add`, `output_runFrom_prefix_add`, `output_runFrom_mul`: write-once output
  independence and windowed streaming decomposition.
* `Cslib.Complexity.outputBit_mem_TISP_of_mem_FTISP`, `comp_mem_FTISP`,
  `preimage_mem_TISP_of_mem_FTISP`: bit extraction in space `O(s n + Nat.size (t n) + 1)` and
  recomputing low-space composition.
-/

public section

namespace Turing.MultiTapeTM
section OutputIndependence
variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- Prepending to the write-only output tape commutes with a single deterministic step. -/
@[simp, scoped grind =]
theorem step_prependOutput (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (pre : List Symbol) : tm.step (cfg.prependOutput pre) = (tm.step cfg).prependOutput pre :=
  step_iff.mp ((tm.toMultiTapeNTM.prependOutputHom pre).map_rel (step_iff.mpr rfl))

/-- Prepending to the write-only output tape commutes with any number of steps. -/
@[simp, scoped grind =]
theorem runFrom_prependOutput (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (pre : List Symbol) (t : ℕ) :
    tm.runFrom (cfg.prependOutput pre) t = (tm.runFrom cfg t).prependOutput pre :=
  runFrom_map (tm.toMultiTapeNTM.prependOutputHom pre) cfg t

/-- Running from `cfg` equals running with cleared output and prepending `cfg.output`. -/
theorem runFrom_eq_prependOutput_clear (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (t : ℕ) :
    tm.runFrom cfg t = (tm.runFrom { cfg with output := [] } t).prependOutput cfg.output :=
  (congrArg (tm.runFrom · t) (show cfg = ({ cfg with output := [] }).prependOutput cfg.output from
    Cfg.ext rfl rfl rfl rfl (List.append_nil _).symm)).trans
    (runFrom_prependOutput tm { cfg with output := [] } cfg.output t)

/-- Replacing the output tape of `cfg` yields the cleared-output run with `out` prepended. -/
theorem runFrom_withOutput (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (out : List Symbol) (t : ℕ) :
    tm.runFrom { cfg with output := out } t =
      (tm.runFrom { cfg with output := [] } t).prependOutput out :=
  runFrom_eq_prependOutput_clear tm { cfg with output := out } t

/-- Configurations agreeing on state, input head, work tapes, and work heads continue to agree on
all four fields after any number of steps, regardless of their output tapes. -/
theorem runFrom_workState_indep_output (tm : MultiTapeTM k Symbol State)
    {cfg₁ cfg₂ : Cfg k Symbol State input} (hstate : cfg₁.state = cfg₂.state)
    (hpos : cfg₁.inputPos = cfg₂.inputPos) (htapes : cfg₁.workTapes = cfg₂.workTapes)
    (hwpos : cfg₁.workTapePos = cfg₂.workTapePos) (t : ℕ) :
    (tm.runFrom cfg₁ t).state = (tm.runFrom cfg₂ t).state ∧
    (tm.runFrom cfg₁ t).inputPos = (tm.runFrom cfg₂ t).inputPos ∧
    (tm.runFrom cfg₁ t).workTapes = (tm.runFrom cfg₂ t).workTapes ∧
    (tm.runFrom cfg₁ t).workTapePos = (tm.runFrom cfg₂ t).workTapePos := by
  rw [runFrom_eq_prependOutput_clear tm cfg₁ t, runFrom_eq_prependOutput_clear tm cfg₂ t,
    show ({ cfg₁ with output := [] } : Cfg k Symbol State input) = { cfg₂ with output := [] } from
      Cfg.ext hstate hpos htapes hwpos rfl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Prepending to the output tape does not change the visited work-tape space of a run. -/
@[simp, scoped grind =]
theorem space_runFrom_prependOutput (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (pre : List Symbol) (t : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (cfg.prependOutput pre) t).space =
      (MultiTapeNTM.RunPath.ofDeterministic tm cfg t).space :=
  space_eq_of_workTapePos (cfg.prependOutput pre) cfg t fun m _ =>
    (congrArg Cfg.workTapePos (runFrom_prependOutput tm cfg pre m)).trans rfl

/-- Replacing the output tape does not change the visited work-tape space of a run. -/
theorem space_runFrom_withOutput (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (out : List Symbol) (t : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm { cfg with output := out } t).space =
      (MultiTapeNTM.RunPath.ofDeterministic tm cfg t).space := by
  have h1 : { cfg with output := out } = ({ cfg with output := [] }).prependOutput out :=
    Cfg.ext rfl rfl rfl rfl (List.append_nil _).symm
  have h2 : cfg = ({ cfg with output := [] }).prependOutput cfg.output :=
    Cfg.ext rfl rfl rfl rfl (List.append_nil _).symm
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [space_runFrom_prependOutput, space_runFrom_prependOutput]

/-- **Output-symbol streaming additivity.** Splitting a run of `t₁ + t₂` steps at `t₁` decomposes
its output into the first `t₁` steps' output plus the remaining `t₂` steps' output from the
output-cleared checkpoint at `t₁`. -/
theorem output_runFrom_add (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (t₁ t₂ : ℕ) : (tm.runFrom cfg (t₁ + t₂)).output = (tm.runFrom cfg t₁).output ++
      (tm.runFrom { tm.runFrom cfg t₁ with output := [] } t₂).output :=
  (congrArg Cfg.output (tm.runFrom_add cfg t₁ t₂)).trans
    (congrArg Cfg.output (runFrom_eq_prependOutput_clear tm (tm.runFrom cfg t₁) t₂))

/-- Output grows monotonically as a prefix along a deterministic run. -/
theorem output_runFrom_prefix_add (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (t₁ t₂ : ℕ) : (tm.runFrom cfg t₁).output <+: (tm.runFrom cfg (t₁ + t₂)).output :=
  ⟨_, (output_runFrom_add tm cfg t₁ t₂).symm⟩

/-- **Windowed block-splitting output decomposition.** Over `m` blocks of `B` steps, the emitted
output is `cfg.output` followed by the concatenation of block outputs from output-cleared
checkpoints at steps `j * B`. -/
theorem output_runFrom_mul (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input)
    (m B : ℕ) : (tm.runFrom cfg (m * B)).output = cfg.output ++ ((List.range m).flatMap fun j =>
      (tm.runFrom { tm.runFrom cfg (j * B) with output := [] } B).output) := by
  induction m with
  | zero => simp [runFrom]
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, output_runFrom_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]

end OutputIndependence
end Turing.MultiTapeTM

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter
variable {α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}

/-! ### Functional simultaneous time and space (`FTISP`) -/

/-- Functions computable by one deterministic multi-tape machine within simultaneous time
`c₁ * t n + c₂` and work-tape space `c₁ * s n + c₂` on inputs of encoded length `n`
[Arora and Barak, Ch. 4 & §5.4][AroraBarak09] [Papadimitriou, §2.5][Papadimitriou94]. -/
def FTISP (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s : ℕ → ℕ) : Set (α → β) :=
  {f | ∃ c₁ c₂ : ℕ, ComputableInTimeAndSpace f encIn encOut
    (fun a => c₁ * t (encIn a).length + c₂) fun a => c₁ * s (encIn a).length + c₂}

/-- Unfolding membership in `FTISP` to a single machine with affine time and work-space bounds. -/
theorem mem_FTISP_iff {f : α → β} {t s : ℕ → ℕ} :
    f ∈ FTISP encIn encMid t s ↔ ∃ c₁ c₂ : ℕ, ComputableInTimeAndSpace f encIn encMid
      (fun a => c₁ * t (encIn a).length + c₂) fun a => c₁ * s (encIn a).length + c₂ := Iff.rfl

/-- Membership in `FTISP` is exact uncharged computability in time `O(t n)` and space `O(s n)`. -/
theorem mem_FTISP_iff_computableInO {f : α → β} {t s : ℕ → ℕ} :
    f ∈ FTISP encIn encMid t s ↔
      ComputableInO f encIn encMid (fun a => t (encIn a).length) fun a => s (encIn a).length :=
  ⟨fun ⟨c₁, c₂, hf⟩ => ⟨c₁ + c₂, hf.mono (fun _ => by nlinarith) fun _ => by nlinarith⟩,
    fun ⟨c, hf⟩ => ⟨c, c, hf.mono (fun _ => (Nat.mul_succ _ _).le) fun _ => (Nat.mul_succ _ _).le⟩⟩

/-- Uncharged computability in time `O(T a)` and space `O(S a)` gives `FTISP` membership. -/
theorem FTISP_of_computableInO {f : α → β} {T S : α → ℕ} {t s : ℕ → ℕ}
    (h : ComputableInO f encIn encMid T S)
    (hT : ∀ a, T a ≤ t (encIn a).length) (hS : ∀ a, S a ≤ s (encIn a).length) :
    f ∈ FTISP encIn encMid t s :=
  mem_FTISP_iff_computableInO.mpr (h.weaken (.of_le hT) (.of_le hS))

/-- `FTISP` absorbs constant factors and additive constants in both bounds. -/
theorem FTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    FTISP encIn encMid t₁ s₁ ⊆ FTISP encIn encMid t₂ s₂ :=
  fun _ ⟨c₁, c₂, hf⟩ => ⟨c₁ * C, c₁ * C + c₂, hf.mono
    (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂)
    fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) c₁ c₂⟩

/-- `FTISP` is monotone in both bounds. -/
theorem FTISP_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    FTISP encIn encMid t₁ s₁ ⊆ FTISP encIn encMid t₂ s₂ :=
  FTISP_mono_of_le_mul_add (C := 1) (fun n => by linarith [ht n]) fun n => by linarith [hs n]

/-- `FTISP` depends on both bounds only eventually. -/
theorem FTISP_mono_of_eventually_le {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) :
    FTISP encIn encMid t₁ s₁ ⊆ FTISP encIn encMid t₂ s₂ := by
  obtain ⟨Ct, hCt⟩ := Nat.exists_le_mul_add_of_eventually_le ht
  obtain ⟨Cs, hCs⟩ := Nat.exists_le_mul_add_of_eventually_le hs
  exact FTISP_mono_of_le_mul_add (C := max Ct Cs)
    (fun n => by nlinarith [hCt n, le_max_left Ct Cs])
    (fun n => by nlinarith [hCs n, le_max_right Ct Cs])

/-- A decision problem lies in `TISP` exactly when its Boolean indicator lies in `FTISP`. -/
theorem mem_TISP_iff_indicator_mem_FTISP {A : Set α} {t s : ℕ → ℕ} :
    A ∈ TISP encIn t s ↔ indicator A ∈ FTISP encIn encBool t s := by
  rw [mem_TISP_iff_computableInO, mem_FTISP_iff_computableInO,
    computableInOWithOutput_iff_computableInO_and_length_le]
  exact ⟨fun h => h.1, fun h => ⟨h, 1, fun _ => by simp [encBool_apply]⟩⟩

/-- Forgetting the work-tape space bound places `FTISP` inside `FTIME`. -/
theorem FTISP_subset_FTIME {t s : ℕ → ℕ} : FTISP encIn encMid t s ⊆ FTIME encIn encMid t :=
  fun _ ⟨c₁, c₂, hf⟩ => ⟨c₁, c₂, fun n => c₁ * s n + c₂, hf⟩

/-- With equal time and space bounds, `FTISP` coincides with `FTIME`. -/
theorem FTISP_self_eq_FTIME {t : ℕ → ℕ} : FTISP encIn encMid t t = FTIME encIn encMid t := by
  refine Set.Subset.antisymm FTISP_subset_FTIME fun f ⟨c₁, c₂, _, hf⟩ => ?_
  obtain ⟨k, hk⟩ := hf.exists_space_linear
  refine ⟨(k + 1) * c₁, (k + 1) * c₂ + k, hk.mono
    (fun a => by nlinarith [Nat.le_mul_of_pos_left c₁ (Nat.succ_pos k)])
    fun a => by nlinarith⟩

/-- **Write-once output-length bound.** Every `f ∈ FTISP encIn encOut t s` has output length
`O(t n)`. -/
theorem length_enc_le_of_mem_FTISP {f : α → β} {t s : ℕ → ℕ} (hf : f ∈ FTISP encIn encMid t s) :
    ∃ c₁ c₂ : ℕ, ∀ a, (encMid (f a)).length ≤ c₁ * t (encIn a).length + c₂ :=
  let ⟨c₁, c₂, h⟩ := hf; ⟨c₁, c₂, h.length_le⟩

/-- **Zero-space identity.** `id` runs in linear time and zero work-tape space. -/
theorem id_mem_FTISP (enc : α ↪ List Bool) :
    (id : α → α) ∈ FTISP enc enc (fun n => n) (fun _ => 0) :=
  ⟨1, 1, computableInTimeAndSpace_id.mono (fun _ => by dsimp only; omega) fun _ => Nat.zero_le _⟩

/-! ### Output-bit extraction and low-space composition -/

private lemma affine_succ_le {c₁ c₂ a b : ℕ} (h : a ≤ b) :
    c₁ * a + c₂ + 1 ≤ (c₁ + c₂ + 1) * (b + 1) := by nlinarith

private lemma size_affine_le (c₁ c₂ m : ℕ) :
    Nat.size (c₁ * m + c₂) ≤ (2 * Nat.size (c₁ + c₂ + 1) + 2) * (Nat.size m + 1) := by
  nlinarith [Nat.size_add_le (c₁ * m) c₂, Nat.size_mul_le c₁ m,
    Nat.size_le_size (show c₁ ≤ c₁ + c₂ + 1 by omega),
    Nat.size_le_size (show c₂ ≤ c₁ + c₂ + 1 by omega)]

private lemma mul_cube_bound (a b c d e K : ℕ) (ha : a ≤ e * b) (hc : c ≤ K * d) :
    a * c ^ 3 ≤ e * K ^ 3 * (b * d ^ 3) :=
  (Nat.mul_le_mul ha (Nat.mul_pow K d 3 ▸ Nat.pow_le_pow_left hc 3)).trans_eq (by ring)

/-- **Output-bit extraction from `FTISP` into `TISP`.** If `f ∈ FTISP encIn encOut t s` with
monotone `t, s`, then deciding bit `i` of `encOut (f a)` from `(a, i)` lies in `TISP` with work
space `O(s n + Nat.size (t n) + 1)` without materializing `encOut (f a)`. For `encOut = encNat`,
`(encNat (f a)).getD i false = (f a).testBit i`. -/
theorem outputBit_mem_TISP_of_mem_FTISP {f : α → β} {t s : ℕ → ℕ}
    (hf : f ∈ FTISP encIn encMid t s) (ht : Monotone t) (hs : Monotone s) :
    {p : α × ℕ | (encMid (f p.1)).getD p.2 false = true} ∈
      TISP (encProd encIn encNat)
        (fun n => (t n + 1) * (n + 1) ^ 2 * (s n + Nat.size (t n) + 1) ^ 3)
        (fun n => s n + Nat.size (t n) + 1) := by
  obtain ⟨c₁, c₂, h⟩ := hf
  set C := c₁ + c₂ + 1
  set K := C + 2 * Nat.size C + 2
  have hlen (p : α × ℕ) : (encIn p.1).length ≤ (encProd encIn encNat p).length := by
    linarith [length_encProd encIn encNat p]
  have hS (p : α × ℕ) :
      c₁ * s (encIn p.1).length + c₂ + Nat.size (c₁ * t (encIn p.1).length + c₂) + 1 ≤
        K * (s (encProd encIn encNat p).length +
          Nat.size (t (encProd encIn encNat p).length) + 1) := by
    have := size_affine_le c₁ c₂ (t (encIn p.1).length)
    dsimp only [K, C] at *
    nlinarith [hs (hlen p), Nat.size_le_size (ht (hlen p))]
  refine TISP_mono_of_le_mul_add
    (t₁ := fun n => C * K ^ 3 * ((t n + 1) * (n + 1) ^ 2 * (s n + Nat.size (t n) + 1) ^ 3))
    (s₁ := fun n => K * (s n + Nat.size (t n) + 1)) (C := C * K ^ 3 + K)
    (fun _ => Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun _ => Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (setOf_mem_TISP_of_computableInO h.outputBit (fun p => mul_cube_bound _ _ _ _ C K
      ((Nat.mul_le_mul_right _ (affine_succ_le (ht (hlen p)))).trans_eq (Nat.mul_assoc ..))
      (hS p)) hS)

/-- **Recomputing low-space composition for `FTISP`.** If `f ∈ FTISP encIn encMid tf sf` and
`g ∈ FTISP encMid encOut tg sg`, with `tg'` and `sg'` bounding `tg` and `sg` at `|encMid (f a)|`,
then `g ∘ f` lies in `FTISP` with work space `O(sf n + sg' n + Nat.size n + Nat.size (tf n) + 1)`
without storing `encMid (f a)`. -/
theorem comp_mem_FTISP {f : α → β} {g : β → γ} {tf sf tg sg tg' sg' : ℕ → ℕ}
    (hf : f ∈ FTISP encIn encMid tf sf) (hg : g ∈ FTISP encMid encOut tg sg)
    (htg : ∀ a, tg (encMid (f a)).length ≤ tg' (encIn a).length)
    (hsg : ∀ a, sg (encMid (f a)).length ≤ sg' (encIn a).length) :
    g ∘ f ∈ FTISP encIn encOut
      (fun n => (tg' n + 1) * (tf n + 1) * (n + 1) ^ 2 *
        (sf n + sg' n + Nat.size n + Nat.size (tf n) + 1) ^ 3)
      (fun n => sf n + sg' n + Nat.size n + Nat.size (tf n) + 1) := by
  obtain ⟨cf₁, cf₂, hfm⟩ := hf
  obtain ⟨cg₁, cg₂, hgm⟩ := hg
  obtain ⟨c, hcomp⟩ := hfm.comp_space hgm
  set Cf := cf₁ + cf₂ + 1
  set Cg := cg₁ + cg₂ + 1
  set K := Cf + Cg + 2 * Nat.size Cf + 6
  have hS (a : α) :
      cf₁ * sf (encIn a).length + cf₂ + (cg₁ * sg (encMid (f a)).length + cg₂) +
        (encNat ((encIn a).length + 1)).length +
        (encNat ((encMid (f a)).length + 1)).length + 1 ≤
      K * (sf (encIn a).length + sg' (encIn a).length +
        Nat.size (encIn a).length + Nat.size (tf (encIn a).length) + 1) := by
    have hsucc (m : ℕ) : (encNat (m + 1)).length ≤ Nat.size m + 1 :=
      (length_encNat_add_le m 1).trans_eq (by rw [encNat_apply, Nat.size_eq_bits_len])
    have hmid : (encNat ((encMid (f a)).length + 1)).length ≤
        (2 * Nat.size Cf + 4) * (Nat.size (tf (encIn a).length) + 1) := by
      dsimp only [Cf] at *
      nlinarith [size_affine_le cf₁ cf₂ (tf (encIn a).length),
        (hsucc _).trans (Nat.add_le_add_right (Nat.size_le_size (hfm.length_le a)) 1)]
    dsimp only [K, Cf, Cg] at *
    nlinarith [hsucc (encIn a).length, hsg a]
  refine FTISP_of_computableInO (ComputableInO.of_bounds hcomp
    ⟨c * (Cg * Cf * K ^ 3), fun a => (Nat.mul_le_mul_left c (mul_cube_bound _ _ _ _ (Cg * Cf) K
      ((Nat.mul_le_mul_right (((encIn a).length + 1) ^ 2)
        (Nat.mul_le_mul (affine_succ_le (htg a)) (affine_succ_le le_rfl))).trans_eq (by ring))
      (hS a))).trans ((Nat.mul_assoc ..).symm.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
    ⟨c * K, fun a => (Nat.mul_le_mul_left c ((hS a).trans (Nat.mul_le_mul_left K
      (Nat.le_succ _)))).trans_eq (Nat.mul_assoc ..).symm⟩) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Pullback of `TISP` along an `FTISP` reduction.** -/
theorem preimage_mem_TISP_of_mem_FTISP {f : α → β} {B : Set β} {tf sf tg sg tg' sg' : ℕ → ℕ}
    (hf : f ∈ FTISP encIn encMid tf sf) (hB : B ∈ TISP encMid tg sg)
    (htg : ∀ a, tg (encMid (f a)).length ≤ tg' (encIn a).length)
    (hsg : ∀ a, sg (encMid (f a)).length ≤ sg' (encIn a).length) :
    f ⁻¹' B ∈ TISP encIn
      (fun n => (tg' n + 1) * (tf n + 1) * (n + 1) ^ 2 *
        (sf n + sg' n + Nat.size n + Nat.size (tf n) + 1) ^ 3)
      (fun n => sf n + sg' n + Nat.size n + Nat.size (tf n) + 1) := by
  rw [mem_TISP_iff_indicator_mem_FTISP] at hB ⊢
  exact (show indicator (f ⁻¹' B) = indicator B ∘ f from funext fun a => by simp [indicator]) ▸
    comp_mem_FTISP hf hB htg hsg

/-! ### Non-vacuity and boundary witnesses -/

-- Positive witness: `id` emits `n` output bits in `O(1)` (even `0`) work space.
private example :
    (id : List Bool → List Bool) ∈ FTISP encBits encBits (fun n => n + 1) (fun _ => 1) :=
  FTISP_mono (fun n => Nat.le_succ n) (fun _ => Nat.zero_le 1) (id_mem_FTISP encBits)

-- Strict separation from output-charged computability (`id` emits unbounded output in `0` space).
private example :
    (id : List Bool → List Bool) ∈ FTISP encBits encBits (fun n => n) (fun _ => 0) ∧
    ¬ ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits
      (fun w => w.length) (fun _ => 0) := by
  refine ⟨id_mem_FTISP encBits, fun ⟨c, _, hlen⟩ => ?_⟩
  have h := hlen (List.replicate (c + 1) true)
  simp only [id_eq, encBits_apply, List.length_replicate, zero_add, mul_one] at h
  omega

-- Negative witness: quadratic output length cannot lie in linear-time `FTISP`.
private example :
    (fun w : List Bool => List.replicate (w.length ^ 2) true) ∉
      FTISP encBits encBits (fun n => n) (fun n => n) := by
  rintro ⟨c₁, c₂, h⟩
  have := h.length_le (List.replicate (c₁ + c₂ + 1) true)
  simp only [encBits_apply, List.length_replicate] at this
  nlinarith

-- Non-vacuity of output-bit extraction on a concrete input-reading transducer (`id`).
private example :
    {p : List Bool × ℕ | p.1.getD p.2 false = true} ∈
      TISP (encProd encBits encNat)
        (fun n => (n + 1) * (n + 1) ^ 2 * (Nat.size n + 1) ^ 3) (fun n => Nat.size n + 1) := by
  simpa only [id_eq, encBits_apply, Nat.zero_add] using
    outputBit_mem_TISP_of_mem_FTISP (id_mem_FTISP encBits) monotone_id monotone_const

end Cslib.Complexity
