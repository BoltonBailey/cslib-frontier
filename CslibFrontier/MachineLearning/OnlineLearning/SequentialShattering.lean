/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Littlestone
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.SumRing

/-!
# Sequential Shattering and Sequential Covering Bounds

Given a domain `α`, a complete rooted binary `α`-labeled tree of depth `d` (`SeqTree α d`)
assigns an element of `α` to each binary prefix of length `< d`. Sequential shattering of
binary classes (`SeqShatters`) recovers the Littlestone mistake-tree dimension
[RakhlinSridharanTewari2015, Definition 6], while sequential fat-shattering at scale `γ`
(`SeqFatShatters`, `seqFatDim`) extends this notion to real-valued function classes
[RakhlinSridharanTewari2015, Definition 7].

For discrete `{0, …, K}`-valued classes with scale-`1` sequential fat-shattering dimension at
most `d`, we prove the sequential Sauer–Shelah covering bound of Rakhlin, Sridharan, and Tewari
[RakhlinSridharanTewari2015, §6, Theorem 5, p. 122]: on every depth-`n` instance tree
`x : SeqTree α n`, there is a covering family `V` of depth-`n` label trees of cardinality at most
`seqCoverSum K n d = ∑ i ∈ range (d + 1), n.choose i * K ^ i`, bounded by `(e * K * n / d) ^ d`
when `d ≤ n` and `1 ≤ K` and equal to `(K + 1) ^ n` when `n ≤ d`. Specializing to `K = 1` gives
the binary bound `∑ i ∈ range (d + 1), n.choose i ≤ (e * n / d) ^ d` for classes of Littlestone
dimension at most `d`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.SeqTree`: complete rooted binary `α`-labeled trees
  of depth `d`.
* `Cslib.MachineLearning.OnlineLearning.SeqShatters`: sequential shattering of an `α`-labeled
  tree by a Boolean concept class.
* `Cslib.MachineLearning.OnlineLearning.SeqFatShatters`,
  `Cslib.MachineLearning.OnlineLearning.seqFatDim`: sequential fat-shattering and sequential
  fat-shattering dimension at scale `γ`.
* `Cslib.MachineLearning.OnlineLearning.finClassToReal`,
  `Cslib.MachineLearning.OnlineLearning.boolClassToReal`: real-valued embeddings of
  `Fin n`-valued and `Bool`-valued function classes.
* `Cslib.MachineLearning.OnlineLearning.IsSeqTreeCover`: zero-cover predicate for a family of
  label trees over an instance tree `x`.
* `Cslib.MachineLearning.OnlineLearning.seqCoverSum`: the combinatorial sequential covering
  bound `∑ i ∈ range (d + 1), n.choose i * K ^ i`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.exists_seqShatters_iff_hasMistakeTree` and
  `Cslib.MachineLearning.OnlineLearning.seqLittlestoneDim_eq_littlestoneDim`: equivalence
  between sequential tree shattering and the Littlestone mistake-tree dimension.
* `Cslib.MachineLearning.OnlineLearning.seqFatDim_bool_one_eq_littlestoneDim`: at scale `1`,
  the sequential fat-shattering dimension of a `{0, 1}`-valued class equals its Littlestone
  dimension.
* `Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_of_seqFatDim_le` and
  `Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_le_exp_pow`: the
  Rakhlin–Sridharan–Tewari sequential Sauer–Shelah tree-covering bound (Theorem 5) and its
  exponential upper bound `(e * K * n / d) ^ d`.
* `Cslib.MachineLearning.OnlineLearning.seqCoverSum_eq_add_one_pow_of_le`: for `n ≤ d`,
  `seqCoverSum K n d = (K + 1) ^ n`.
* `Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_of_littlestoneDim_le` and
  `Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_le_exp_pow`: binary
  specialization in terms of `littlestoneDim`.

## References

* [A. Rakhlin, K. Sridharan, A. Tewari, *Sequential complexities and uniform martingale laws
  of large numbers*][RakhlinSridharanTewari2015]
-/

public section

open Finset
open Cslib.MachineLearning.OnlineLearning.MistakeBound

namespace Cslib.MachineLearning.OnlineLearning

/-! ### Complete binary labeled trees -/

/-- A complete rooted binary tree of depth `d` whose internal nodes are labeled by `α`. -/
inductive SeqTree.{u} (α : Type u) : ℕ → Type u where
  /-- The empty tree of depth `0`. -/
  | nil : SeqTree α 0
  /-- An internal node labeled by `root` with `left` (`false`) and `right` (`true`) subtrees
  of depth `d`. -/
  | branch {d : ℕ} (root : α) (left right : SeqTree α d) : SeqTree α (d + 1)
  deriving DecidableEq

namespace SeqTree

variable {α β : Type*}

/-- The constant depth-`d` tree assigning label `a` to every internal node. -/
def const (a : α) : (d : ℕ) → SeqTree α d
  | 0 => .nil
  | d + 1 => .branch a (const a d) (const a d)

instance instInhabited [Inhabited α] (d : ℕ) : Inhabited (SeqTree α d) :=
  ⟨const default d⟩

/-- Evaluate the node label at depth `i` along the root-to-leaf path `ε : Fin d → Bool`,
following `left` on `false` and `right` on `true`. -/
def evalPath : {d : ℕ} → SeqTree α d → (Fin d → Bool) → Fin d → α
  | 0, .nil, _, i => i.elim0
  | _ + 1, .branch r l rt, ε, i =>
    Fin.cases r (fun j => (if ε 0 then rt else l).evalPath (ε ∘ Fin.succ) j) i

@[simp]
theorem evalPath_branch_zero {d : ℕ} (r : α) (l rt : SeqTree α d) (ε : Fin (d + 1) → Bool) :
    (SeqTree.branch r l rt).evalPath ε 0 = r := by rfl

@[simp]
theorem evalPath_branch_succ {d : ℕ} (r : α) (l rt : SeqTree α d) (ε : Fin (d + 1) → Bool)
    (j : Fin d) :
    (SeqTree.branch r l rt).evalPath ε j.succ =
      (if ε 0 then rt else l).evalPath (ε ∘ Fin.succ) j := by rfl

@[simp]
theorem evalPath_const (a : α) :
    ∀ {d : ℕ} (ε : Fin d → Bool) (i : Fin d), (const a d).evalPath ε i = a
  | 0, _, i => i.elim0
  | _ + 1, ε, i => Fin.cases rfl (fun j => by
      simp only [const, evalPath_branch_succ]
      split_ifs <;> exact evalPath_const a (ε ∘ Fin.succ) j) i

/-- The node reached at depth `i` depends only on the strict prefix `ε 0, …, ε (i - 1)`. -/
theorem evalPath_congr :
    ∀ {d : ℕ} (t : SeqTree α d) {ε₁ ε₂ : Fin d → Bool} {i : Fin d},
      (∀ j : Fin d, j < i → ε₁ j = ε₂ j) → t.evalPath ε₁ i = t.evalPath ε₂ i
  | 0, .nil, _, _, i, _ => i.elim0
  | _ + 1, .branch r l rt, ε₁, ε₂, i, h => Fin.cases (fun _ => rfl) (fun j h => by
      simp only [evalPath_branch_succ, h 0 (Fin.succ_pos j)]
      exact evalPath_congr _ fun k hk => h k.succ (Fin.succ_lt_succ_iff.mpr hk)) i h

/-- Map a function over every node label of a complete binary tree. -/
def map (g : α → β) : {d : ℕ} → SeqTree α d → SeqTree β d
  | 0, .nil => .nil
  | _ + 1, .branch r l rt => .branch (g r) (l.map g) (rt.map g)

@[simp]
theorem evalPath_map (g : α → β) :
    ∀ {d : ℕ} (t : SeqTree α d) (ε : Fin d → Bool) (i : Fin d),
      (t.map g).evalPath ε i = g (t.evalPath ε i)
  | 0, .nil, _, i => i.elim0
  | _ + 1, .branch r l rt, ε, i => Fin.cases rfl (fun j => by
      simp only [map, evalPath_branch_succ]
      split_ifs <;> exact evalPath_map g _ _ j) i

end SeqTree

/-! ### Sequential shattering and Littlestone dimension -/

/-- A Boolean concept class `H` sequentially shatters an `α`-labeled tree `x` of depth `d`
if every root-to-leaf path `ε : Fin d → Bool` is realized along `x` by some `h ∈ H`
[RakhlinSridharanTewari2015, Definition 6]. -/
@[expose] def SeqShatters {α : Type*} (H : Set (α → Bool)) {d : ℕ} (x : SeqTree α d) : Prop :=
  ∀ ε : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d, h (x.evalPath ε i) = ε i

/-- The depth-`0` tree is sequentially shattered iff the class is nonempty. -/
theorem seqShatters_nil_iff {α : Type*} {H : Set (α → Bool)} :
    SeqShatters H (.nil : SeqTree α 0) ↔ H.Nonempty :=
  ⟨fun h => (h Fin.elim0).elim fun f hf => ⟨f, hf.1⟩,
    fun ⟨f, hf⟩ _ => ⟨f, hf, fun i => i.elim0⟩⟩

/-- Recursive characterization of sequential shattering at a branching node. -/
theorem seqShatters_branch_iff {α : Type*} {H : Set (α → Bool)} {d : ℕ}
    {r : α} {l rt : SeqTree α d} :
    SeqShatters H (.branch r l rt) ↔
      SeqShatters {h ∈ H | h r = false} l ∧ SeqShatters {h ∈ H | h r = true} rt := by
  have hchild : ∀ (h : SeqShatters H (.branch r l rt)) (b : Bool),
      SeqShatters {f ∈ H | f r = b} (if b then rt else l) := fun h b ε => by
    obtain ⟨f, hf, hpath⟩ := h (Fin.cons b ε)
    exact ⟨f, ⟨hf, by simpa using hpath 0⟩, fun j => by simpa using hpath j.succ⟩
  refine ⟨fun h => ⟨hchild h false, hchild h true⟩, fun ⟨hl, hrt⟩ ε => ?_⟩
  obtain ⟨f, ⟨hf, hfr⟩, hpath⟩ := (show SeqShatters {f ∈ H | f r = ε 0} (if ε 0 then rt else l) by
    cases ε 0 <;> [exact hl; exact hrt]) (ε ∘ Fin.succ)
  exact ⟨f, hf, Fin.cases hfr fun j => by simpa using hpath j⟩

/-- Sequential shattering of some depth-`d` `SeqTree` coincides with `HasMistakeTree d H`. -/
theorem exists_seqShatters_iff_hasMistakeTree {α : Type*} :
    ∀ {d : ℕ} {H : Set (α → Bool)},
      (∃ x : SeqTree α d, SeqShatters H x) ↔ HasMistakeTree d H
  | 0, H => Iff.trans ⟨fun ⟨.nil, h⟩ => seqShatters_nil_iff.mp h,
      fun h => ⟨.nil, seqShatters_nil_iff.mpr h⟩⟩ hasMistakeTree_zero.symm
  | d + 1, H => by
    rw [hasMistakeTree_succ_bool]
    have hvs (r : α) (b : Bool) :
        (versionSpace H [(r, b)] : Set (α → Bool)) = {h ∈ H | h r = b} :=
      Set.ext fun h => by simp [versionSpace]
    refine ⟨fun ⟨.branch r l rt, hx⟩ =>
        let ⟨hl, hrt⟩ := seqShatters_branch_iff.mp hx
        ⟨r, fun b => hvs r b ▸ by
          cases b <;> exact exists_seqShatters_iff_hasMistakeTree.mp ⟨_, ‹_›⟩⟩,
      fun ⟨r, hr⟩ =>
        let ⟨l, hl⟩ := exists_seqShatters_iff_hasMistakeTree.mpr (hvs r false ▸ hr false)
        let ⟨rt, hrt⟩ := exists_seqShatters_iff_hasMistakeTree.mpr (hvs r true ▸ hr true)
        ⟨.branch r l rt, seqShatters_branch_iff.mpr ⟨hl, hrt⟩⟩⟩

/-- The supremum of sequentially shattered tree depths coincides with `littlestoneDim H`. -/
theorem seqLittlestoneDim_eq_littlestoneDim {α : Type*} (H : Set (α → Bool)) :
    (⨆ (d : ℕ) (_ : ∃ x : SeqTree α d, SeqShatters H x), (d : ℕ∞)) = littlestoneDim H :=
  le_antisymm
    (iSup₂_le fun _ hd =>
      le_littlestoneDim_of_hasMistakeTree (exists_seqShatters_iff_hasMistakeTree.mp hd))
    (littlestoneDim_le_iff.mpr fun d hd =>
      le_iSup₂_of_le d (exists_seqShatters_iff_hasMistakeTree.mpr hd) le_rfl)

/-! ### Sequential fat-shattering dimension -/

/-- A real-valued function class `F` sequentially shatters an `α`-labeled tree `x` of depth `d`
at scale `γ` if there is a real-valued witness tree `s` of depth `d` such that every sign path
`ε : Fin d → Bool` is realized with margin `γ / 2` by some `f ∈ F`
[RakhlinSridharanTewari2015, Definition 7]. -/
@[expose] def SeqFatShatters {α : Type*} (F : Set (α → ℝ)) (γ : ℝ) {d : ℕ}
    (x : SeqTree α d) : Prop :=
  ∃ s : SeqTree ℝ d, ∀ ε : Fin d → Bool, ∃ f ∈ F, ∀ i : Fin d,
    γ / 2 ≤ (if ε i then (1 : ℝ) else -1) * (f (x.evalPath ε i) - s.evalPath ε i)

/-- The sequential fat-shattering dimension of `F` at scale `γ`, valued in `ℕ∞`
[RakhlinSridharanTewari2015, Definition 7]. -/
noncomputable def seqFatDim {α : Type*} (F : Set (α → ℝ)) (γ : ℝ) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ x : SeqTree α d, SeqFatShatters F γ x), (d : ℕ∞)

/-- Sequential fat-shattering is monotone in the function class. -/
theorem SeqFatShatters.mono {α : Type*} {F F' : Set (α → ℝ)} {γ : ℝ} {d : ℕ}
    {x : SeqTree α d} (hx : SeqFatShatters F γ x) (hsub : F ⊆ F') :
    SeqFatShatters F' γ x :=
  hx.imp fun _ hs ε => (hs ε).imp fun _ hf => ⟨hsub hf.1, hf.2⟩

/-- Sequential fat-shattering is antitone in the scale parameter `γ`. -/
theorem SeqFatShatters.anti_scale {α : Type*} {F : Set (α → ℝ)} {γ₁ γ₂ : ℝ} {d : ℕ}
    {x : SeqTree α d} (hx : SeqFatShatters F γ₂ x) (hγ : γ₁ ≤ γ₂) :
    SeqFatShatters F γ₁ x :=
  hx.imp fun _ hs ε => (hs ε).imp fun _ hf =>
    ⟨hf.1, fun i => (div_le_div_of_nonneg_right hγ zero_le_two).trans (hf.2 i)⟩

/-- The depth-`0` tree is sequentially fat-shattered at any scale iff `F` is nonempty. -/
theorem seqFatShatters_nil_iff {α : Type*} {F : Set (α → ℝ)} {γ : ℝ} :
    SeqFatShatters F γ (.nil : SeqTree α 0) ↔ F.Nonempty :=
  ⟨fun ⟨_, hs⟩ => (hs Fin.elim0).elim fun f hf => ⟨f, hf.1⟩,
    fun ⟨f, hf⟩ => ⟨.nil, fun _ => ⟨f, hf, fun i => i.elim0⟩⟩⟩

/-- Recursive characterization of sequential fat-shattering at a branching node. -/
theorem seqFatShatters_branch_iff {α : Type*} {F : Set (α → ℝ)} {γ : ℝ} {d : ℕ}
    {r : α} {l rt : SeqTree α d} :
    SeqFatShatters F γ (.branch r l rt) ↔
      ∃ s₀ : ℝ,
        SeqFatShatters {f ∈ F | f r ≤ s₀ - γ / 2} γ l ∧
        SeqFatShatters {f ∈ F | s₀ + γ / 2 ≤ f r} γ rt := by
  refine ⟨fun ⟨.branch s₀ sl srt, hs⟩ => ?_, fun ⟨s₀, ⟨sl, hl⟩, ⟨srt, hrt⟩⟩ => ?_⟩
  · have hchild (b : Bool) :
        SeqFatShatters {f ∈ F | γ / 2 ≤ (if b then (1 : ℝ) else -1) * (f r - s₀)} γ
          (if b then rt else l) :=
      ⟨if b then srt else sl, fun ε => by
        obtain ⟨f, hf, hpath⟩ := hs (Fin.cons b ε)
        exact ⟨f, ⟨hf, by simpa using hpath 0⟩, fun j => by cases b <;> simpa using hpath j.succ⟩⟩
    exact ⟨s₀, (hchild false).mono fun f ⟨hf, h0⟩ => ⟨hf, by linarith [by simpa using h0]⟩,
      (hchild true).mono fun f ⟨hf, h0⟩ => ⟨hf, by linarith [by simpa using h0]⟩⟩
  · refine ⟨.branch s₀ sl srt, fun ε => ?_⟩
    cases h0 : ε 0
    · obtain ⟨f, ⟨hf, hfr⟩, hpath⟩ := hl (ε ∘ Fin.succ)
      exact ⟨f, hf, Fin.cases (by simpa [h0] using by linarith) fun j => by
        simpa [h0] using hpath j⟩
    · obtain ⟨f, ⟨hf, hfr⟩, hpath⟩ := hrt (ε ∘ Fin.succ)
      exact ⟨f, hf, Fin.cases (by simpa [h0] using by linarith) fun j => by
        simpa [h0] using hpath j⟩

/-- Every sequentially fat-shattered tree bounds `seqFatDim` from below. -/
theorem SeqFatShatters.le_seqFatDim {α : Type*} {F : Set (α → ℝ)} {γ : ℝ} {d : ℕ}
    {x : SeqTree α d} (hx : SeqFatShatters F γ x) : (d : ℕ∞) ≤ seqFatDim F γ :=
  le_iSup₂_of_le d ⟨x, hx⟩ le_rfl

/-- Upper-bound characterization of `seqFatDim`. -/
theorem seqFatDim_le_iff {α : Type*} {F : Set (α → ℝ)} {γ : ℝ} {m : ℕ∞} :
    seqFatDim F γ ≤ m ↔ ∀ (d : ℕ) (x : SeqTree α d), SeqFatShatters F γ x → (d : ℕ∞) ≤ m := by
  simp only [seqFatDim, iSup₂_le_iff, forall_exists_index]

/-- `seqFatDim` is monotone in the function class. -/
theorem seqFatDim_mono {α : Type*} {F F' : Set (α → ℝ)} (hsub : F ⊆ F') (γ : ℝ) :
    seqFatDim F γ ≤ seqFatDim F' γ :=
  seqFatDim_le_iff.mpr fun _ _ hx => (hx.mono hsub).le_seqFatDim

/-- Embed a discrete `Fin n`-valued class into real-valued functions via `ℕ → ℝ`. -/
@[expose] def finClassToReal {α : Type*} {n : ℕ} (H : Set (α → Fin n)) : Set (α → ℝ) :=
  (fun h a => ((h a : ℕ) : ℝ)) '' H

/-- Embed a Boolean concept class into `{0, 1} ⊆ ℝ` via `Bool.toNat`. -/
@[expose] def boolClassToReal {α : Type*} (H : Set (α → Bool)) : Set (α → ℝ) :=
  (fun h a => ((h a).toNat : ℝ)) '' H

/-- At scale `1`, sequential fat-shattering of a `{0, 1}`-embedded Boolean class coincides
with ordinary sequential shattering. -/
theorem seqFatShatters_boolClassToReal_one_iff {α : Type*} {H : Set (α → Bool)} {d : ℕ}
    {x : SeqTree α d} :
    SeqFatShatters (boolClassToReal H) 1 x ↔ SeqShatters H x := by
  refine ⟨fun ⟨s, hs⟩ ε => ?_, fun hx => ⟨SeqTree.const (1 / 2) d, fun ε => ?_⟩⟩
  · obtain ⟨_, ⟨h, hh, rfl⟩, hpath⟩ := hs ε
    refine ⟨h, hh, fun i => ?_⟩
    have hi := hpath i
    obtain ⟨_, ⟨h', -, rfl⟩, hpath'⟩ := hs (Function.update ε i (!ε i))
    have hi' := hpath' i
    rw [SeqTree.evalPath_congr s fun j hj => Function.update_of_ne hj.ne (!ε i) ε,
      SeqTree.evalPath_congr x fun j hj => Function.update_of_ne hj.ne (!ε i) ε,
      Function.update_self] at hi'
    cases hε : ε i <;> cases hhx : h (x.evalPath ε i) <;> cases hhx' : h' (x.evalPath ε i) <;>
      simp only [hε, hhx, hhx', Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at hi hi' ⊢ <;>
      linarith
  · obtain ⟨h, hh, hpath⟩ := hx ε
    refine ⟨fun a => ((h a).toNat : ℝ), ⟨h, hh, rfl⟩, fun i => ?_⟩
    simp only [SeqTree.evalPath_const, hpath i]
    cases ε i <;> norm_num

/-- At scale `1`, the sequential fat-shattering dimension of a `{0, 1}`-valued class equals
its Littlestone dimension [RakhlinSridharanTewari2015, §6, pp. 121–122]. -/
theorem seqFatDim_bool_one_eq_littlestoneDim {α : Type*} (H : Set (α → Bool)) :
    seqFatDim (boolClassToReal H) 1 = littlestoneDim H := by
  simp only [seqFatDim, seqFatShatters_boolClassToReal_one_iff,
    seqLittlestoneDim_eq_littlestoneDim]

/-! ### Rakhlin–Sridharan–Tewari sequential Sauer–Shelah tree-covering bound -/

/-- The sequential Sauer–Shelah covering bound `∑ i ∈ range (d + 1), n.choose i * K ^ i` for
`{0, …, K}`-valued classes of scale-`1` sequential fat-shattering dimension at most `d` on
depth-`n` trees [RakhlinSridharanTewari2015, Theorem 5]. -/
@[expose] def seqCoverSum (K n d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), n.choose i * K ^ i

@[simp]
theorem seqCoverSum_zero_left (n d : ℕ) : seqCoverSum 0 n d = 1 := by
  simp [seqCoverSum, Finset.sum_range_succ']

@[simp]
theorem seqCoverSum_zero_mid (K d : ℕ) : seqCoverSum K 0 d = 1 := by
  simp [seqCoverSum, Finset.sum_range_succ']

@[simp]
theorem seqCoverSum_zero_right (K n : ℕ) : seqCoverSum K n 0 = 1 := by
  simp [seqCoverSum]

@[simp]
theorem seqCoverSum_one_left (n d : ℕ) :
    seqCoverSum 1 n d = ∑ i ∈ Finset.range (d + 1), n.choose i := by
  simp [seqCoverSum]

/-- Pascal recurrence for `seqCoverSum`. -/
theorem seqCoverSum_succ (K n d : ℕ) :
    seqCoverSum K (n + 1) (d + 1) = seqCoverSum K n (d + 1) + K * seqCoverSum K n d := by
  simp only [seqCoverSum]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => n.choose i * K ^ i)]
  sum_ring [Nat.choose_succ_succ', Nat.choose_zero_right, pow_zero, pow_succ]

/-- When `n ≤ d`, `seqCoverSum K n d` collapses to the full tree count `(K + 1) ^ n`
[RakhlinSridharanTewari2015, Theorem 5]. -/
theorem seqCoverSum_eq_add_one_pow_of_le {K n d : ℕ} (hnd : n ≤ d) :
    seqCoverSum K n d = (K + 1) ^ n := by
  rw [seqCoverSum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnd))]
  · rw [add_pow]
    exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one, Nat.cast_id, mul_comm]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by grind), zero_mul]

/-- Exponential upper bound `seqCoverSum K n d ≤ (e * K * n / d) ^ d` for `d ≤ n` and `1 ≤ K`
[RakhlinSridharanTewari2015, §6, Theorem 5, p. 122]. -/
theorem seqCoverSum_le_exp_mul_div_pow {K n d : ℕ} (hK : 1 ≤ K) (hdn : d ≤ n) :
    (seqCoverSum K n d : ℝ) ≤ (Real.exp 1 * K * n / d) ^ d := by
  refine ((show (seqCoverSum K n d : ℝ) ≤
      (∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ)) * (K : ℝ) ^ d by
    rw [seqCoverSum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hK) (by grind))
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
    (Cslib.sum_choose_le_exp_one_mul_div_pow hdn) (by positivity))).trans_eq ?_
  rw [← mul_pow]
  ring_nf

/-- Padded enumeration of a finite set `S` of size at most `B` by `Fin B`, covering `S`. -/
private theorem exists_padded_enum {γ : Type*} [Inhabited γ] {B : ℕ} (S : Finset γ)
    (hS : S.card ≤ B) :
    ∃ f : Fin B → γ, ∀ u ∈ S, ∃ t : Fin B, f t = u := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun t => if h : t.val < S.card then (e ⟨t.val, h⟩).val else default, fun u hu =>
    ⟨⟨(e.symm ⟨u, hu⟩).val, (e.symm ⟨u, hu⟩).isLt.trans_le hS⟩, by
      simp only [(e.symm ⟨u, hu⟩).isLt, ↓reduceDIte, Fin.eta]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩⟩

/-- A finite set `V` of depth-`n` label trees is a **sequential `0`-cover** of `H` on an instance
tree `x` if for every `h ∈ H` and sign path `ε : Fin n → Bool`, some `v ∈ V` agrees with `h ∘ x`
at every depth along `ε` [RakhlinSridharanTewari2015]. -/
@[expose] def IsSeqTreeCover {α β : Type*} {n : ℕ} (H : Set (α → β)) (x : SeqTree α n)
    (V : Finset (SeqTree β n)) : Prop :=
  ∀ h ∈ H, ∀ ε : Fin n → Bool, ∃ v ∈ V, ∀ i : Fin n, v.evalPath ε i = h (x.evalPath ε i)

/-- Pair left and right depth-`n` subtree covers for a fixed root label `b` into at most
`B` depth-`(n + 1)` trees whenever `VL.card ≤ B` and `VR.card ≤ B`. -/
private theorem pair_branch_covers {α β : Type*} [Inhabited β] {n B : ℕ} (r : α) (b : β)
    {xL xR : SeqTree α n} {H : Set (α → β)} (hroot : ∀ h ∈ H, h r = b)
    {VL VR : Finset (SeqTree β n)} (hL : VL.card ≤ B) (hR : VR.card ≤ B)
    (hcL : IsSeqTreeCover H xL VL) (hcR : IsSeqTreeCover H xR VR) :
    ∃ V : Finset (SeqTree β (n + 1)),
      V.card ≤ B ∧ IsSeqTreeCover H (.branch r xL xR) V := by
  classical
  obtain ⟨fL, hfL⟩ := exists_padded_enum VL hL
  obtain ⟨fR, hfR⟩ := exists_padded_enum VR hR
  refine ⟨Finset.univ.image fun t : Fin B => SeqTree.branch b (fL t) (fR t),
    Finset.card_image_le.trans (by simp), fun h hh ε => ?_⟩
  cases h0 : ε 0
  · obtain ⟨u, hu, hup⟩ := hcL h hh (ε ∘ Fin.succ)
    obtain ⟨t, rfl⟩ := hfL u hu
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t),
      Fin.cases (hroot h hh).symm fun j => by simpa [h0] using hup j⟩
  · obtain ⟨w, hw, hwp⟩ := hcR h hh (ε ∘ Fin.succ)
    obtain ⟨t, rfl⟩ := hfR w hw
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t),
      Fin.cases (hroot h hh).symm fun j => by simpa [h0] using hwp j⟩

/-- Combine scale-`1` shattered subtrees for two strictly ordered discrete root values `b₁ < b₂`
into a depth-`(d + 1)` scale-`1` shattered tree using midpoint witness `(b₁ + b₂) / 2`. -/
private theorem seqFatShatters_branch_of_lt {α : Type*} {K d : ℕ} {H : Set (α → Fin (K + 1))}
    (r : α) {b₁ b₂ : Fin (K + 1)} (hlt : b₁.val < b₂.val) {t₁ t₂ : SeqTree α d}
    (ht₁ : SeqFatShatters (finClassToReal {h ∈ H | h r = b₁}) 1 t₁)
    (ht₂ : SeqFatShatters (finClassToReal {h ∈ H | h r = b₂}) 1 t₂) :
    SeqFatShatters (finClassToReal H) 1 (.branch r t₁ t₂) := by
  have hgap : ((b₁ : ℕ) : ℝ) + 1 ≤ (b₂ : ℕ) := by exact_mod_cast hlt
  exact seqFatShatters_branch_iff.mpr ⟨((b₁ : ℕ) + (b₂ : ℕ) : ℝ) / 2,
    ht₁.mono fun _ ⟨h, ⟨hh, hhr⟩, hf⟩ => ⟨⟨h, hh, hf⟩, by
      linarith [congrFun hf r, congrArg (fun x : Fin (K + 1) => ((x : ℕ) : ℝ)) hhr]⟩,
    ht₂.mono fun _ ⟨h, ⟨hh, hhr⟩, hf⟩ => ⟨⟨h, hh, hf⟩, by
      linarith [congrFun hf r, congrArg (fun x : Fin (K + 1) => ((x : ℕ) : ℝ)) hhr]⟩⟩

/-- Two distinct discrete root labels `b₁ ≠ b₂` cannot both admit depth-`d` scale-`1` shattered
subtrees when `H` admits no depth-`(d + 1)` scale-`1` shattered tree. -/
private theorem eq_of_seqFatShatters_root_fibers {α : Type*} {K d : ℕ}
    {H : Set (α → Fin (K + 1))}
    (hH : ∀ t : SeqTree α (d + 1), ¬ SeqFatShatters (finClassToReal H) 1 t)
    (r : α) {b₁ b₂ : Fin (K + 1)} {t₁ t₂ : SeqTree α d}
    (ht₁ : SeqFatShatters (finClassToReal {h ∈ H | h r = b₁}) 1 t₁)
    (ht₂ : SeqFatShatters (finClassToReal {h ∈ H | h r = b₂}) 1 t₂) :
    b₁ = b₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hH (.branch r t₁ t₂) (seqFatShatters_branch_of_lt r hlt ht₁ ht₂)
  · exact hH (.branch r t₂ t₁) (seqFatShatters_branch_of_lt r hgt ht₂ ht₁)

/-- Induction helper for `exists_seqTree_cover_of_seqFatDim_le`, phrased in terms of the absence
of scale-`1` shattered trees of depth `d + 1`. -/
private theorem exists_seqTree_cover_of_not_seqFatShatters {α : Type*} (K : ℕ) :
    ∀ (n d : ℕ) {H : Set (α → Fin (K + 1))}
      (_hH : ∀ t : SeqTree α (d + 1), ¬ SeqFatShatters (finClassToReal H) 1 t)
      (x : SeqTree α n),
      ∃ V : Finset (SeqTree (Fin (K + 1)) n),
        V.card ≤ seqCoverSum K n d ∧ IsSeqTreeCover H x V
  | 0, _, _, _, .nil =>
    ⟨{.nil}, by simp, fun _ _ _ => ⟨.nil, Finset.mem_singleton_self _, fun i => i.elim0⟩⟩
  | n + 1, 0, H, hH, .branch r xL xR => by
    rcases H.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
    · exact ⟨∅, by simp, fun _ hf => hf.elim⟩
    have hconst : ∀ h ∈ H, h r = h₀ r := fun h hh => eq_of_seqFatShatters_root_fibers hH r
      (seqFatShatters_nil_iff.mpr ⟨_, _, ⟨hh, rfl⟩, rfl⟩)
      (seqFatShatters_nil_iff.mpr ⟨_, _, ⟨hh₀, rfl⟩, rfl⟩)
    obtain ⟨VL, hVL, hcovL⟩ := exists_seqTree_cover_of_not_seqFatShatters K n 0 hH xL
    obtain ⟨VR, hVR, hcovR⟩ := exists_seqTree_cover_of_not_seqFatShatters K n 0 hH xR
    simpa only [seqCoverSum_zero_right] using
      pair_branch_covers r (h₀ r) hconst (by simpa using hVL) (by simpa using hVR) hcovL hcovR
  | n + 1, d + 1, H, hH, .branch r xL xR => by
    classical
    let Hj (b : Fin (K + 1)) : Set (α → Fin (K + 1)) := {h ∈ H | h r = b}
    let Big (b : Fin (K + 1)) : Prop :=
      ∃ t : SeqTree α (d + 1), SeqFatShatters (finClassToReal (Hj b)) 1 t
    let bStar : Fin (K + 1) := if h : ∃ b, Big b then h.choose else 0
    have hper (b : Fin (K + 1)) : ∃ Vb : Finset (SeqTree (Fin (K + 1)) (n + 1)),
        Vb.card ≤ seqCoverSum K n (if b = bStar then d + 1 else d) ∧
        IsSeqTreeCover (Hj b) (.branch r xL xR) Vb := by
      have hHb : ∀ t : SeqTree α ((if b = bStar then d + 1 else d) + 1),
          ¬ SeqFatShatters (finClassToReal (Hj b)) 1 t := by
        by_cases hb : b = bStar
        · rw [ite_eq_left hb]
          exact fun t ht => hH t (ht.mono (Set.image_mono fun _ hf => hf.left))
        · rw [ite_eq_right hb]
          exact fun t ht =>
            let hex : ∃ b', Big b' := ⟨b, t, ht⟩
            hb ((show bStar = hex.choose by simp only [bStar, hex, ↓reduceDIte]) ▸
              eq_of_seqFatShatters_root_fibers hH r ht hex.choose_spec.choose_spec)
      obtain ⟨VL, hVL, hcL⟩ := exists_seqTree_cover_of_not_seqFatShatters K n _ hHb xL
      obtain ⟨VR, hVR, hcR⟩ := exists_seqTree_cover_of_not_seqFatShatters K n _ hHb xR
      exact pair_branch_covers r b (fun _ hh => hh.2) hVL hVR hcL hcR
    choose Vb hVb_card hVb_cov using hper
    refine ⟨Finset.univ.biUnion Vb,
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => hVb_card b)).trans_eq (by
        simp [apply_ite (seqCoverSum K n), Finset.sum_ite, Finset.filter_eq', Finset.filter_ne',
          seqCoverSum_succ]),
      fun h hh ε =>
        let ⟨v, hv, hvp⟩ := hVb_cov (h r) h ⟨hh, rfl⟩ ε
        ⟨v, Finset.mem_biUnion.mpr ⟨h r, Finset.mem_univ _, hv⟩, hvp⟩⟩

/-- **Sequential Sauer–Shelah tree-covering bound** [RakhlinSridharanTewari2015, Theorem 5].
For any `{0, …, K}`-valued hypothesis class `H` with `seqFatDim (finClassToReal H) 1 ≤ d` and
any depth-`n` instance tree `x : SeqTree α n`, there is a finite set `V` of at most
`seqCoverSum K n d = ∑ i ∈ range (d + 1), n.choose i * K ^ i` depth-`n` label trees such that
every `h ∈ H` and path `ε : Fin n → Bool` agrees with some `v ∈ V` along the entire path `ε`. -/
theorem exists_seqTree_cover_of_seqFatDim_le {α : Type*} {K n d : ℕ}
    {H : Set (α → Fin (K + 1))} (hdim : seqFatDim (finClassToReal H) 1 ≤ d)
    (x : SeqTree α n) :
    ∃ V : Finset (SeqTree (Fin (K + 1)) n),
      V.card ≤ seqCoverSum K n d ∧ IsSeqTreeCover H x V :=
  exists_seqTree_cover_of_not_seqFatShatters K n d
    (fun _ ht => Nat.not_succ_le_self d (Nat.cast_le.mp (ht.le_seqFatDim.trans hdim))) x

/-- Exponential form of the Rakhlin–Sridharan–Tewari sequential covering bound
[RakhlinSridharanTewari2015, §6, Theorem 5, p. 122]: for `{0, …, K}`-valued classes with
`seqFatDim (finClassToReal H) 1 ≤ d`, `d ≤ n`, and `1 ≤ K`, every depth-`n` instance tree admits a
sequential `0`-cover of cardinality at most `(e * K * n / d) ^ d`. -/
theorem exists_seqTree_cover_le_exp_pow {α : Type*} {K n d : ℕ} (hK : 1 ≤ K) (hdn : d ≤ n)
    {H : Set (α → Fin (K + 1))} (hdim : seqFatDim (finClassToReal H) 1 ≤ d)
    (x : SeqTree α n) :
    ∃ V : Finset (SeqTree (Fin (K + 1)) n),
      (V.card : ℝ) ≤ (Real.exp 1 * K * n / d) ^ d ∧ IsSeqTreeCover H x V := by
  obtain ⟨V, hVc, hcov⟩ := exists_seqTree_cover_of_seqFatDim_le hdim x
  exact ⟨V, (Nat.cast_le.mpr hVc).trans (seqCoverSum_le_exp_mul_div_pow hK hdn), hcov⟩

/-- **Binary sequential Sauer–Shelah tree-covering bound**
[RakhlinSridharanTewari2015, Theorem 5, `k = 1`]. For any Boolean concept class `H` with
`littlestoneDim H ≤ d` and any depth-`n` instance tree `x : SeqTree α n`, there is a finite set
`V` of at most `∑ i ∈ range (d + 1), n.choose i` depth-`n` Boolean trees covering all
`(h, ε)`. -/
theorem exists_bool_seqTree_cover_of_littlestoneDim_le {α : Type*} {n d : ℕ}
    {H : Set (α → Bool)} (hdim : littlestoneDim H ≤ d) (x : SeqTree α n) :
    ∃ V : Finset (SeqTree Bool n),
      V.card ≤ ∑ i ∈ Finset.range (d + 1), n.choose i ∧ IsSeqTreeCover H x V := by
  classical
  let toFin : Bool → Fin 2 := fun b => if b then 1 else 0
  let ofFin : Fin 2 → Bool := fun k => decide (k = 1)
  have hreal : finClassToReal ((fun h a => toFin (h a)) '' H) = boolClassToReal H :=
    Set.ext fun f => by
      simp only [finClassToReal, boolClassToReal, Set.mem_image, exists_exists_and_eq_and]
      exact exists_congr fun h => and_congr_right fun _ => by
        rw [show (fun a => (((toFin (h a) : Fin 2) : ℕ) : ℝ)) = (fun a => ((h a).toNat : ℝ)) from
          funext fun a => by cases h a <;> simp [toFin]]
  obtain ⟨V', hVc, hcov⟩ := exists_seqTree_cover_of_seqFatDim_le
    (show seqFatDim (finClassToReal ((fun h a => toFin (h a)) '' H)) 1 ≤ d by
      rwa [hreal, seqFatDim_bool_one_eq_littlestoneDim]) x
  refine ⟨V'.image (SeqTree.map ofFin), Finset.card_image_le.trans (by simpa using hVc),
    fun h hh ε => let ⟨v', hv', hvp⟩ := hcov (fun a => toFin (h a)) ⟨h, hh, rfl⟩ ε
      ⟨v'.map ofFin, Finset.mem_image_of_mem _ hv', fun i => by
        rw [SeqTree.evalPath_map, hvp i]
        cases h (x.evalPath ε i) <;> rfl⟩⟩

/-- Exponential form of the binary sequential Sauer–Shelah covering bound
[RakhlinSridharanTewari2015, §6, Theorem 5, p. 122, `k = 1`]: for `d ≤ n` and
`littlestoneDim H ≤ d`, every depth-`n` instance tree admits a sequential Boolean tree cover of
size at most `(e * n / d) ^ d`. -/
theorem exists_bool_seqTree_cover_le_exp_pow {α : Type*} {n d : ℕ} (hdn : d ≤ n)
    {H : Set (α → Bool)} (hdim : littlestoneDim H ≤ d) (x : SeqTree α n) :
    ∃ V : Finset (SeqTree Bool n),
      (V.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d ∧ IsSeqTreeCover H x V := by
  obtain ⟨V, hVc, hcov⟩ := exists_bool_seqTree_cover_of_littlestoneDim_le hdim x
  refine ⟨V, ((Nat.cast_le.mpr hVc).trans_eq (by simp)).trans
    (Cslib.sum_choose_le_exp_one_mul_div_pow hdn), hcov⟩

end Cslib.MachineLearning.OnlineLearning
