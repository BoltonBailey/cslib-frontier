/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare
public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Definitions and 3-bit tag encodings for the 1D 2-track magic-square relation

Defines the site-tag alphabet (`BGKSiteTag`), valid inputs (`bgkInputTag`), 2-track qubit layout
(`bgkQubits`, `bgkTrackQubit`, `bgkSitePos`), symplectic magic-square Pauli frame
(`BGKPauliFrame`, `bgkSymp`, `bgkSympInner`, `bgkFrameX`, `bgkFrameZ`, `bgkPauliFrame`),
relation verifier (`bgkAliceBits`, `bgkBobBits`, `bgkAccepts`), and 3-bit site-tag / coherent
register encodings (`bgkTagEquiv`, `bgkEncodeTags`, `bgkInEmb`, `bgkWorkEmb`).

## Main definitions

* `Cslib.Quantum.BGKSiteTag`, `Cslib.Quantum.bgkInputTag`, `Cslib.Quantum.bgkTagEquiv`,
  `Cslib.Quantum.bgkEncodeTags`: site tags and their 3-bit binary encoding.
* `Cslib.Quantum.bgkQubits`, `Cslib.Quantum.bgkTrackQubit`, `Cslib.Quantum.bgkSitePos`,
  `Cslib.Quantum.bgkInEmb`, `Cslib.Quantum.bgkWorkEmb`: 2-track 1D qubit indexing and coherent
  register embeddings.
* `Cslib.Quantum.BGKPauliFrame`, `Cslib.Quantum.bgkSymp`, `Cslib.Quantum.bgkSympInner`,
  `Cslib.Quantum.bgkFrameX`, `Cslib.Quantum.bgkFrameZ`, `Cslib.Quantum.bgkPauliFrame`,
  `Cslib.Quantum.bgkAliceBits`, `Cslib.Quantum.bgkBobBits`, `Cslib.Quantum.bgkAccepts`:
  symplectic Pauli frame, inner product, and relation verifier.
* `Cslib.Quantum.HasLightCone`, `Cslib.Quantum.bgkValidPairs`, `Cslib.Quantum.bgkAvgWin`:
  bounded light-cone model, valid endpoint pairs, and uniform average winning probability.

## Main results

* `Cslib.Quantum.bgkSympInner_row_xor`, `Cslib.Quantum.bgkSympInner_col_xor`,
  `Cslib.Quantum.bgkSympInner_pauliFrame_xor`: row/column zero-sum invariance and XOR additivity
  of the Pauli-frame sign bit.
* `Cslib.Quantum.bgkFrameX_eq_xor_boundary_even`: decomposition of `bgkFrameX` into boundary and
  internal even positions.
* `Cslib.Quantum.card_bgkValidPairs`: `2 * (bgkValidPairs N).card = N * (N - 1)`.
-/

public section

namespace Cslib.Quantum

open Finset Cslib.BitString

/-- Local control tag at each of the `N` sites of the 1D 2-track magic-square relation. -/
inductive BGKSiteTag where
  | off
  | path
  | alice (r : Fin 3)
  | bob (c : Fin 3)
  deriving DecidableEq

/-- The valid input configuration placing Alice at site `i₁` with row `r`, Bob at site `i₂` with
column `c`, `path` on sites strictly between `i₁` and `i₂`, and `off` outside `[i₁, i₂]`. -/
@[expose] def bgkInputTag (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3) (s : Fin N) : BGKSiteTag :=
  if s = i₁ then .alice r
  else if s = i₂ then .bob c
  else if i₁ < s ∧ s < i₂ then .path
  else .off

/-- Total number of qubits for `N` sites on two parallel tracks of length `2 * N - 1`. -/
@[expose] def bgkQubits (N : ℕ) : ℕ :=
  2 * (2 * N - 1)

/-- Qubit index on track `t ∈ Fin 2` at position `w ∈ Fin (2 * N - 1)`. -/
@[expose] def bgkTrackQubit (N : ℕ) (t : Fin 2) (w : Fin (2 * N - 1)) : Fin (bgkQubits N) :=
  ⟨t.val * (2 * N - 1) + w.val, by
    fin_cases t <;> simp [bgkQubits] <;> omega⟩

/-- Symplectic 4-bit Pauli vector `(x₀, z₀, x₁, z₁) ∈ 𝔽₂⁴` on two tracks, representing either a
Mermin–Peres magic-square Pauli operator (`bgkSymp`) or a teleported Pauli frame
(`bgkPauliFrame`). -/
structure BGKPauliFrame where
  /-- Track-0 `X` bit. -/
  x₀ : Bool
  /-- Track-0 `Z` bit. -/
  z₀ : Bool
  /-- Track-1 `X` bit. -/
  x₁ : Bool
  /-- Track-1 `Z` bit. -/
  z₁ : Bool
  deriving DecidableEq

/-- Symplectic representation of the Mermin–Peres magic-square Pauli operator `M_{r, c}`: row `0`
is `(I⊗X, X⊗I, X⊗X)`, row `1` is `(Z⊗I, I⊗Z, Z⊗Z)`, and row `2` is `(Z⊗X, X⊗Z, Y⊗Y)`. -/
@[expose] def bgkSymp : Fin 3 → Fin 3 → BGKPauliFrame
  | 0, 0 => ⟨false, false, true, false⟩
  | 0, 1 => ⟨true, false, false, false⟩
  | 0, 2 => ⟨true, false, true, false⟩
  | 1, 0 => ⟨false, true, false, false⟩
  | 1, 1 => ⟨false, false, false, true⟩
  | 1, 2 => ⟨false, true, false, true⟩
  | 2, 0 => ⟨false, true, true, false⟩
  | 2, 1 => ⟨true, false, false, true⟩
  | 2, 2 => ⟨true, true, true, true⟩

/-- The `𝔽₂`-linear Pauli-frame sign bit `⟨M_{r, c}, f⟩` for a 4-bit frame `f : BGKPauliFrame`. -/
@[expose] def bgkSympInner (r c : Fin 3) (f : BGKPauliFrame) : Bool :=
  let m := bgkSymp r c
  ((m.x₀ && f.x₀) ^^ (m.z₀ && f.z₀)) ^^ ((m.x₁ && f.x₁) ^^ (m.z₁ && f.z₁))

/-- Exact row zero-sum invariance: along every row `r` of the magic square, the three Pauli-frame
sign flips XOR to `false` for every `f : BGKPauliFrame`. -/
theorem bgkSympInner_row_xor (r : Fin 3) (f : BGKPauliFrame) :
    ((bgkSympInner r 0 f ^^ bgkSympInner r 1 f) ^^ bgkSympInner r 2 f) = false := by
  rcases f with ⟨a, b, c, d⟩
  fin_cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact column zero-sum invariance: along every column `c` of the magic square, the three
Pauli-frame sign flips XOR to `false` for every `f : BGKPauliFrame`. -/
theorem bgkSympInner_col_xor (c : Fin 3) (f : BGKPauliFrame) :
    ((bgkSympInner 0 c f ^^ bgkSympInner 1 c f) ^^ bgkSympInner 2 c f) = false := by
  rcases f with ⟨a, b, d, e⟩
  fin_cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> rfl

/-- The `X`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of the exterior boundary bits `2 i₁ - 1` (if `i₁ > 0`), `2 i₂ + 1` (if `i₂ + 1 < N`), and
all internal even path bits `2 j` (`i₁ < j < i₂`). -/
@[expose] def bgkFrameX (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
      (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
      (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0))
    (fun w => z (bgkTrackQubit N t w))

/-- Splitting `bgkFrameX` into the left boundary bit, right boundary bit, and internal even path
positions. -/
theorem bgkFrameX_eq_xor_boundary_even (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) :
    bgkFrameX N i₁ i₂ t z =
      ((if h : 0 < i₁.val then z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩) else false) ^^
       (if h : i₂.val + 1 < N then z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩) else false) ^^
       Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
           2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)
         (fun w => z (bgkTrackQubit N t w))) := by
  let f (w : Fin (2 * N - 1)) : Bool := z (bgkTrackQubit N t w)
  let sL : Finset (Fin (2 * N - 1)) :=
    if h : 0 < i₁.val then {⟨2 * i₁.val - 1, by omega⟩} else ∅
  let sR : Finset (Fin (2 * N - 1)) :=
    if h : i₂.val + 1 < N then {⟨2 * i₂.val + 1, by omega⟩} else ∅
  let sE : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0
  have hU : (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      (0 < i₁.val ∧ w.val + 1 = 2 * i₁.val) ∨
      (i₂.val + 1 < N ∧ w.val = 2 * i₂.val + 1) ∨
      (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)) = sL ∪ (sR ∪ sE) := by
    ext w
    simp only [sL, sR, sE, mem_filter, mem_univ, true_and, mem_union]
    split_ifs with h0 hN <;>
      simp only [mem_singleton, notMem_empty, Fin.ext_iff, false_or] <;>
      omega
  have hLR : Disjoint sL (sR ∪ sE) := Finset.disjoint_left.2 fun w h1 h2 => by
    dsimp only [sL, sR, sE] at h1 h2
    split_ifs at h1 h2 <;>
      simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, notMem_empty,
        Fin.ext_iff, false_or] at h1 h2 <;> omega
  have hRE : Disjoint sR sE := Finset.disjoint_left.2 fun w h1 h2 => by
    dsimp only [sR, sE] at h1 h2
    by_cases hN : i₂.val + 1 < N
    · simp only [hN, ↓reduceDIte, mem_singleton, mem_filter, mem_univ, true_and,
        Fin.ext_iff] at h1 h2
      omega
    · simp only [hN, ↓reduceDIte, notMem_empty] at h1
  have hpL : Cslib.parityOn sL f =
      if h : 0 < i₁.val then f ⟨2 * i₁.val - 1, by omega⟩ else false := by
    dsimp only [sL]
    split_ifs <;> simp
  have hpR : Cslib.parityOn sR f =
      if h : i₂.val + 1 < N then f ⟨2 * i₂.val + 1, by omega⟩ else false := by
    dsimp only [sR]
    split_ifs <;> simp
  change Cslib.parityOn _ f = _
  rw [hU, Cslib.parityOn_union hLR, Cslib.parityOn_union hRE, hpL, hpR, Bool.xor_assoc]

/-- The `Z`-frame bit on track `t` for endpoints `i₁, i₂ : Fin N` from outcome string `z`:
XOR of all internal odd path bits `2 j + 1` (`2 i₁ < w < 2 i₂`, `w` odd). -/
@[expose] def bgkFrameZ (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1)
    (fun w => z (bgkTrackQubit N t w))

/-- The 4-bit Pauli frame determined by the path and boundary outcomes. -/
@[expose] def bgkPauliFrame (N : ℕ) (i₁ i₂ : Fin N)
    (z : Fin (bgkQubits N) → Bool) : BGKPauliFrame :=
  ⟨bgkFrameX N i₁ i₂ 0 z, bgkFrameZ N i₁ i₂ 0 z,
   bgkFrameX N i₁ i₂ 1 z, bgkFrameZ N i₁ i₂ 1 z⟩

/-- Additive splitting of the Pauli-frame symplectic inner product under pointwise XOR
`z w = zA w ^^ zB w`. -/
theorem bgkSympInner_pauliFrame_xor (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    {z zA zB : Fin (bgkQubits N) → Bool} (hsplit : ∀ w, z w = (zA w ^^ zB w)) :
    bgkSympInner r c (bgkPauliFrame N i₁ i₂ z) =
      (bgkSympInner r c (bgkPauliFrame N i₁ i₂ zA) ^^
       bgkSympInner r c (bgkPauliFrame N i₁ i₂ zB)) := by
  have hpar (s : Finset (Fin (2 * N - 1))) (t : Fin 2) :
      Cslib.parityOn s (fun w => z (bgkTrackQubit N t w)) =
        (Cslib.parityOn s (fun w => zA (bgkTrackQubit N t w)) ^^
         Cslib.parityOn s (fun w => zB (bgkTrackQubit N t w))) := by
    rw [← Cslib.parityOn_add]
    exact Cslib.parityOn_congr fun w _ => (hsplit _).trans (Bool.add_eq_xor _ _).symm
  simp only [bgkSympInner, bgkPauliFrame, bgkFrameX, bgkFrameZ, hpar, Bool.and_xor_distrib_left]
  simp only [← Bool.add_eq_xor]
  ring

/-- Even track position `2 * s` in `Fin (2 * N - 1)` for a site `s : Fin N`. -/
@[expose] def bgkSitePos (N : ℕ) (s : Fin N) : Fin (2 * N - 1) :=
  ⟨2 * s.val, by omega⟩

/-- Alice's parity-encoded 3-bit row answer extracted from her 2-qubit outcome at site `i₁`. -/
@[expose] def bgkAliceBits (N : ℕ) (i₁ : Fin N) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let a₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₁))
  let a₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₁))
  (a₀, a₁, a₀ ^^ a₁)

/-- Bob's parity-encoded 3-bit column answer extracted from his 2-qubit outcome at site `i₂` and
column question `c : Fin 3`. -/
@[expose] def bgkBobBits (N : ℕ) (i₂ : Fin N) (c : Fin 3) (z : Fin (bgkQubits N) → Bool) :
    Bool × Bool × Bool :=
  let b₀ := z (bgkTrackQubit N 0 (bgkSitePos N i₂))
  let b₁ := z (bgkTrackQubit N 1 (bgkSitePos N i₂))
  (b₀, b₁, (b₀ ^^ b₁) ^^ decide (c = 2))

/-- Acceptance relation for the 1D 2-track magic-square search problem (adapting the 1D Magic
Square problem of [BravyiGossetKonigTomamichel2020]; see `## Relation to the source`): Alice's
`c`-th entry and Bob's `r`-th entry differ by the Pauli-frame sign bit
`bgkSympInner r c (bgkPauliFrame ...)`. -/
@[expose] def bgkAccepts (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    (z : Fin (bgkQubits N) → Bool) : Bool :=
  decide ((Cslib.PCP.TwoProverGame.entry₃ (bgkAliceBits N i₁ z) c ^^
      Cslib.PCP.TwoProverGame.entry₃ (bgkBobBits N i₂ c z) r) =
    bgkSympInner r c (bgkPauliFrame N i₁ i₂ z))

/-- Exact 3-bit bijection `BGKSiteTag ≃ (Fin 3 → Bool)`. Bit `0` is `true` precisely for tags
that apply Hadamard gates on the site's odd-position qubits (`.path` and `.alice r`). -/
@[expose] def bgkTagEquiv : BGKSiteTag ≃ (Fin 3 → Bool) where
  toFun
    | .off => ![false, false, false]
    | .bob 0 => ![false, false, true]
    | .bob 1 => ![false, true, false]
    | .bob 2 => ![false, true, true]
    | .path => ![true, false, false]
    | .alice 0 => ![true, false, true]
    | .alice 1 => ![true, true, false]
    | .alice 2 => ![true, true, true]
  invFun b :=
    match b 0, b 1, b 2 with
    | false, false, false => .off
    | false, false, true => .bob 0
    | false, true, false => .bob 1
    | false, true, true => .bob 2
    | true, false, false => .path
    | true, false, true => .alice 0
    | true, true, false => .alice 1
    | true, true, true => .alice 2
  left_inv t := by
    cases t with
    | off => rfl
    | path => rfl
    | alice r => fin_cases r <;> rfl
    | bob c => fin_cases c <;> rfl
  right_inv b := by
    funext i
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
      (fin_cases i <;> simp [h0, h1, h2])

/-- Bit-string encoding of a site-tag assignment `τ : Fin N → BGKSiteTag` into `3 * N` bits
(three consecutive bits `3 * s, 3 * s + 1, 3 * s + 2` per site `s`). -/
@[expose] def bgkEncodeTags (N : ℕ) (τ : Fin N → BGKSiteTag) : Fin (3 * N) → Bool :=
  fun k => bgkTagEquiv (τ ⟨k.val / 3, by omega⟩) ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩

/-- Embedding of the `3 * N`-qubit classical input register into the coherent register of
`3 * N + bgkQubits N` qubits. -/
@[expose] def bgkInEmb (N : ℕ) : Fin (3 * N) ↪ Fin (3 * N + bgkQubits N) :=
  blockEmb 0 (by omega)

/-- Embedding of the `bgkQubits N`-qubit work register into the coherent register of
`3 * N + bgkQubits N` qubits. -/
@[expose] def bgkWorkEmb (N : ℕ) : Fin (bgkQubits N) ↪ Fin (3 * N + bgkQubits N) :=
  blockEmb (3 * N) (le_refl _)

/-- A classical function `C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)` has
**light-cone size at most `L`** when each output bit `w` depends (`DependsOn`) only on a
set `cone w` of at most `L` input sites. -/
@[expose] def HasLightCone {N : ℕ} (L : ℕ)
    (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) : Prop :=
  ∃ cone : Fin (bgkQubits N) → Finset (Fin N),
    (∀ w, (cone w).card ≤ L) ∧
    (∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N)))

/-- Valid ordered endpoint pairs `(i₁, i₂) : Fin N × Fin N` with `i₁ < i₂`. -/
@[expose] def bgkValidPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2

/-- Cardinality of `bgkValidPairs N` satisfies `2 * (bgkValidPairs N).card = N * (N - 1)`. -/
theorem card_bgkValidPairs (N : ℕ) :
    2 * (bgkValidPairs N).card = N * (N - 1) := by
  have h : bgkValidPairs N =
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter fun p => p.1 < p.2 := by
    ext p
    simp [bgkValidPairs]
  rw [h, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]

/-- Uniform average winning probability of a classical function `C` over all valid inputs
`(i₁ < i₂, r, c) ∈ bgkValidPairs N × Fin 3 × Fin 3`. -/
@[expose] noncomputable def bgkAvgWin (N : ℕ)
    (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) : ℝ :=
  (((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
      ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
        bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true).card : ℝ) /
    (9 * ((bgkValidPairs N).card : ℝ))

end Cslib.Quantum
