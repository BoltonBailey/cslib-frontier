/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.GraphProperties
public import CslibFrontier.Logics.SecondOrder.Monadic
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colored cycle-swap and Hanf locality for monadic `ESO` (Fagin 1975)

This module extends the Hanf-locality cycle argument of
`CslibFrontier.Logics.FirstOrder.Locality.GraphProperties` to **monadic expansions** of finite
simple graphs, proving the combinatorial core of Fagin's 1975 theorem [Fagin1975] that graph
connectivity is not definable in monadic existential second-order logic (`MonadicNP`):

1. **Unary relations do not alter the Gaifman graph (`gaifmanGraph_sum_monadic`):**
   Adding arbitrarily many unary relation symbols (`ESO.varLanguage arity` with `∀ i, arity i = 1`)
   to `SimpleGraph.structure` leaves the Gaifman graph identically equal to `G`.
2. **Colored ball-path neighborhood isomorphisms (`nbhdIso_sum_monadic_of_isBallPath`):**
   Ball paths over the same interval `[lo, hi]` whose vertices carry identical unary colors induce
   isomorphic radius-`r` neighborhoods in `Language.graph.sum (ESO.varLanguage arity)`, derived
   from `nbhdIso_of_isBallPath_of_gaifmanGraph`.
3. **Colored cycle-split Hanf equivalence (`hanfEquiv_colored_cycleGraph`):**
   If a `2^m`-colored cycle `C_{a+b}` (`a, b ≥ 2r + 2`) has matching color sequences on the
   `(2r + 1)`-windows centered at `0` and `a`, then splitting `C_{a+b}` along `finSumFinEquiv` into
   the disjoint union `C_a ⊕g C_b` preserves every radius-`r` neighborhood isomorphism type.
4. **Pigeonhole cycle-swap theorem (`exists_disconnected_realize_of_monadic_realize_cycleGraph`):**
   For any monadic `ESO` sentence `Φ` over `Language.graph`, choosing a sufficiently long cycle
   `C_N` (`N = ((2^m)^(2r+1) + 1) * (2r + 2)` where `r = (3^q - 1) / 2` and `q = qr(Φ.matrix)`)
   forces two `(2r + 2)`-separated vertices to share the same `(2r + 1)`-color window. Rotating to
   align the first window at `0` and applying `hanfEquiv_colored_cycleGraph` plus Hanf's theorem
   (`realize_sentence_iff_of_nbhdIso`) yields a disconnected graph `C_a ⊕g C_b` realizing `Φ`.

## Main results

* `Cslib.Logic.FO.Locality.gaifmanGraph_sum_monadic`: unary relation expansions preserve the
  Gaifman graph of a simple graph.
* `Cslib.Logic.FO.Locality.nbhdIso_sum_monadic_of_isBallPath`: color-matching ball paths yield
  isomorphic neighborhoods in monadic expansions.
* `Cslib.Logic.FO.Locality.hanfEquiv_colored_cycleGraph`: Hanf equivalence between a colored
  cycle `C_{a+b}` and its color-matched split `C_a ⊕g C_b`.
* `Cslib.Logic.FO.Locality.exists_disconnected_realize_of_monadic_realize_cycleGraph`: any
  monadic `ESO` sentence holding on sufficiently long connected cycles also holds on a
  disconnected union of two cycles [Fagin1975].

## References

* [R. Fagin, *Monadic Generalized Spectra*][Fagin1975]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Theorem 4.12 (p. 52) and
  Proposition 7.14 (p. 120)
-/

public section

open FirstOrder Language Structure SimpleGraph

namespace Cslib.Logic.FO.Locality

open Cslib.Logic.ESO
open Cslib.ForMathlib.SimpleGraph.Iso (coe_toLanguageEquiv)
open scoped Fin.IntCast

/-! ### Part 1: Gaifman graph and ball-path isomorphisms under monadic expansions -/

/-- Expanding a simple graph `G` by unary relation symbols does not change its Gaifman graph. -/
theorem gaifmanGraph_sum_monadic {V : Type*} (G : SimpleGraph V) {ι : Type} {arity : ι → ℕ}
    (hmon : ∀ i, arity i = 1) (R : ∀ i, Set (Fin (arity i) → V)) :
    @gaifmanGraph (Language.graph.sum (varLanguage arity)) V
      (@sumStructure _ _ V G.structure (varLanguage.structure R)) = G := by
  let _ := G.structure
  let _ := varLanguage.structure R
  ext x y
  rw [gaifmanGraph_adj]
  refine ⟨?_, fun h => ⟨h.ne, 2, .inl .adj, ![x, y], h, ⟨0, rfl⟩, 1, rfl⟩⟩
  rintro ⟨hne, l, r, t, hR, ⟨i, rfl⟩, j, rfl⟩
  cases r with
  | inl r =>
    cases r
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hR | exact hR.symm
  | inr r =>
    rcases r with ⟨k, hk⟩
    have hl : l = 1 := hk.symm.trans (hmon k)
    subst hl
    have hij : i = j := Subsingleton.elim i j
    subst hij
    exact absurd rfl hne

/-- **Colored ball paths give isomorphic neighborhoods in monadic expansions.** -/
theorem nbhdIso_sum_monadic_of_isBallPath {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {ι : Type} {arity : ι → ℕ} (hmon : ∀ i, arity i = 1)
    {R : ∀ i, Set (Fin (arity i) → V)} {R' : ∀ i, Set (Fin (arity i) → W)}
    {r : ℕ} {lo hi : ℤ} {φ : ℤ → V} {ψ : ℤ → W}
    (hφ : G.IsBallPath r lo hi φ) (hψ : H.IsBallPath r lo hi ψ)
    {a : V} {b : W} (ha : φ 0 = a) (hb : ψ 0 = b)
    (hcol : ∀ s ∈ Set.Icc lo hi, ∀ i : ι,
      (fun _ : Fin (arity i) => φ s) ∈ R i ↔ (fun _ : Fin (arity i) => ψ s) ∈ R' i) :
    @NbhdIso (Language.graph.sum (varLanguage arity)) V W
      (@sumStructure _ _ V G.structure (varLanguage.structure R))
      (@sumStructure _ _ W H.structure (varLanguage.structure R'))
      1 r (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := by
  let _ := G.structure
  let _ := H.structure
  let _ := varLanguage.structure R
  let _ := varLanguage.structure R'
  refine nbhdIso_of_isBallPath_of_gaifmanGraph (gaifmanGraph_sum_monadic G hmon R)
    (gaifmanGraph_sum_monadic H hmon R') hφ hψ ha hb fun {l} rel p hp => ?_
  cases rel with
  | inl rel =>
    cases rel
    exact (hψ.adj_iff (hp 0) (hp 1)).trans (hφ.adj_iff (hp 0) (hp 1)).symm
  | inr rel =>
    rcases rel with ⟨k, hk⟩
    have hl : l = 1 := hk.symm.trans (hmon k)
    subst hl
    change (ψ ∘ p) ∘ Fin.cast hk ∈ R' k ↔ (φ ∘ p) ∘ Fin.cast hk ∈ R k
    have h1 : (ψ ∘ p) ∘ Fin.cast hk = fun _ : Fin (arity k) => ψ (p 0) :=
      funext fun _ => congrArg (ψ ∘ p) (Subsingleton.elim _ 0)
    have h2 : (φ ∘ p) ∘ Fin.cast hk = fun _ : Fin (arity k) => φ (p 0) :=
      funext fun _ => congrArg (φ ∘ p) (Subsingleton.elim _ 0)
    rw [h1, h2]
    exact (hcol (p 0) (hp 0) k).symm

/-! ### Part 2: Cycle rotation and colored cycle splitting -/

/-- Rotating `cycleGraph N` by a fixed offset `k : Fin N` is a graph automorphism. -/
private def cycleRotateIso {N : ℕ} [NeZero N] (k : Fin N) : cycleGraph N ≃g cycleGraph N where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    rw [cycleGraph_eq_circulantGraph]
    exact circulantGraph_adj_translate

/-- Color agreement across one cycle piece of length `k` embedded starting at `p₀` in `Fin N`,
whose wraparound endpoint is `p₁ = p₀ + (k : Fin N)` and whose boundary windows at `p₀` and `p₁`
match on `[-r, r]`. -/
private theorem mem_color_emb_add_iff {k N r : ℕ} [NeZero k] [NeZero N]
    (hk : 2 * r + 2 ≤ k) {ι : Type} {arity : ι → ℕ}
    {R : ∀ i, Set (Fin (arity i) → Fin N)} {p₀ p₁ : Fin N}
    (hp : p₀ + ((k : ℤ) : Fin N) = p₁)
    (emb : Fin k → Fin N) (hemb : ∀ x : Fin k, emb x = p₀ + ((x.val : ℤ) : Fin N))
    (hmatch : ∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : ι,
      (fun _ : Fin (arity i) => p₀ + (s : Fin N)) ∈ R i ↔
      (fun _ : Fin (arity i) => p₁ + (s : Fin N)) ∈ R i)
    (d : Fin k) {s : ℤ} (hs : s ∈ Set.Icc (-(r : ℤ)) r) (i : ι) :
    (fun _ : Fin (arity i) => emb d + (s : Fin N)) ∈ R i ↔
      (fun _ : Fin (arity i) => emb (d + (s : Fin k))) ∈ R i := by
  let _ := Fin.instCommRing N
  have hp' : p₀ + (k : Fin N) = p₁ := by simpa only [Int.cast_natCast] using hp
  simp only [Set.mem_Icc] at hs
  have hd_lt := d.isLt
  have hk_pos : (0 : ℤ) < k := by omega
  have hval_add : ((d + (s : Fin k)).val : ℤ) = ((d.val : ℤ) + s) % (k : ℤ) := by
    rw [Fin.val_add, Fin.val_intCast]
    have hnn := Int.emod_nonneg s hk_pos.ne'
    push_cast
    rw [Int.toNat_of_nonneg hnn, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hemb_d : emb d + (s : Fin N) = p₀ + (((d.val : ℤ) + s : ℤ) : Fin N) := by
    rw [hemb d, add_assoc]
    congr 1
    push_cast
    rfl
  by_cases hlow : (d.val : ℤ) + s < 0
  · have hmod : ((d.val : ℤ) + s) % (k : ℤ) = (k : ℤ) + ((d.val : ℤ) + s) := by
      have := Int.emod_eq_of_lt (a := (k : ℤ) + ((d.val : ℤ) + s)) (b := (k : ℤ))
        (by omega) (by omega)
      rwa [Int.add_emod_left] at this
    have hemb_ds : emb (d + (s : Fin k)) = p₁ + (((d.val : ℤ) + s : ℤ) : Fin N) := by
      rw [hemb, hval_add, hmod]
      push_cast
      rw [← add_assoc, hp']
    rw [hemb_d, hemb_ds]
    exact hmatch ((d.val : ℤ) + s) (by omega) (by omega) i
  · by_cases hhi : (k : ℤ) ≤ (d.val : ℤ) + s
    · have hmod : ((d.val : ℤ) + s) % (k : ℤ) = (d.val : ℤ) + s - (k : ℤ) := by
        have := Int.emod_eq_of_lt (a := (d.val : ℤ) + s - (k : ℤ)) (b := (k : ℤ))
          (by omega) (by omega)
        have hsum : (d.val : ℤ) + s = (d.val : ℤ) + s - (k : ℤ) + (k : ℤ) := by ring
        conv_lhs => rw [hsum]
        rw [Int.add_emod_right, this]
      have hemb_d' : emb d + (s : Fin N) = p₁ + (((d.val : ℤ) + s - (k : ℤ) : ℤ) : Fin N) := by
        rw [hemb_d, ← hp', add_assoc]
        congr 1
        push_cast
        ring
      have hemb_ds : emb (d + (s : Fin k)) = p₀ + (((d.val : ℤ) + s - (k : ℤ) : ℤ) : Fin N) := by
        rw [hemb, hval_add, hmod]
      rw [hemb_d', hemb_ds]
      exact (hmatch ((d.val : ℤ) + s - (k : ℤ)) (by omega) (by omega) i).symm
    · have hmod : ((d.val : ℤ) + s) % (k : ℤ) = (d.val : ℤ) + s :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have heq : emb (d + (s : Fin k)) = emb d + (s : Fin N) := by
        rw [hemb, hval_add, hmod, hemb_d]
      rw [heq]

/-- **Colored cycle-split Hanf equivalence:** if the `(2r + 1)`-color windows centered at `0` and
`a` in `C_{a+b}` (`a, b ≥ 2r + 2`) match, then pulling back the colors along `finSumFinEquiv` to
`C_a ⊕g C_b` produces a Hanf-equivalent structure at radius `r`. -/
theorem hanfEquiv_colored_cycleGraph {a b r : ℕ} [NeZero (a + b)]
    (ha : 2 * r + 2 ≤ a) (hb : 2 * r + 2 ≤ b)
    {ι : Type} {arity : ι → ℕ} (hmon : ∀ i, arity i = 1)
    (R : ∀ i, Set (Fin (arity i) → Fin (a + b)))
    (hmatch : ∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : ι,
      (fun _ : Fin (arity i) => (0 : Fin (a + b)) + (s : Fin (a + b))) ∈ R i ↔
      (fun _ : Fin (arity i) => (⟨a, by omega⟩ : Fin (a + b)) + (s : Fin (a + b))) ∈ R i) :
    let R' : ∀ i, Set (Fin (arity i) → Fin a ⊕ Fin b) :=
      fun i => {t | (fun j => finSumFinEquiv (t j)) ∈ R i}
    @HanfEquiv (Language.graph.sum (varLanguage arity)) (Fin (a + b)) (Fin a ⊕ Fin b)
      (@sumStructure _ _ _ (cycleGraph (a + b)).structure (varLanguage.structure R))
      (@sumStructure _ _ _ (cycleGraph a ⊕g cycleGraph b).structure (varLanguage.structure R'))
      0 r Fin.elim0 Fin.elim0 := by
  intro R'
  let _ := (cycleGraph (a + b)).structure
  let _ := (cycleGraph a ⊕g cycleGraph b).structure
  let _ := varLanguage.structure R
  let _ := varLanguage.structure R'
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hcast_lt (n : ℕ) (hn : n < a + b) : (((n : ℤ) : Fin (a + b)).val) = n := by
    rw [Fin.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast n
  have hadd0 {M : ℕ} [NeZero M] (x : Fin M) : x + ((0 : ℤ) : Fin M) = x :=
    Fin.ext (by simp [Fin.val_add, Fin.val_intCast, Nat.mod_eq_of_lt x.isLt])
  refine hanfEquiv_zero_iff.2 ⟨finSumFinEquiv.symm, fun c => ?_⟩
  have hφ := isBallPath_cycleGraph_add (by omega : 2 * r + 2 ≤ a + b) c
  have hpiece {k : ℕ} [NeZero k] (hk : 2 * r + 2 ≤ k) (inj : Fin k → Fin a ⊕ Fin b) (d : Fin k)
      (hc_eq : c = finSumFinEquiv (inj d))
      (hψ : (cycleGraph a ⊕g cycleGraph b).IsBallPath r (-(r : ℤ)) r
        (fun s => inj (d + (s : Fin k))))
      {p₀ p₁ : Fin (a + b)} (hp : p₀ + ((k : ℤ) : Fin (a + b)) = p₁)
      (hemb : ∀ x : Fin k, finSumFinEquiv (inj x) = p₀ + ((x.val : ℤ) : Fin (a + b)))
      (hm : ∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : ι,
        (fun _ : Fin (arity i) => p₀ + (s : Fin (a + b))) ∈ R i ↔
        (fun _ : Fin (arity i) => p₁ + (s : Fin (a + b))) ∈ R i) :
      @NbhdIso (Language.graph.sum (varLanguage arity)) (Fin (a + b)) (Fin a ⊕ Fin b)
        (@sumStructure _ _ _ (cycleGraph (a + b)).structure (varLanguage.structure R))
        (@sumStructure _ _ _ (cycleGraph a ⊕g cycleGraph b).structure (varLanguage.structure R'))
        1 r (fun _ => c) (fun _ => inj d) := by
    refine nbhdIso_sum_monadic_of_isBallPath hmon hφ hψ (hadd0 c) (by simp only [hadd0])
      fun s hs i => ?_
    rw [hc_eq]
    exact mem_color_emb_add_iff (k := k) (N := a + b) hk hp (fun x => finSumFinEquiv (inj x))
      hemb hm d hs i
  rcases hsum : finSumFinEquiv.symm c with d | d
  · exact hpiece ha Sum.inl d (by rw [← hsum, Equiv.apply_symm_apply])
      ((isBallPath_cycleGraph_add ha d).sumInl (H := cycleGraph b))
      (p₀ := 0) (p₁ := ⟨a, by omega⟩)
      (Fin.ext (by simp [hcast_lt a (by omega)]))
      (fun x => Fin.ext (by
        have := x.isLt
        simp [finSumFinEquiv_apply_left, hcast_lt x.val (by omega)]))
      hmatch
  · exact hpiece hb Sum.inr d (by rw [← hsum, Equiv.apply_symm_apply])
      ((isBallPath_cycleGraph_add hb d).sumInr (G := cycleGraph a))
      (p₀ := ⟨a, by omega⟩) (p₁ := 0)
      (Fin.ext (by simp [Fin.val_add, hcast_lt b (by omega)]))
      (fun x => Fin.ext (by
        have := x.isLt
        simp [finSumFinEquiv_apply_right, Fin.val_add, hcast_lt x.val (by omega),
          Nat.mod_eq_of_lt (by omega : a + x.val < a + b)]))
      (fun s hs1 hs2 i => (hmatch s hs1 hs2 i).symm)

/-! ### Part 3: Pigeonhole cycle-swap theorem for monadic `ESO` -/

/-- Pigeonhole on `(2r + 1)`-color windows along `C_N` (`N = ((2 ^ |ι|) ^ (2r + 1) + 1) * (2r + 2)`)
produces a center `c₀` and split lengths `a, b ≥ 2r + 2` (`a + b = N`) whose windows at `c₀` and
`c₀ + a` agree on every offset `s ∈ [-r, r]`. -/
private theorem exists_matching_color_windows {ι : Type} [Fintype ι] {arity : ι → ℕ} (r : ℕ)
    (R : ∀ i, Set (Fin (arity i) → Fin (((2 ^ Fintype.card ι) ^ (2 * r + 1) + 1) * (2 * r + 2)))) :
    let step := 2 * r + 2
    let N := ((2 ^ Fintype.card ι) ^ (2 * r + 1) + 1) * step
    haveI : NeZero N := ⟨by dsimp only [N, step]; positivity⟩
    ∃ (a b : ℕ) (c₀ : Fin N) (_ : 2 * r + 2 ≤ a) (hb_ge : 2 * r + 2 ≤ b) (hab : a + b = N),
      ∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : ι,
        (fun _ : Fin (arity i) => c₀ + (s : Fin N)) ∈ R i ↔
        (fun _ : Fin (arity i) => (⟨a, by omega⟩ : Fin N) + c₀ + (s : Fin N)) ∈ R i := by
  classical
  let step := 2 * r + 2
  let K := (2 ^ Fintype.card ι) ^ (2 * r + 1)
  let N := (K + 1) * step
  have : NeZero N := ⟨by dsimp only [N, step]; positivity⟩
  let center : Fin (K + 1) → Fin N := fun j =>
    ⟨j.val * step, Nat.mul_lt_mul_of_pos_right j.isLt (by dsimp only [step]; omega)⟩
  let win : Fin (K + 1) → (Fin (2 * r + 1) → ι → Bool) := fun j t i =>
    decide ((fun _ : Fin (arity i) => center j + (((t.val : ℤ) - (r : ℤ) : ℤ) : Fin N)) ∈ R i)
  have hcard : Fintype.card (Fin (2 * r + 1) → ι → Bool) < Fintype.card (Fin (K + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, K]
    omega
  obtain ⟨j₁, j₂, hjne, hwin⟩ := Fintype.exists_ne_map_eq_of_card_lt win hcard
  wlog hjlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this j₂ j₁ hjne.symm hwin.symm (by have := Fin.val_ne_of_ne hjne; omega)
  let a := (j₂.val - j₁.val) * step
  let b := N - a
  have ha_ge : 2 * r + 2 ≤ a := by
    have := Nat.mul_le_mul_right step (show 1 ≤ j₂.val - j₁.val by omega)
    simpa only [one_mul, step] using this
  have hb_ge : 2 * r + 2 ≤ b := by
    have h2 : a ≤ K * step := Nat.mul_le_mul_right step (by have := j₂.isLt; omega)
    have h3 : N = K * step + step := by dsimp only [N]; ring
    dsimp only [b, step] at h2 h3 ⊢
    omega
  have hab_eq : a + b = N :=
    Nat.add_sub_of_le (Nat.mul_le_mul_right step (by have := j₂.isLt; omega))
  have ha_add : (⟨a, by omega⟩ : Fin N) + center j₁ = center j₂ := by
    apply Fin.ext
    have hja : a + j₁.val * step = j₂.val * step := by
      dsimp only [a]; rw [← Nat.add_mul, Nat.sub_add_cancel hjlt.le]
    simp only [Fin.val_add, center, hja, Nat.mod_eq_of_lt (center j₂).isLt]
  refine ⟨a, b, center j₁, ha_ge, hb_ge, hab_eq, fun s hs1 hs2 i => ?_⟩
  let t : Fin (2 * r + 1) := ⟨(s + r).toNat, by omega⟩
  have ht_val : (t.val : ℤ) - (r : ℤ) = s := by dsimp only [t]; omega
  have hwin_eq := congrFun (congrFun hwin t) i
  dsimp only [win] at hwin_eq
  rw [ht_val, decide_eq_decide] at hwin_eq
  simpa only [ha_add] using hwin_eq

/-- Rotating `cycleGraph N` by `-c₀` moves matching `(2r + 1)`-windows at `c₀` and `a + c₀` to
matching windows at `0` and `a`, while preserving realization of `Φ.matrix`. -/
private theorem rotate_cycleGraph_realize_and_match {N r a : ℕ} [NeZero N] (ha : a < N)
    (Φ : ESO.Sentence Language.graph) (R : ∀ i, Set (Fin (Φ.arity i) → Fin N))
    (hR : @Sentence.Realize (Language.graph.sum (varLanguage Φ.arity)) (Fin N)
      (@sumStructure _ _ _ (cycleGraph N).structure (varLanguage.structure R)) Φ.matrix)
    (c₀ : Fin N)
    (hwin : ∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : Φ.Var,
      (fun _ : Fin (Φ.arity i) => c₀ + (s : Fin N)) ∈ R i ↔
      (fun _ : Fin (Φ.arity i) => (⟨a, ha⟩ : Fin N) + c₀ + (s : Fin N)) ∈ R i) :
    ∃ R₀ : ∀ i, Set (Fin (Φ.arity i) → Fin N),
      (@Sentence.Realize (Language.graph.sum (varLanguage Φ.arity)) (Fin N)
        (@sumStructure _ _ _ (cycleGraph N).structure (varLanguage.structure R₀)) Φ.matrix) ∧
      (∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : Φ.Var,
        (fun _ : Fin (Φ.arity i) => (0 : Fin N) + (s : Fin N)) ∈ R₀ i ↔
        (fun _ : Fin (Φ.arity i) => (⟨a, ha⟩ : Fin N) + (s : Fin N)) ∈ R₀ i) := by
  let _ : Language.graph.Structure (Fin N) := (cycleGraph N).structure
  let rot : cycleGraph N ≃g cycleGraph N := cycleRotateIso (-c₀)
  let rotL : Fin N ≃[Language.graph] Fin N :=
    Cslib.ForMathlib.SimpleGraph.Iso.toLanguageEquiv rot
  let R₀ : ∀ i, Set (Fin (Φ.arity i) → Fin N) := fun i => {t | rotL.symm ∘ t ∈ R i}
  have hreal_equiv : ∀ {M₁ M₂ : Type}
      [s₁ : (Language.graph.sum (varLanguage Φ.arity)).Structure M₁]
      [s₂ : (Language.graph.sum (varLanguage Φ.arity)).Structure M₂]
      (e : M₁ ≃[Language.graph.sum (varLanguage Φ.arity)] M₂), M₁ ⊨ Φ.matrix ↔ M₂ ⊨ Φ.matrix :=
    fun e => StrongHomClass.realize_sentence e Φ.matrix
  have hR₀ :
      @Sentence.Realize (Language.graph.sum (varLanguage Φ.arity)) (Fin N)
        (@sumStructure _ _ _ (cycleGraph N).structure (varLanguage.structure R₀)) Φ.matrix :=
    (@hreal_equiv (Fin N) (Fin N)
      (@sumStructure _ _ _ (cycleGraph N).structure (varLanguage.structure R))
      (@sumStructure _ _ _ (cycleGraph N).structure (varLanguage.structure R₀))
      (Φ.expansionEquiv rotL R)).1 hR
  have hrot_symm (x : Fin N) : rotL.symm x = x + c₀ := by
    have h1 : rotL.symm x = rot.symm x := by
      apply rot.injective
      have hcoe : (rotL : Fin N → Fin N) = rot := coe_toLanguageEquiv rot
      rw [← congrFun hcoe (rotL.symm x), rotL.apply_symm_apply, rot.apply_symm_apply]
    rw [h1]
    change (Equiv.addRight (-c₀)).symm x = x + c₀
    rw [Equiv.addRight_symm, Equiv.coe_addRight, neg_neg]
  refine ⟨R₀, hR₀, fun s hs1 hs2 i => ?_⟩
  have hleft : rotL.symm ∘ (fun _ : Fin (Φ.arity i) => (0 : Fin N) + (s : Fin N)) =
      fun _ : Fin (Φ.arity i) => c₀ + (s : Fin N) := by
    funext _
    simp only [Function.comp_apply, hrot_symm]
    rw [zero_add, add_comm]
  have hright : rotL.symm ∘ (fun _ : Fin (Φ.arity i) => (⟨a, ha⟩ : Fin N) + (s : Fin N)) =
      fun _ : Fin (Φ.arity i) => (⟨a, ha⟩ : Fin N) + c₀ + (s : Fin N) := by
    funext _
    simp only [Function.comp_apply, hrot_symm]
    rw [add_right_comm]
  change rotL.symm ∘ (fun _ => (0 : Fin N) + (s : Fin N)) ∈ R i ↔
    rotL.symm ∘ (fun _ => (⟨a, ha⟩ : Fin N) + (s : Fin N)) ∈ R i
  rw [hleft, hright]
  exact hwin s hs1 hs2 i

/-- **Fagin (1975) Monadic Cycle-Swap Theorem:** for every monadic `ESO` sentence `Φ` over
`Language.graph`, there exists an explicit cycle size `N ≥ 2` such that if `Φ` holds on the
connected cycle `cycleGraph N`, then `Φ` also holds on a disconnected disjoint union
`cycleGraph a ⊕g cycleGraph b` (`a, b ≥ 2`). -/
theorem exists_disconnected_realize_of_monadic_realize_cycleGraph (Φ : ESO.Sentence Language.graph)
    (hmon : Φ.IsMonadic) :
    ∃ N : ℕ, 2 ≤ N ∧
      ((letI := (cycleGraph N).structure; Φ.Realize (Fin N)) →
        ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
          (letI := (cycleGraph a ⊕g cycleGraph b).structure; Φ.Realize (Fin a ⊕ Fin b))) := by
  classical
  let _ := Fintype.ofFinite Φ.Var
  let q := quantifierRank Φ.matrix
  let r := (3 ^ q - 1) / 2
  let N := ((2 ^ Fintype.card Φ.Var) ^ (2 * r + 1) + 1) * (2 * r + 2)
  have hN_ge2 : 2 ≤ N := by
    have : 1 ≤ (2 ^ Fintype.card Φ.Var) ^ (2 * r + 1) + 1 := Nat.succ_pos _
    dsimp only [N]
    nlinarith
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN_ge2, fun ⟨R, hR⟩ => ?_⟩
  obtain ⟨a, b, c₀, ha_ge, hb_ge, hab_eq, hwin⟩ := exists_matching_color_windows r R
  obtain ⟨R₀, hR₀, hmatch⟩ :=
    rotate_cycleGraph_realize_and_match (by omega : a < N) Φ R hR c₀ hwin
  refine ⟨a, b, by omega, by omega, ?_⟩
  suffices htrans : ∀ (M : ℕ) [NeZero M] (hM : a + b = M)
      (R₁ : ∀ i, Set (Fin (Φ.arity i) → Fin M)),
      (@Sentence.Realize (Language.graph.sum (varLanguage Φ.arity)) (Fin M)
        (@sumStructure _ _ _ (cycleGraph M).structure (varLanguage.structure R₁)) Φ.matrix) →
      (∀ s : ℤ, -(r : ℤ) ≤ s → s ≤ r → ∀ i : Φ.Var,
        (fun _ : Fin (Φ.arity i) => (0 : Fin M) + (s : Fin M)) ∈ R₁ i ↔
        (fun _ : Fin (Φ.arity i) => (⟨a, by omega⟩ : Fin M) + (s : Fin M)) ∈ R₁ i) →
      (letI := (cycleGraph a ⊕g cycleGraph b).structure; Φ.Realize (Fin a ⊕ Fin b)) by
    exact htrans N hab_eq R₀ hR₀ hmatch
  rintro _ _ rfl R₁ hR₁ hmatch₁
  let _ := (cycleGraph (a + b)).structure
  let _ := (cycleGraph a ⊕g cycleGraph b).structure
  let R' : ∀ i, Set (Fin (Φ.arity i) → Fin a ⊕ Fin b) :=
    fun i => {t | (fun j => finSumFinEquiv (t j)) ∈ R₁ i}
  let _ := varLanguage.structure R₁
  let _ := varLanguage.structure R'
  have : Nonempty (Fin (a + b)) := ⟨0⟩
  have hhanf := hanfEquiv_colored_cycleGraph ha_ge hb_ge hmon R₁ hmatch₁
  obtain ⟨e, he⟩ := hanfEquiv_zero_iff.1 hhanf
  exact ⟨R', (realize_sentence_iff_of_nbhdIso (n := q) e he le_rfl).1 hR₁⟩

end Cslib.Logic.FO.Locality
