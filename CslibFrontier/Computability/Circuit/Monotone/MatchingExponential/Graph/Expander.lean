/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Pigeons
public import CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Combinatorics.Expander.CutRank

/-!
# The expander

The pigeons and the holes are the points of a torus, and the edges are the walks of length
seventeen in the Gabber–Galil graph `Cslib.RotationMap.gabberGalil`. Its spectral expansion is at
most `23 / 24` (`Cslib.RotationMap.spectralExpansion_gabberGalil_le`), so that of its seventeenth
power is at most `(23 / 24) ^ 17 < 1 / 2` (`Cslib.RotationMap.spectralExpansion_pow_le`), and
Tanner's estimate (`Cslib.RotationMap.card_mul_card_le_card_neighbors_mul`) gives every set of at
most a ninth of the points three times as many neighbors.

The note takes walks of length eight in a Margulis graph with a sharper eigenvalue bound. The
argument uses only that the degree is a constant, so the library's graph serves as well.

## Main definitions

* `Cslib.CryptoNotes.MonotoneMatching.walk`: the permutation of the torus along a word of labels.

## Main results

* `Cslib.CryptoNotes.MonotoneMatching.expands_walk`: the walks of length seventeen make every
  torus an expander.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching], Lemma 4.2
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv Cslib.RotationMap

/-- The points of the torus of side `q`, the vertices of the Gabber–Galil graph. -/
abbrev Torus (q : ℕ) := ZMod q × ZMod q

/-- A label of an edge of the Gabber–Galil graph: one of its four moves, taken forwards (`false`)
or backwards (`true`). -/
abbrev Generator := Fin 4 × Bool

/-- The permutation of the torus along the edges with a given label. -/
def step (q : ℕ) (g : Generator) : Perm (Torus q) :=
  bif g.2 then (gabberGalilMove q g.1).symm else gabberGalilMove q g.1

private theorem step_apply (q : ℕ) (g : Generator) (v : Torus q) :
    step q g v = (gabberGalil q).neighbor v g := by
  obtain ⟨k, _ | _⟩ := g <;> rfl

/-- The permutation of the torus that a word in the labels describes, the last letter first. -/
def walk (q : ℕ) (word : List Generator) : Perm (Torus q) := (word.map (step q)).prod

private theorem walk_cons (q : ℕ) (g : Generator) (word : List Generator) :
    walk q (g :: word) = step q g * walk q word :=
  List.prod_cons

/-- The word that undoes a word. -/
def backwards (word : List Generator) : List Generator :=
  (word.map fun g => (g.1, !g.2)).reverse

theorem walk_backwards (q : ℕ) (word : List Generator) :
    walk q (backwards word) = (walk q word)⁻¹ := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    have : step q (g.1, !g.2) = (step q g)⁻¹ := by obtain ⟨k, _ | _⟩ := g <;> rfl
    rw [walk_cons, mul_inv_rev, ← ih, ← this]
    simp [walk, backwards]

/-- Walking along a word read backwards is walking in a power of the Gabber–Galil graph. -/
private theorem walk_reverse_ofFn (q t : ℕ) (k : Fin t → Generator) (v : Torus q) :
    walk q (List.ofFn k).reverse v = ((gabberGalil q).pow t).neighbor v k := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [List.ofFn_succ, List.reverse_cons, neighbor_pow_succ, ← ih (Fin.tail k), ← step_apply]
    simp only [walk, List.map_append, List.map_reverse, List.map_ofFn, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, Perm.coe_mul, Function.comp_apply]
    rfl

/-- In a power of the Gabber–Galil graph with spectral expansion at most `1 / 2`, every set of at
most a ninth of the points has three times as many neighbors. -/
private theorem three_mul_card_le (q t : ℕ) [NeZero q] (ht : (23 / 24 : ℝ) ^ t ≤ 1 / 2)
    (T : Finset (Torus q)) (small : 9 * #T ≤ Fintype.card (Torus q)) :
    3 * #T ≤ #(T.biUnion fun v => univ.image (((gabberGalil q).pow t).neighbor v)) := by
  have tanner := ((gabberGalil q).pow t).card_mul_card_le_card_neighbors_mul T
  have μ₀ := ((gabberGalil q).pow t).spectralExpansion_nonneg
  have μ : ((gabberGalil q).pow t).spectralExpansion ≤ 1 / 2 :=
    ((gabberGalil q).spectralExpansion_pow_le t).trans <| (pow_le_pow_left₀
      (gabberGalil q).spectralExpansion_nonneg (spectralExpansion_gabberGalil_le q) t).trans ht
  generalize ((gabberGalil q).pow t).spectralExpansion = μ' at tanner μ₀ μ
  generalize #(T.biUnion fun v => univ.image (((gabberGalil q).pow t).neighbor v)) = N at tanner ⊢
  have hT : (9 * #T : ℝ) ≤ Fintype.card (ZMod q × ZMod q) := by exact_mod_cast small
  generalize (Fintype.card (ZMod q × ZMod q) : ℝ) = n at tanner hT
  have N₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have T₀ : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  have μsq : μ' ^ 2 ≤ 1 / 4 := by nlinarith
  -- Tanner's bound with `μ² ≤ 1 / 4` reads `4 |T| n ≤ N (3 |T| + n) ≤ N (4 n / 3)`.
  have : (#T : ℝ) * n ≤ N * (#T + (n - #T) / 4) :=
    tanner.trans (mul_le_mul_of_nonneg_left (by
      nlinarith [mul_le_mul_of_nonneg_right μsq (show 0 ≤ n - #T by linarith)]) N₀)
  have : (3 * #T : ℝ) ≤ N := by
    rcases T₀.eq_or_lt with h | h
    · rw [← h]; simp
    · have n₀ : 0 < n := by linarith
      nlinarith [mul_nonneg N₀ (show 0 ≤ n - 9 * #T by linarith)]
  exact_mod_cast this

/-- **Lemma 4.2.** The `8 ^ 17` walks of length seventeen make every torus an expander. -/
theorem expands_walk (q : ℕ) [NeZero q] :
    Expands fun word : Fin 17 → Generator => walk q (List.ofFn word).reverse := by
  have ht : (23 / 24 : ℝ) ^ 17 ≤ 1 / 2 := by norm_num
  -- The points with an edge to `h` are the neighbors of `h`.
  have back (h : Torus q) : (univ.image fun k : Fin 17 → Generator =>
      (walk q (List.ofFn k).reverse).symm h) =
        univ.image (((gabberGalil q).pow 17).neighbor h) := by
    ext v
    simp only [mem_image, mem_univ, true_and, Equiv.symm_apply_eq, walk_reverse_ofFn]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ((gabberGalil q).pow 17).neighbor_neighbor_rot v k⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, (((gabberGalil q).pow 17).neighbor_neighbor_rot h j).symm⟩
  have small' {T : Finset (Torus q)} (small : #T ≤ Fintype.card (Torus q) / 9) :
      9 * #T ≤ Fintype.card (Torus q) := by
    have := (Nat.le_div_iff_mul_le (by norm_num)).1 small
    omega
  refine ⟨fun T small => ?_, fun T small => ?_⟩
  · have eq : _root_.Cslib.Bipartite.neighbors
        (fun p h => ∃ i : Fin 17 → Generator, walk q (List.ofFn i).reverse p = h) T =
          T.biUnion fun v => univ.image (((gabberGalil q).pow 17).neighbor v) := by
      ext h
      simp only [_root_.Cslib.Bipartite.mem_neighbors, mem_biUnion, mem_image, mem_univ, true_and,
        walk_reverse_ofFn]
    rw [eq]
    exact_mod_cast three_mul_card_le q 17 ht T (small' small)
  · have eq : _root_.Cslib.Bipartite.neighbors
        (fun h p => ∃ i : Fin 17 → Generator, walk q (List.ofFn i).reverse p = h) T =
          T.biUnion fun h => univ.image (((gabberGalil q).pow 17).neighbor h) := by
      ext p
      simp only [_root_.Cslib.Bipartite.mem_neighbors, mem_biUnion, ← back, mem_image, mem_univ,
        true_and, Equiv.symm_apply_eq]
      exact exists_congr fun h => and_congr_right fun _ => exists_congr fun i => eq_comm
    rw [eq]
    exact_mod_cast three_mul_card_le q 17 ht T (small' small)

end MonotoneMatching

end Cslib.CryptoNotes
