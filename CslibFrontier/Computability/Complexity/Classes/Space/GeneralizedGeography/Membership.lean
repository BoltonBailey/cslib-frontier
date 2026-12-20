/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GeneralizedGeography
public import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Generalized Geography is in `PSPACE`

Generalized Geography is a game of polynomially many moves, so it is in `PSPACE` by the
characterization of `PSPACE` through games of single-bit moves
(`Cslib.Complexity.IsGameVerifier.mem_PSPACE`). On a graph with `B` arcs, a move of Geography is a
block of `2 * B` single-bit moves, alternately chosen by the existential and the universal player.
The bits of the player to move in the block (`Cslib.Complexity.GeneralizedGeography.moverBits`:
the moves at even positions for the first player, at odd positions for the second) name the index
of the arc taken, as the position of their first `true` bit
(`Cslib.Complexity.GeneralizedGeography.choice`), and the other player's bits in the block do not
matter. A move naming an arc that does not leave the token for an unvisited declared vertex loses
(`Cslib.Complexity.GeneralizedGeography.legal`).

Each move visits a new declared vertex, so a play has at most `n` moves for `n` declared vertex
entries, and one more block decides the loser: the winning condition
(`Cslib.Complexity.GeneralizedGeography.verifier`) replays `n + 1` blocks
(`Cslib.Complexity.GeneralizedGeography.step`), and the existential player wins the game of
single-bit moves exactly when the first player wins Generalized Geography. The replay is a fold
whose state grows by at most one vertex per block, polynomial-time in the graph and the moves.

## Main definitions

* `Cslib.Complexity.GeneralizedGeography.moverBits`, `Cslib.Complexity.GeneralizedGeography.choice`:
  the bits of a move and the arc they name.
* `Cslib.Complexity.GeneralizedGeography.legal`: a legal move.
* `Cslib.Complexity.GeneralizedGeography.step`, `Cslib.Complexity.GeneralizedGeography.verifier`:
  the replay of a play.

## Main results

* `Cslib.Complexity.GeneralizedGeography.alternation_moverBits_true`,
  `Cslib.Complexity.GeneralizedGeography.alternation_moverBits_false`: the other player's bits in a
  block do not matter.
* `Cslib.Complexity.GeneralizedGeography.exists_legal_iff`,
  `Cslib.Complexity.GeneralizedGeography.forall_legal_iff`: the legal arcs are the moves of
  Generalized Geography.
* `Cslib.Complexity.GeneralizedGeography.alternation_foldl_step`: the game of single-bit moves is
  Generalized Geography.
* `Cslib.Complexity.GeneralizedGeography.isGameVerifier_verifier`: the replay is a game verifier of
  Generalized Geography.
* `Cslib.Complexity.GeneralizedGeography.length_encPlay_step_le`: a block adds at most one vertex
  to a play.
* `Cslib.Complexity.GeneralizedGeography.computableInPolyTime_verifier`: the replay is
  polynomial-time.
* `Cslib.Complexity.GeneralizedGeography_mem_PSPACE`: Generalized Geography is in `PSPACE`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 8.14][Sipser2013]
* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

@[expose] public section

namespace Cslib.Complexity

namespace GeneralizedGeography

open Turing.MultiTapeTM

/-! ### The bits of a move -/

/-- The bits of the player to move in the first block of `2 * B` single-bit moves: the moves at
even positions for the first player (`first = true`), at odd positions for the second. -/
def moverBits (B : ℕ) (first : Bool) (z : List Bool) : List Bool :=
  (List.range B).map fun j => z.getD (2 * j + if first then 0 else 1) false

@[simp]
theorem length_moverBits (B : ℕ) (first : Bool) (z : List Bool) :
    (moverBits B first z).length = B := by
  simp [moverBits]

private theorem moverBits_cons_cons (B : ℕ) (first b c : Bool) (z : List Bool) :
    moverBits (B + 1) first (b :: c :: z) = (if first then b else c) :: moverBits B first z := by
  simp only [moverBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · cases first <;> rfl
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [show 2 * (j + 1) + (if first then 0 else 1) = 2 * j + (if first then 0 else 1) + 1 + 1 by
      ring, List.getD_cons_succ, List.getD_cons_succ]

/-- Only the first block is read. -/
private theorem moverBits_take (B : ℕ) (first : Bool) (z : List Bool) :
    moverBits B first (z.take (2 * B)) = moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

private theorem alternation_moverBits_succ {ns : List ℕ} {B : ℕ} {first b c : Bool}
    {F : List Bool → List Bool → Prop} :
    Alternation true (List.replicate (2 * B) 1 ++ ns)
      (fun v => F (moverBits (B + 1) first (b :: c :: v)) ((b :: c :: v).drop (2 * B + 1 + 1))) ↔
      Alternation true (List.replicate (2 * B) 1 ++ ns)
        (fun v => F ((if first then b else c) :: moverBits B first v) (v.drop (2 * B))) :=
  alternation_congr fun v => by
    rw [moverBits_cons_cons]
    rfl

/-- **A move of the first player**: in a block of `2 * B` single-bit moves, if only the bits at
even positions matter, the universal player's moves are vacuous and the existential player chooses
the `B` bits. -/
theorem alternation_moverBits_true {ns : List ℕ} :
    ∀ {B : ℕ} {F : List Bool → List Bool → Prop},
      Alternation true (List.replicate (2 * B) 1 ++ ns)
          (fun z => F (moverBits B true z) (z.drop (2 * B))) ↔
        ∃ x : List Bool, x.length = B ∧ Alternation true ns (F x)
  | 0, _ => by simp [moverBits, List.length_eq_zero_iff]
  | B + 1, F => by
    have ih (b : Bool) := alternation_moverBits_true (ns := ns) (B := B)
      (F := fun x r => F (b :: x) r)
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, alternation_true_one_cons, alternation_false_one_cons,
      alternation_moverBits_succ, ite_true, ih, forall_const]
    exact ⟨fun ⟨b, x, hx, h⟩ => ⟨b :: x, by simp [hx], h⟩, fun ⟨x, hx, h⟩ => by
      obtain ⟨b, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
      exact ⟨b, x, by simpa using hx, h⟩⟩

/-- **A move of the second player**: in a block of `2 * B` single-bit moves, if only the bits at
odd positions matter, the existential player's moves are vacuous and the universal player chooses
the `B` bits. -/
theorem alternation_moverBits_false {ns : List ℕ} :
    ∀ {B : ℕ} {F : List Bool → List Bool → Prop},
      Alternation true (List.replicate (2 * B) 1 ++ ns)
          (fun z => F (moverBits B false z) (z.drop (2 * B))) ↔
        ∀ y : List Bool, y.length = B → Alternation true ns (F y)
  | 0, _ => by simp [moverBits, List.length_eq_zero_iff]
  | B + 1, F => by
    have ih (c : Bool) := alternation_moverBits_false (ns := ns) (B := B)
      (F := fun y r => F (c :: y) r)
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, alternation_true_one_cons, alternation_false_one_cons,
      alternation_moverBits_succ, Bool.false_eq_true, ↓reduceIte, ih, exists_const]
    exact ⟨fun h x hx => by
        obtain ⟨b, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
        exact h b x (by simpa using hx),
      fun h b x hx => h (b :: x) (by simp [hx])⟩

/-! ### Choosing an arc -/

/-- The index of the arc named by the bits of a move: the position of their first `true` bit. -/
def choice (bits : List Bool) : ℕ := bits.idxOf true

/-- The bits naming the arc of index `i` among `B`. -/
private def indicator (B i : ℕ) : List Bool :=
  List.replicate i false ++ true :: List.replicate (B - i - 1) false

private theorem length_indicator {B i : ℕ} (h : i < B) : (indicator B i).length = B := by
  simp only [indicator, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem choice_indicator (B i : ℕ) : choice (indicator B i) = i := by
  rw [choice, indicator, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp

/-- The arc of index `i`, or `(0, 0)` past the last arc. -/
def arc (G : Graph) (i : ℕ) : ℕ × ℕ := G.edges.getD i (0, 0)

/-- The arc of index `i` is a legal move with the token at `v` and the vertices `vis` visited: it
leaves `v` for an unvisited declared vertex. -/
def legal (G : Graph) (vis : List ℕ) (v i : ℕ) : Bool :=
  decide (i < G.edges.length) && decide ((arc G i).1 = v) && decide ((arc G i).2 ∈ G.vertices) &&
    !decide ((arc G i).2 ∈ vis)

private theorem arc_eq {G : Graph} {i : ℕ} (hi : i < G.edges.length) : arc G i = G.edges[i] :=
  List.getD_eq_getElem _ _ hi

theorem legal_eq_true_iff {G : Graph} {vis : List ℕ} {v i : ℕ} :
    legal G vis v i = true ↔ ∃ h : i < G.edges.length,
      G.edges[i].1 = v ∧ G.edges[i].2 ∈ G.vertices ∧ G.edges[i].2 ∉ vis := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, by simpa only [arc_eq hi] using h⟩,
    fun ⟨hi, h⟩ => ⟨hi, by simpa only [arc_eq hi] using h⟩⟩

/-- Legal arcs are the moves of Generalized Geography. -/
theorem exists_legal_iff {G : Graph} {vis : List ℕ} {v : ℕ} {R : ℕ → Prop} :
    (∃ x : List Bool, x.length = G.edges.length ∧ legal G vis v (choice x) = true ∧
        R (arc G (choice x)).2) ↔
      ∃ w, (v, w) ∈ G.edges ∧ w ∈ G.vertices ∧ w ∉ vis ∧ R w := by
  constructor
  · rintro ⟨x, -, hlegal, hR⟩
    obtain ⟨hi, h₁, h₂, h₃⟩ := legal_eq_true_iff.1 hlegal
    exact ⟨_, h₁ ▸ List.getElem_mem hi, h₂, h₃, arc_eq hi ▸ hR⟩
  · rintro ⟨w, hvw, hw, hwvis, hR⟩
    obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hvw
    refine ⟨indicator G.edges.length i, length_indicator hi, ?_, ?_⟩
    · rw [choice_indicator, legal_eq_true_iff]
      exact ⟨hi, by simp [hiw, hw, hwvis]⟩
    · rwa [choice_indicator, arc_eq hi, hiw]

/-- The second player's legal arcs are the moves of Generalized Geography. -/
theorem forall_legal_iff {G : Graph} {vis : List ℕ} {v : ℕ} {R : ℕ → Prop} :
    (∀ y : List Bool, y.length = G.edges.length → legal G vis v (choice y) = true →
        R (arc G (choice y)).2) ↔
      ∀ w, (v, w) ∈ G.edges → w ∈ G.vertices → w ∉ vis → R w := by
  have h := not_iff_not.mpr (exists_legal_iff (G := G) (vis := vis) (v := v) (R := fun w => ¬R w))
  simpa only [not_exists, not_and, Classical.not_not] using h

/-! ### Replaying a play -/

/-- A play: its outcome once it is over (`some true` when the first player has won), whether the
first player is to move, the visited vertices and the vertex of the token. -/
structure Play where
  /-- The outcome once the play is over (`some true` when the first player has won). -/
  outcome : Option Bool
  /-- Whether the first player is to move. -/
  first : Bool
  /-- The visited vertices. -/
  visited : List ℕ
  /-- The vertex of the token. -/
  current : ℕ
  deriving DecidableEq

/-- The play after a move by the bits `bits` of the player to move: the token moves along the arc
they name if it is legal, and otherwise the player to move loses. -/
def next (G : Graph) (first : Bool) (vis : List ℕ) (v : ℕ) (bits : List Bool) : Play :=
  if legal G vis v (choice bits) then
    ⟨none, !first, (arc G (choice bits)).2 :: vis, (arc G (choice bits)).2⟩
  else ⟨some !first, first, vis, v⟩

/-- **One block of single-bit moves**: a play that is over stays over, and otherwise the player to
move moves by its bits in the block. -/
def step (G : Graph) (B : ℕ) (st : Play) (block : List Bool) : Play :=
  if st.outcome.isSome then st
  else next G st.first st.visited st.current (moverBits B st.first block)

/-- The first `R` blocks of `2 * B` single-bit moves. -/
def blocks (B R : ℕ) (z : List Bool) : List (List Bool) :=
  (List.range R).map fun r => (z.drop (2 * B * r)).take (2 * B)

private theorem blocks_succ (B R : ℕ) (z : List Bool) :
    blocks B (R + 1) z = z.take (2 * B) :: blocks B R (z.drop (2 * B)) := by
  simp only [blocks, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    List.drop_zero]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

/-- The blocks only read their moves. -/
private theorem blocks_take (B R : ℕ) (z : List Bool) :
    blocks B R (z.take (2 * B * R)) = blocks B R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 2 * B * r + 2 * B ≤ 2 * B * R := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  omega

/-- A play that is over stays over. -/
private theorem foldl_step_some (G : Graph) (B : ℕ) (b : Bool) (first : Bool) (vis : List ℕ)
    (v : ℕ) :
    ∀ bs : List (List Bool),
      bs.foldl (step G B) ⟨some b, first, vis, v⟩ = ⟨some b, first, vis, v⟩
  | [] => rfl
  | _ :: bs => by
    rw [List.foldl_cons, step, ite_eq_left (show (some b).isSome = true from rfl)]
    exact foldl_step_some G B b first vis v bs

/-- **The game of single-bit moves is Generalized Geography**: from a play in progress with fewer
than `r` unvisited declared vertices, the existential player wins the game of `r` blocks of
`2 * B` single-bit moves, `B` the number of arcs, exactly when the first player wins Generalized
Geography from the position (if the first player is to move) or loses it (if the second player is
to move). -/
theorem alternation_foldl_step (G : Graph) :
    ∀ (r : ℕ) (first : Bool) (vis : List ℕ) (v : ℕ),
      (G.vertices.toFinset \ vis.toFinset).card < r →
      (Alternation true (List.replicate (2 * G.edges.length * r) 1) (fun z =>
          ((blocks G.edges.length r z).foldl (step G G.edges.length)
            ⟨none, first, vis, v⟩).outcome.getD false = true) ↔
        (first = true ↔ G.GeographyWins vis v))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, first, vis, v, hr => by
    set B := G.edges.length
    let wins (first : Bool) (bits rest : List Bool) : Prop :=
      ((blocks B r rest).foldl (step G B) (next G first vis v bits)).outcome.getD false = true
    have hP (z : List Bool) :
        ((blocks B (r + 1) z).foldl (step G B) ⟨none, first, vis, v⟩).outcome.getD false = true ↔
          wins first (moverBits B first z) (z.drop (2 * B)) := by
      rw [blocks_succ, List.foldl_cons, step, ite_eq_right (by simp), moverBits_take]
    have hstep (bits : List Bool) :
        Alternation true (List.replicate (2 * B * r) 1) (wins first bits) ↔
          if legal G vis v (choice bits) = true then
            ((!first) = true ↔ G.GeographyWins ((arc G (choice bits)).2 :: vis)
              (arc G (choice bits)).2)
          else (!first) = true := by
      by_cases hl : legal G vis v (choice bits) = true
      · obtain ⟨hi, -, h₂, h₃⟩ := legal_eq_true_iff.1 hl
        have hlt := Graph.card_sdiff_cons_lt (arc_eq hi ▸ h₂) (arc_eq hi ▸ h₃)
        simp only [wins, next, ite_eq_left hl]
        exact alternation_foldl_step G r _ _ _ (by omega)
      · simp only [wins, next, ite_eq_right hl, foldl_step_some, Option.getD_some,
          alternation_const]
    rw [show 2 * B * (r + 1) = 2 * B + 2 * B * r by ring, List.replicate_add,
      alternation_congr hP]
    cases first
    · simp only [alternation_moverBits_false (F := wins false), hstep, Bool.not_false, true_iff,
        ite_true_right, Bool.false_eq_true, false_iff]
      exact (forall_legal_iff (R := fun w => G.GeographyWins (w :: vis) w)).trans
        Graph.not_geographyWins_iff.symm
    · simp only [alternation_moverBits_true (F := wins true), hstep, Bool.not_true,
        Bool.false_eq_true, false_iff, ite_false_right, true_iff]
      exact (exists_legal_iff (R := fun w => ¬G.GeographyWins (w :: vis) w)).trans
        Graph.geographyWins_iff.symm

/-! ### The game verifier -/

/-- **The winning condition of Generalized Geography as a game of single-bit moves**: on a graph
with `B` arcs and `n` declared vertex entries, replay `n + 1` blocks of `2 * B` single-bit moves
from the start vertex, the first player to move; the existential player wins when the first player
does. -/
def verifier (x : GeneralizedGeographyInstance × List Bool) : Bool :=
  ((blocks x.1.graph.edges.length (x.1.graph.vertices.length + 1) x.2).foldl
    (step x.1.graph x.1.graph.edges.length) ⟨none, true, [x.1.start], x.1.start⟩).outcome.getD false

/-- The arcs and the declared vertex entries of a graph are no more than the length of the encoded
instance. -/
private theorem length_le_length_encode (x : GeneralizedGeographyInstance) :
    x.graph.edges.length ≤ (encGeneralizedGeography x).length ∧
      x.graph.vertices.length ≤ (encGeneralizedGeography x).length := by
  have h₁ := length_le_length_encList (encProd encNat encNat) x.graph.edges
  have h₂ := length_le_length_encList encNat x.graph.vertices
  rw [encGeneralizedGeography_apply]
  enc_len [encGraph_apply]

/-- **The replay is a game verifier of Generalized Geography**, with `2 * (n + 1) ^ 2` single-bit
moves on instances of encoded length `n`. -/
theorem isGameVerifier_verifier :
    IsGameVerifier encGeneralizedGeography ((Polynomial.X + 1) ^ 2) verifier
      GeneralizedGeography := by
  rintro ⟨G, s⟩
  obtain ⟨hB, hV⟩ := length_le_length_encode ⟨G, s⟩
  have hle : 2 * G.edges.length * (G.vertices.length + 1) ≤
      2 * ((Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (encGeneralizedGeography ⟨G, s⟩).length := by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  have hcount : (G.vertices.toFinset \ [s].toFinset).card < G.vertices.length + 1 :=
    Nat.lt_succ_of_le ((Finset.card_le_card Finset.sdiff_subset).trans (List.toFinset_card_le _))
  rw [mem_GeneralizedGeography, ← Nat.add_sub_cancel' hle, List.replicate_add,
    alternation_append_iff fun z => by rw [sum_replicate_one, verifier, verifier, blocks_take]]
  exact ((alternation_foldl_step G _ true [s] s hcount).trans (by simp)).symm

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

/-- Plays encoded as framed tuples `(outcome, (first, (visited, current)))`: the outcome as a
silent option (`encSilentOption encBool`), the player to move (`encBool`), the visited vertices in
binary (`encList encNat`), and the vertex of the token in binary (`encNat`). -/
enc_structure encPlay : Play where
  outcome : (encSilentOption encBool), first : encBool, visited : (encList encNat),
  current : encNat

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The bits of a move are polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_moverBits {B : γ → ℕ} {first : γ → Bool}
    {z : γ → List Bool} (hB : ComputableInPolyTime B encIn encUnary)
    (hfirst : ComputableInPolyTime first encIn encBool)
    (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun x => moverBits (B x) (first x) (z x)) encIn
      (encList encBool) := by
  unfold moverBits
  fun_prop

/-- A move is polynomial-time. -/
private theorem computableInPolyTime_next :
    ComputableInPolyTime
      (fun p : (Graph × Play) × List Bool =>
        next p.1.1 p.1.2.first p.1.2.visited p.1.2.current p.2)
      (encProd (encProd encGraph encPlay) (encList encBool)) encPlay := by
  have _ : ComputableInPolyTime
      (fun p : (Graph × Play) × List Bool => arc p.1.1 (choice p.2))
      (encProd (encProd encGraph encPlay) (encList encBool)) (encProd encNat encNat) := by
    polytime [arc, choice]
  have hlegal : ComputableInPolyTime
      (fun p : (Graph × Play) × List Bool =>
        legal p.1.1 p.1.2.visited p.1.2.current (choice p.2))
      (encProd (encProd encGraph encPlay) (encList encBool)) encBool := by
    polytime [legal, choice]
  unfold next
  exact ite' hlegal (by polytime) (by polytime)

/-- A target of an arc is no longer in binary than the encoded graph. -/
private theorem length_encNat_le_of_mem {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.edges) :
    (encNat e.2).length ≤ (encGraph G).length := by
  have h₁ := sum_length_le_length_encList (encProd encNat encNat) G.edges
  have h₂ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a =>
    (encProd encNat encNat a).length) he)
  have h₃ := length_le_encProd_right encNat encNat e
  enc_len [encGraph_apply] at h₁ h₂ h₃ ⊢

/-- **A block adds at most one vertex to a play.** -/
theorem length_encPlay_step_le (G : Graph) (B : ℕ) (st : Play) (block : List Bool) :
    (encPlay (step G B st block)).length ≤ (encPlay st).length + 5 * (encGraph G).length + 4 := by
  obtain ⟨o, first, vis, v⟩ := st
  cases o with
  | some _ =>
    simp only [step, Option.isSome_some, ↓reduceIte]
    omega
  | none =>
    simp only [step, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, next]
    split_ifs with hl
    · obtain ⟨hi, -, -, -⟩ := legal_eq_true_iff.1 hl
      have hw := length_encNat_le_of_mem (G := G)
        (List.getElem_mem (l := G.edges) (n := choice (moverBits B first block)) hi)
      rw [← arc_eq hi] at hw
      enc_len [encPlay_apply, encList_cons] at hw ⊢
    · enc_len [encPlay_apply]

/-- The inputs of the verifier: a graph with a start vertex, and the moves. -/
private abbrev encInput : GeneralizedGeographyInstance × List Bool ↪ List Bool :=
  encProd encGeneralizedGeography encBits

/-- The inputs of a block of the replay: the input of the verifier, a play and a block. -/
private abbrev encStep :
    (((GeneralizedGeographyInstance × List Bool) × Play) × List Bool) ↪ List Bool :=
  encProd (encProd encInput encPlay) encBits

/-- **The replay is polynomial-time**: a fold over the blocks whose state grows by at most one
vertex per block. -/
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd encGeneralizedGeography encBits) encBool := by
  have hblocks : ComputableInPolyTime
      (fun x : GeneralizedGeographyInstance × List Bool =>
        blocks x.1.graph.edges.length (x.1.graph.vertices.length + 1) x.2)
      encInput (encList encBits) := by polytime [blocks]
  have hstep : ComputableInPolyTime
      (fun p : (((GeneralizedGeographyInstance × List Bool) × Play) × List Bool) =>
        step p.1.1.1.graph p.1.1.1.graph.edges.length p.1.2 p.2)
      encStep encPlay := by
    have _ : ComputableInPolyTime
        (fun p : (((GeneralizedGeographyInstance × List Bool) × Play) × List Bool) =>
          next p.1.1.1.graph p.1.2.first p.1.2.visited p.1.2.current
            (moverBits p.1.1.1.graph.edges.length p.1.2.first p.2)) encStep encPlay :=
      computableInPolyTime_next.comp (encIn := encStep)
        (g := fun p : (((GeneralizedGeographyInstance × List Bool) × Play) × List Bool) =>
          ((p.1.1.1.graph, p.1.2), moverBits p.1.1.1.graph.edges.length p.1.2.first p.2))
        (by polytime)
    polytime [step]
  have _ := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun x : GeneralizedGeographyInstance × List Bool =>
      step x.1.graph x.1.graph.edges.length)
    (by polytime : ComputableInPolyTime
      (fun x : GeneralizedGeographyInstance × List Bool =>
        (⟨none, true, [x.1.start], x.1.start⟩ : Play)) encInput encPlay)
    ⟨hblocks, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 5 * (encInput x).length + 4)
    ⟨by growth_poly, fun x st b _ => (length_encPlay_step_le _ _ st b).trans (by
      enc_len [encInput, encGeneralizedGeography_apply])⟩
  polytime [verifier]

end PolyTime

end GeneralizedGeography

open GeneralizedGeography Turing.MultiTapeTM

/-- **Generalized Geography is in `PSPACE`** [Sipser, Theorem 8.14][Sipser2013]: it is a game of
polynomially many moves whose winning condition is polynomial-time. -/
theorem GeneralizedGeography_mem_PSPACE :
    GeneralizedGeography ∈ PSPACE encGeneralizedGeography :=
  isGameVerifier_verifier.mem_PSPACE computableInPolyTime_verifier

end Cslib.Complexity
