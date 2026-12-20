/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic
import CslibFrontier.Foundations.Data.Set.EqOnUpdate

/-!
# Generalized-quantifier pebble games

A single-variable quantifier kind `Q` (`Cslib.Logic.FO.FiniteVariable.Quantifier`) induces a
`k`-pebble game between `L`-structures `M` and `N` parameterized by its one-round step condition
`QuantGameStep.Step (Q := Q) : (M → N → Prop) → Prop` ([Hella1996], [Libkin2004], [Immerman1999]).
In each round Spoiler selects a pebble index `i : Fin k`, and the two players execute one round of
the `Q`-step on the continuation relation
`fun c d => Win (insert i S) (Function.update a i c) (Function.update b i d)`.

Instantiating `QuantGameStep` at:
* `FiniteVariable.ExistentialQuant` (total surjective correspondence, back-and-forth) yields the
  standard `k`-pebble game for `FO^k` and `L^k_{∞ω}`
  (`CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame`);
* `FiniteVariable.CountingQuant` (bijection `M ≃ N`) yields Hella's bijective `k`-pebble game for
  `C^k` and `C^k_{∞ω}` (`CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame`).

All structural laws of the game—monotonicity in rounds and placed pebbles, independence of unplaced
pebbles, pebble reindexing, reflexivity, symmetry, transitivity, isomorphism invariance,
monotonicity in the step condition, back-and-forth invariants, finite-structure saturation of the
infinite game (`genPebbleWinsForever_iff_forall_genPebbleWins`), and soundness for `GenFormula`—are
proved once here for arbitrary `Q`.

A position is a set `S : Set (Fin k)` of placed pebble indices together with total assignments
`a : Fin k → M` and `b : Fin k → N`; only the values on `S` matter (`genPebbleWins_congr`). Since
positions are total assignments, for `k > 0` and empty `M` or `N` statements about positions are
vacuous.

## Main definitions

* `Cslib.Logic.FO.PartialIsoOn`: the pebbles in `S` define a partial isomorphism.
* `Cslib.Logic.FO.QuantGameStep`, `Cslib.Logic.FO.QuantGameSymm`,
  `Cslib.Logic.FO.QuantGameTrans`, `Cslib.Logic.FO.QuantGameCompact`: one-step quantifier game
  interface and its symmetry, transitivity, and antitone-intersection (compactness) laws.
* `Cslib.Logic.FO.GenPebbleWins`: Duplicator wins the `n`-round `Q`-pebble game from a position.
* `Cslib.Logic.FO.IsGenPebbleBackAndForth`: invariants that Duplicator can maintain forever in the
  `Q`-pebble game.
* `Cslib.Logic.FO.GenPebbleWinsForever`: Duplicator wins the infinite `Q`-pebble game.

## Main results

* `Cslib.Logic.FO.GenPebbleWins.mono`, `Cslib.Logic.FO.GenPebbleWins.of_subset`,
  `Cslib.Logic.FO.genPebbleWins_congr`, `Cslib.Logic.FO.genPebbleWins_comp_equiv_iff`: monotonicity,
  independence of unplaced pebbles, and pebble reindexing.
* `Cslib.Logic.FO.GenPebbleWins.refl`, `Cslib.Logic.FO.GenPebbleWins.symm`,
  `Cslib.Logic.FO.GenPebbleWins.trans`, `FirstOrder.Language.Equiv.genPebbleWins`,
  `FirstOrder.Language.Equiv.genPebbleWinsForever`: equivalence-relation laws and invariance under
  isomorphism.
* `Cslib.Logic.FO.GenPebbleWins.of_step_imp`, `Cslib.Logic.FO.GenPebbleWinsForever.of_step_imp`:
  a stronger one-step condition implies winning the weaker game.
* `Cslib.Logic.FO.genPebbleWinsForever_iff_forall_genPebbleWins`: under `QuantGameCompact`, the
  infinite game is won iff every finite game is.
* `Cslib.Logic.FO.GenPebbleWins.realize_iff`, `Cslib.Logic.FO.GenPebbleWinsForever.realize_iff`:
  soundness of generalized-quantifier pebble games for `GenFormula Q L k`.

## References

* [L. Hella, *Logical hierarchies in PTIME*][Hella1996] (unverified locator).
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 11.2.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 6.1 and Section 12.4
  (unverified locator).
-/

public section

universe u v w w' w''

open FirstOrder Language Structure
open Cslib.ForMathlib.Set.EqOn (update_insert)

namespace Cslib.Logic.FO

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-! ### Partial isomorphisms on placed pebbles -/

variable (L) in
/-- The pebbles with indices in `S` define a partial isomorphism `a i ↦ b i`: the map is well
defined and injective, and it preserves and reflects every relation among placed pebbles. -/
structure PartialIsoOn (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop where
  /-- Two placed pebbles coincide in `M` exactly when they coincide in `N`. -/
  eq_iff : ∀ i ∈ S, ∀ j ∈ S, a i = a j ↔ b i = b j
  /-- Every relation holds of placed pebbles in `M` exactly when it holds of them in `N`. -/
  relMap_iff : ∀ {l} (R : L.Relations l) (f : Fin l → Fin k), (∀ t, f t ∈ S) →
    (RelMap R (a ∘ f) ↔ RelMap R (b ∘ f))

theorem PartialIsoOn.refl (S : Set (Fin k)) (a : Fin k → M) : PartialIsoOn L S a a :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem PartialIsoOn.symm {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PartialIsoOn L S a b) : PartialIsoOn L S b a :=
  ⟨fun i hi j hj => (h.eq_iff i hi j hj).symm, fun R f hf => (h.relMap_iff R f hf).symm⟩

theorem PartialIsoOn.trans {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} {c : Fin k → P}
    (h₁ : PartialIsoOn L S a b) (h₂ : PartialIsoOn L S b c) : PartialIsoOn L S a c :=
  ⟨fun i hi j hj => (h₁.eq_iff i hi j hj).trans (h₂.eq_iff i hi j hj),
    fun R f hf => (h₁.relMap_iff R f hf).trans (h₂.relMap_iff R f hf)⟩

theorem PartialIsoOn.mono {S T : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (hST : S ⊆ T)
    (h : PartialIsoOn L T a b) : PartialIsoOn L S a b :=
  ⟨fun i hi j hj => h.eq_iff i (hST hi) j (hST hj),
    fun R f hf => h.relMap_iff R f fun t => hST (hf t)⟩

/-- A partial isomorphism on `S` depends only on the values of the pebbles in `S`. -/
theorem PartialIsoOn.congr {S : Set (Fin k)} {a a' : Fin k → M} {b b' : Fin k → N}
    (ha : Set.EqOn a a' S) (hb : Set.EqOn b b' S) (h : PartialIsoOn L S a b) :
    PartialIsoOn L S a' b' :=
  ⟨fun i hi j hj => ha hi ▸ ha hj ▸ hb hi ▸ hb hj ▸ h.eq_iff i hi j hj, fun R f hf => by
    have haf : a' ∘ f = a ∘ f := funext fun t => (ha (hf t)).symm
    have hbf : b' ∘ f = b ∘ f := funext fun t => (hb (hf t)).symm
    simpa only [haf, hbf] using h.relMap_iff R f hf⟩

/-- With no pebbles placed, every position is a partial isomorphism, provided `L` has no nullary
relation symbols: these are sentences that the two structures would have to agree on. -/
theorem partialIsoOn_empty [IsEmpty (L.Relations 0)] (a : Fin k → M) (b : Fin k → N) :
    PartialIsoOn L ∅ a b :=
  ⟨fun _ hi => absurd hi (Set.notMem_empty _), fun {l} R f hf => by
    cases l with
    | zero => exact isEmptyElim R
    | succ _ => exact absurd (hf 0) (Set.notMem_empty _)⟩

private theorem PartialIsoOn.comp_mapsTo {k' : ℕ} {g : Fin k' → Fin k}
    {S : Set (Fin k)} {T : Set (Fin k')} {a : Fin k → M} {b : Fin k → N}
    (h : PartialIsoOn L S a b) (hg : Set.MapsTo g T S) : PartialIsoOn L T (a ∘ g) (b ∘ g) :=
  ⟨fun i hi j hj => h.eq_iff (g i) (hg hi) (g j) (hg hj),
    fun R f hf => h.relMap_iff R (g ∘ f) fun t => hg (hf t)⟩

/-- Reindexing pebble names along a bijection preserves partial isomorphisms. -/
theorem partialIsoOn_comp_equiv_iff {k' : ℕ} (σ : Fin k' ≃ Fin k) {S : Set (Fin k)}
    {a : Fin k → M} {b : Fin k → N} :
    PartialIsoOn L (σ ⁻¹' S) (a ∘ σ) (b ∘ σ) ↔ PartialIsoOn L S a b := by
  refine ⟨fun h => ?_, fun h => h.comp_mapsTo fun _ hi => hi⟩
  have hσ : Set.MapsTo σ.symm S (σ ⁻¹' S) := fun _ hi => by
    simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hi
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h.comp_mapsTo hσ

/-- Updating pebble `i` to an already-placed pebble `a j₀` (`j₀ ∈ S`) preserves `PartialIsoOn`
when paired with `b j₀`. -/
theorem PartialIsoOn.update_of_mem {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PartialIsoOn L S a b) {i j₀ : Fin k} (hj₀ : j₀ ∈ S) {c : M} (hc : a j₀ = c) :
    PartialIsoOn L (insert i S) (Function.update a i c) (Function.update b i (b j₀)) := by
  let g : Fin k → Fin k := Function.update id i j₀
  have hgS : Set.MapsTo g (insert i S) S := by
    intro r hr
    rcases eq_or_ne r i with rfl | hri <;> simp_all [g]
  have ha : Function.update a i c = a ∘ g := hc ▸ (Function.comp_update a id i j₀).symm
  have hb : Function.update b i (b j₀) = b ∘ g := (Function.comp_update b id i j₀).symm
  rw [ha, hb]
  exact h.comp_mapsTo hgS

/-- Equality preservation on `insert i S` when updating pebble `i` to fresh elements `c` and `d`
outside `{a j | j ∈ S ∧ j ≠ i}` and `{b j | j ∈ S ∧ j ≠ i}`. -/
theorem PartialIsoOn.update_eq_iff_of_fresh {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PartialIsoOn L S a b) {i : Fin k} {c : M} {d : N}
    (hc : ∀ j ∈ S, j ≠ i → a j ≠ c) (hd : ∀ j ∈ S, j ≠ i → d ≠ b j)
    {r : Fin k} (hr : r ∈ insert i S) {q : Fin k} (hq : q ∈ insert i S) :
    Function.update a i c r = Function.update a i c q ↔
      Function.update b i d r = Function.update b i d q := by
  by_cases hri : r = i <;> by_cases hqi : q = i
  · simp [hri, hqi]
  · simp only [hri, Function.update_self, Function.update_of_ne hqi]
    exact iff_of_false (fun hca => hc q ((Set.mem_insert_iff.1 hq).resolve_left hqi) hqi hca.symm)
      (hd q ((Set.mem_insert_iff.1 hq).resolve_left hqi) hqi)
  · simp only [hqi, Function.update_self, Function.update_of_ne hri]
    exact iff_of_false (hc r ((Set.mem_insert_iff.1 hr).resolve_left hri) hri)
      fun hbd => hd r ((Set.mem_insert_iff.1 hr).resolve_left hri) hri hbd.symm
  · simp only [Function.update_of_ne hri, Function.update_of_ne hqi]
    exact h.eq_iff r ((Set.mem_insert_iff.1 hr).resolve_left hri)
      q ((Set.mem_insert_iff.1 hq).resolve_left hqi)

/-! ### One-step quantifier game interface -/

/-- One-step game condition for a single-variable quantifier kind `Q` between domains `M` and `N`.
Given the winning relation `R : M → N → Prop` for the remaining rounds after moving one pebble,
`Step R` asserts that Duplicator wins the single round. It must be monotone in `R`, satisfied by
any bijection whose graph lies in `R`, and sound for evaluating every quantifier `q : Q`. -/
class QuantGameStep (Q : Type) (M : Type w) (N : Type w')
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N] where
  /-- One-round winning condition on the continuation relation `R : M → N → Prop`. -/
  Step : (M → N → Prop) → Prop
  /-- Weakening the continuation relation preserves a winning step. -/
  step_mono : ∀ {R R' : M → N → Prop}, (∀ c d, R c d → R' c d) → Step R → Step R'
  /-- Any bijection whose graph is contained in `R` witnesses a winning step. -/
  step_of_equiv : ∀ {R : M → N → Prop} (f : M ≃ N), (∀ c, R c (f c)) → Step R
  /-- A winning step preserves the truth of every quantifier `q : Q`. -/
  eval_iff_of_step : ∀ {R : M → N → Prop} {pM : M → Prop} {pN : N → Prop} (q : Q),
    Step R → (∀ {c d}, R c d → (pM c ↔ pN d)) →
    (FiniteVariable.Quantifier.eval q pM ↔ FiniteVariable.Quantifier.eval q pN)

/-- Symmetry of the one-step game condition for `Q` between `M` and `N`. -/
class QuantGameSymm (Q : Type) (M : Type w) (N : Type w')
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [QuantGameStep Q M N] [QuantGameStep Q N M] : Prop where
  /-- Flipping the continuation relation preserves a winning step. -/
  step_symm : ∀ {R : M → N → Prop},
    QuantGameStep.Step (Q := Q) R → QuantGameStep.Step (Q := Q) fun d c => R c d

/-- Transitivity of the one-step game condition for `Q` across `M`, `N`, `P`. -/
class QuantGameTrans (Q : Type) (M : Type w) (N : Type w') (P : Type w'')
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [FiniteVariable.Quantifier Q P]
    [QuantGameStep Q M N] [QuantGameStep Q N P] [QuantGameStep Q M P] : Prop where
  /-- Relational composition of two winning steps yields a winning step. -/
  step_trans : ∀ {R₁ : M → N → Prop} {R₂ : N → P → Prop} {R₃ : M → P → Prop},
    QuantGameStep.Step (Q := Q) R₁ → QuantGameStep.Step (Q := Q) R₂ →
    (∀ c d e, R₁ c d → R₂ d e → R₃ c e) → QuantGameStep.Step (Q := Q) R₃

/-- Compactness (finite-saturation) of the one-step game condition: an antitone countable chain of
winning steps has a winning step into its intersection. -/
class QuantGameCompact (Q : Type) (M : Type w) (N : Type w')
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [QuantGameStep Q M N] : Prop where
  /-- If `R n` is antitone in `n` and every `R n` admits a winning step, so does `∀ n, R n`. -/
  step_iInf_of_antitone : ∀ {R : ℕ → M → N → Prop},
    (∀ c d, Antitone fun n => R n c d) →
    (∀ n, QuantGameStep.Step (Q := Q) (R n)) →
    QuantGameStep.Step (Q := Q) fun c d => ∀ n, R n c d

/-! ### Generalized `k`-pebble games -/

section GenGame

variable {Q : Type} [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
  [QuantGameStep Q M N]

/-- Duplicator wins the `n`-round generalized `Q`-pebble game with `k` pebbles from `(S, a, b)`:
the placed pebbles define a partial isomorphism, and if a round remains then for every pebble index
`i : Fin k` Duplicator wins one round of `QuantGameStep.Step (Q := Q)` into the `(n - 1)`-round
winning relation. -/
def GenPebbleWins (Q : Type) (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [QuantGameStep Q M N] {k : ℕ} :
    ℕ → Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop
  | 0, S, a, b => PartialIsoOn L S a b
  | n + 1, S, a, b => PartialIsoOn L S a b ∧
      ∀ i, QuantGameStep.Step (Q := Q) fun c d =>
        GenPebbleWins Q L n (insert i S) (Function.update a i c) (Function.update b i d)

theorem genPebbleWins_zero {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    GenPebbleWins Q L 0 S a b ↔ PartialIsoOn L S a b :=
  Iff.rfl

theorem genPebbleWins_succ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    GenPebbleWins Q L (n + 1) S a b ↔ PartialIsoOn L S a b ∧
      ∀ i, QuantGameStep.Step (Q := Q) fun c d =>
        GenPebbleWins Q L n (insert i S) (Function.update a i c) (Function.update b i d) :=
  Iff.rfl

theorem GenPebbleWins.partialIsoOn {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : GenPebbleWins Q L n S a b) : PartialIsoOn L S a b := by
  rcases n with _ | n
  exacts [h, h.1]

/-- Duplicator's winning one-step response to Spoiler's choice of pebble `i`. -/
theorem GenPebbleWins.step {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : GenPebbleWins Q L (n + 1) S a b) (i : Fin k) :
    QuantGameStep.Step (Q := Q) fun c d =>
      GenPebbleWins Q L n (insert i S) (Function.update a i c) (Function.update b i d) :=
  (genPebbleWins_succ.1 h).2 i

/-- Winning a generalized pebble game implies winning every shorter game. -/
theorem GenPebbleWins.mono : ∀ {m n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
    m ≤ n → GenPebbleWins Q L n S a b → GenPebbleWins Q L m S a b
  | 0, _, _, _, _, _, h => genPebbleWins_zero.2 h.partialIsoOn
  | _ + 1, _ + 1, _, _, _, hmn, h => genPebbleWins_succ.2 ⟨h.partialIsoOn,
      fun i => QuantGameStep.step_mono (fun _ _ h' => h'.mono (by omega)) (h.step i)⟩
  | _ + 1, 0, _, _, _, hmn, _ => absurd hmn (by omega)

/-- Lifting placed pebbles keeps the position winning. -/
theorem GenPebbleWins.of_subset : ∀ {n : ℕ} {S T : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
    S ⊆ T → GenPebbleWins Q L n T a b → GenPebbleWins Q L n S a b
  | 0, _, _, _, _, hST, h => genPebbleWins_zero.2 (h.partialIsoOn.mono hST)
  | _ + 1, _, _, _, _, hST, h => genPebbleWins_succ.2 ⟨h.partialIsoOn.mono hST,
      fun i => QuantGameStep.step_mono
        (fun _ _ h' => h'.of_subset (Set.insert_subset_insert hST)) (h.step i)⟩

/-- Winning depends only on the positions of the placed pebbles. -/
theorem genPebbleWins_congr :
    ∀ {n : ℕ} {S : Set (Fin k)} {a a' : Fin k → M} {b b' : Fin k → N},
      Set.EqOn a a' S → Set.EqOn b b' S →
      GenPebbleWins Q L n S a b → GenPebbleWins Q L n S a' b'
  | 0, _, _, _, _, _, ha, hb, h => genPebbleWins_zero.2 (h.partialIsoOn.congr ha hb)
  | _ + 1, _, _, _, _, _, ha, hb, h => genPebbleWins_succ.2 ⟨h.partialIsoOn.congr ha hb,
      fun i => QuantGameStep.step_mono (fun c d h' =>
        genPebbleWins_congr (update_insert ha i c) (update_insert hb i d) h') (h.step i)⟩

private theorem preimage_insert_equiv {k' : ℕ} (σ : Fin k' ≃ Fin k) (i : Fin k')
    (S : Set (Fin k)) : insert i (σ ⁻¹' S) = σ ⁻¹' insert (σ i) S := by
  ext j
  simp only [Set.mem_insert_iff, Set.mem_preimage, σ.injective.eq_iff]

/-- Reindexing pebble names along a bijection preserves winning positions of any generalized
pebble game. -/
theorem genPebbleWins_comp_equiv_iff {k' : ℕ} (σ : Fin k' ≃ Fin k) :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      GenPebbleWins Q L n (σ ⁻¹' S) (a ∘ σ) (b ∘ σ) ↔ GenPebbleWins Q L n S a b
  | 0, _, _, _ => by
    rw [genPebbleWins_zero, genPebbleWins_zero, partialIsoOn_comp_equiv_iff]
  | n + 1, S, a, b => by
    rw [genPebbleWins_succ, genPebbleWins_succ, partialIsoOn_comp_equiv_iff]
    refine and_congr Iff.rfl (σ.forall_congr fun i => ?_)
    have heq : (fun c d => GenPebbleWins Q L n (insert i (σ ⁻¹' S))
        (Function.update (a ∘ σ) i c) (Function.update (b ∘ σ) i d)) =
        (fun c d => GenPebbleWins Q L n (insert (σ i) S)
          (Function.update a (σ i) c) (Function.update b (σ i) d)) := by
      funext c d
      exact propext <| by
        simp only [preimage_insert_equiv, ← Function.update_comp_eq_of_injective _ σ.injective,
          genPebbleWins_comp_equiv_iff σ]
    rw [heq]

theorem GenPebbleWins.refl [QuantGameStep Q M M] :
    ∀ (n : ℕ) (S : Set (Fin k)) (a : Fin k → M), GenPebbleWins Q L n S a a
  | 0, S, a => genPebbleWins_zero.2 (PartialIsoOn.refl S a)
  | n + 1, S, a => genPebbleWins_succ.2 ⟨PartialIsoOn.refl S a,
      fun _ => QuantGameStep.step_of_equiv (Equiv.refl M) fun _ => GenPebbleWins.refl n _ _⟩

theorem GenPebbleWins.symm [QuantGameStep Q N M] [QuantGameSymm Q M N] :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      GenPebbleWins Q L n S a b → GenPebbleWins Q L n S b a
  | 0, _, _, _, h => genPebbleWins_zero.2 h.partialIsoOn.symm
  | _ + 1, _, _, _, h => genPebbleWins_succ.2 ⟨h.partialIsoOn.symm,
      fun i => QuantGameStep.step_mono (fun _ _ h' => h'.symm)
        (QuantGameSymm.step_symm (Q := Q) (h.step i))⟩

theorem GenPebbleWins.trans [FiniteVariable.Quantifier Q P]
    [QuantGameStep Q N P] [QuantGameStep Q M P] [QuantGameTrans Q M N P] :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} {c : Fin k → P},
      GenPebbleWins Q L n S a b → GenPebbleWins Q L n S b c → GenPebbleWins Q L n S a c
  | 0, _, _, _, _, h₁, h₂ => genPebbleWins_zero.2 (h₁.partialIsoOn.trans h₂.partialIsoOn)
  | _ + 1, _, _, _, _, h₁, h₂ => genPebbleWins_succ.2 ⟨h₁.partialIsoOn.trans h₂.partialIsoOn,
      fun i => QuantGameTrans.step_trans (Q := Q) (h₁.step i) (h₂.step i)
        fun _ _ _ h12 h23 => h12.trans h23⟩

/-- A stronger one-step game condition implies winning the weaker finite-round pebble game. -/
theorem GenPebbleWins.of_step_imp {Q' : Type} [FiniteVariable.Quantifier Q' M]
    [FiniteVariable.Quantifier Q' N] [QuantGameStep Q' M N]
    (himp : ∀ {R : M → N → Prop},
      QuantGameStep.Step (Q := Q) R → QuantGameStep.Step (Q := Q') R) :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      GenPebbleWins Q L n S a b → GenPebbleWins Q' L n S a b
  | 0, _, _, _, h => genPebbleWins_zero.2 h.partialIsoOn
  | _ + 1, _, _, _, h => genPebbleWins_succ.2 ⟨h.partialIsoOn,
      fun i => QuantGameStep.step_mono (fun _ _ h' => h'.of_step_imp himp) (himp (h.step i))⟩

/-! ### Back-and-forth invariants and the infinite game -/

/-- A back-and-forth invariant for the generalized `Q`-pebble game: a set of positions, each a
partial isomorphism on its placed pebbles, such that from every position in the set and for every
pebble index `i`, Duplicator has a winning `Q`-step staying inside the set. -/
structure IsGenPebbleBackAndForth (Q : Type) (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [QuantGameStep Q M N] {k : ℕ}
    (I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop) : Prop where
  /-- Every position of the invariant is a partial isomorphism on its placed pebbles. -/
  partialIsoOn : ∀ {S a b}, I S a b → PartialIsoOn L S a b
  /-- For every pebble index, Duplicator has a winning one-step response staying in `I`. -/
  step : ∀ {S a b}, I S a b → ∀ i, QuantGameStep.Step (Q := Q) fun c d =>
    I (insert i S) (Function.update a i c) (Function.update b i d)

/-- Every position of a back-and-forth invariant is won by Duplicator in every finite game. -/
theorem IsGenPebbleBackAndForth.genPebbleWins
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop} (hI : IsGenPebbleBackAndForth Q L I) :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      I S a b → GenPebbleWins Q L n S a b
  | 0, _, _, _, h => genPebbleWins_zero.2 (hI.partialIsoOn h)
  | _ + 1, _, _, _, h => genPebbleWins_succ.2 ⟨hI.partialIsoOn h,
      fun i => QuantGameStep.step_mono (fun _ _ h' => hI.genPebbleWins h') (hI.step h i)⟩

/-- A stronger one-step game condition carries back-and-forth invariants to the weaker game. -/
theorem IsGenPebbleBackAndForth.of_step_imp {Q' : Type} [FiniteVariable.Quantifier Q' M]
    [FiniteVariable.Quantifier Q' N] [QuantGameStep Q' M N]
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop}
    (hI : IsGenPebbleBackAndForth Q L I)
    (himp : ∀ {R : M → N → Prop},
      QuantGameStep.Step (Q := Q) R → QuantGameStep.Step (Q := Q') R) :
    IsGenPebbleBackAndForth Q' L I :=
  ⟨hI.partialIsoOn, fun h i => himp (hI.step h i)⟩

/-- Duplicator wins the infinite generalized `Q`-pebble game from `(S, a, b)`: the position
belongs to a `Q`-pebble back-and-forth invariant. -/
def GenPebbleWinsForever (Q : Type) (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N]
    [QuantGameStep Q M N] {k : ℕ}
    (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop :=
  ∃ I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop,
    IsGenPebbleBackAndForth Q L I ∧ I S a b

/-- Unfolds `GenPebbleWinsForever` into existence of a `Q`-pebble back-and-forth invariant. -/
theorem genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} :
    GenPebbleWinsForever Q L S a b ↔
      ∃ I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop,
        IsGenPebbleBackAndForth Q L I ∧ I S a b :=
  Iff.rfl

/-- Every position of a back-and-forth invariant is won by Duplicator in the infinite game. -/
theorem IsGenPebbleBackAndForth.genPebbleWinsForever
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop} (hI : IsGenPebbleBackAndForth Q L I)
    {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (h : I S a b) :
    GenPebbleWinsForever Q L S a b :=
  ⟨I, hI, h⟩

/-- Winning the infinite game implies winning every finite game. -/
theorem GenPebbleWinsForever.genPebbleWins {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : GenPebbleWinsForever Q L S a b) (n : ℕ) : GenPebbleWins Q L n S a b :=
  let ⟨_, hI, hS⟩ := h
  hI.genPebbleWins hS

/-- A stronger one-step game condition implies winning the weaker infinite pebble game. -/
theorem GenPebbleWinsForever.of_step_imp {Q' : Type} [FiniteVariable.Quantifier Q' M]
    [FiniteVariable.Quantifier Q' N] [QuantGameStep Q' M N]
    {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (h : GenPebbleWinsForever Q L S a b)
    (himp : ∀ {R : M → N → Prop},
      QuantGameStep.Step (Q := Q) R → QuantGameStep.Step (Q := Q') R) :
    GenPebbleWinsForever Q' L S a b :=
  let ⟨_, hI, hS⟩ := h
  (hI.of_step_imp himp).genPebbleWinsForever hS

/-- **Finite saturation of generalized pebble games.** Under `QuantGameCompact Q M N`, Duplicator
wins the infinite `Q`-pebble game from `(S, a, b)` if and only if she wins every finite `n`-round
game. -/
theorem genPebbleWinsForever_iff_forall_genPebbleWins [QuantGameCompact Q M N] {S : Set (Fin k)}
    {a : Fin k → M} {b : Fin k → N} :
    GenPebbleWinsForever Q L S a b ↔ ∀ n, GenPebbleWins Q L n S a b := by
  refine ⟨GenPebbleWinsForever.genPebbleWins,
    fun h => ⟨fun S a b => ∀ n, GenPebbleWins Q L n S a b,
      ⟨fun h => (h 0).partialIsoOn, fun {S a b} h i => ?_⟩, h⟩⟩
  exact QuantGameCompact.step_iInf_of_antitone (Q := Q)
    (fun _ _ _ _ hmn h' => h'.mono hmn) (fun n => (h (n + 1)).step i)

/-- Duplicator wins the infinite generalized pebble game between a structure and an isomorphic
copy, from a position and its image. -/
theorem _root_.FirstOrder.Language.Equiv.genPebbleWinsForever (Q : Type)
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N] [QuantGameStep Q M N]
    (e : M ≃[L] N) (S : Set (Fin k)) (a : Fin k → M) :
    GenPebbleWinsForever Q L S a (e ∘ a) := by
  refine ⟨fun _ a b => b = e ∘ a, ⟨?_, ?_⟩, rfl⟩
  · rintro _ a b rfl
    exact ⟨fun _ _ _ _ => e.injective.eq_iff.symm,
      fun R f _ => by rw [Function.comp_assoc, e.map_rel]⟩
  · rintro _ a b rfl i
    exact QuantGameStep.step_of_equiv e.toEquiv fun c => (Function.comp_update e a i c).symm

/-- Duplicator wins every finite generalized pebble game between a structure and an isomorphic copy,
from a position and its image. -/
theorem _root_.FirstOrder.Language.Equiv.genPebbleWins (Q : Type)
    [FiniteVariable.Quantifier Q M] [FiniteVariable.Quantifier Q N] [QuantGameStep Q M N]
    (e : M ≃[L] N) (n : ℕ) (S : Set (Fin k)) (a : Fin k → M) :
    GenPebbleWins Q L n S a (e ∘ a) :=
  (e.genPebbleWinsForever Q S a).genPebbleWins n

/-! ### Soundness for `GenFormula` -/

/-- **Generalized pebble games, easy direction.** A winning position of the `n`-round `Q`-pebble
game preserves every `GenFormula Q L k` of quantifier rank at most `n` whose free variables are
placed pebbles. -/
theorem GenPebbleWins.realize_iff {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : GenPebbleWins Q L n S a b) {φ : FiniteVariable.GenFormula Q L k}
    (hr : φ.quantifierRank ≤ n) (hS : ↑φ.freeVars ⊆ S) : φ.Realize a ↔ φ.Realize b := by
  induction φ generalizing n S a b with
  | falsum => simp only [FiniteVariable.GenFormula.realize_falsum]
  | equal i j =>
    simp only [FiniteVariable.GenFormula.freeVars_equal, Finset.coe_insert, Finset.coe_singleton,
      Set.insert_subset_iff, Set.singleton_subset_iff] at hS
    simp only [FiniteVariable.GenFormula.realize_equal]
    exact h.partialIsoOn.eq_iff i hS.1 j hS.2
  | rel R' f =>
    simp only [FiniteVariable.GenFormula.realize_rel]
    exact h.partialIsoOn.relMap_iff R' f fun t => hS (by simp)
  | imp φ ψ ihφ ihψ =>
    simp only [FiniteVariable.GenFormula.quantifierRank_imp, max_le_iff] at hr
    simp only [FiniteVariable.GenFormula.freeVars_imp, Finset.coe_union, Set.union_subset_iff] at hS
    simp only [FiniteVariable.GenFormula.realize_imp]
    exact imp_congr (ihφ h hr.1 hS.1) (ihψ h hr.2 hS.2)
  | quant q i φ ih =>
    simp only [FiniteVariable.GenFormula.quantifierRank_quant] at hr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [FiniteVariable.GenFormula.freeVars_quant, Finset.coe_erase, Set.sdiff_subset_iff,
      ← Set.insert_eq] at hS
    rw [FiniteVariable.GenFormula.realize_quant, FiniteVariable.GenFormula.realize_quant]
    exact QuantGameStep.eval_iff_of_step q (h.step i) fun hc => ih hc (by omega) hS

/-- **Infinite generalized pebble games, easy direction.** A winning position of the infinite
`Q`-pebble game preserves every `GenFormula Q L k` whose free variables are placed pebbles. -/
theorem GenPebbleWinsForever.realize_iff {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : GenPebbleWinsForever Q L S a b) {φ : FiniteVariable.GenFormula Q L k}
    (hS : ↑φ.freeVars ⊆ S) : φ.Realize a ↔ φ.Realize b :=
  (h.genPebbleWins _).realize_iff le_rfl hS

end GenGame

end Cslib.Logic.FO
