/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Machines that intertwine up to a substitution of their imports

Two machines, possibly with different imports and exports, intertwine up to a state map `φ` and a
substitution `τ` of the second machine's imports when each activation of the first, run from
`φ s`, is the activation of the second, run from `s`, with its calls replaced by `τ`. This
generalizes `Machine.runFrom_map_state`, which keeps the imports. The lemmas here lift such an
intertwining from activations to runs and links.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate_left`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate_self`: from activations to runs.
* `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate_of_forward`: state-preserving relays.
* `Cslib.Crypto.Protocols.UC.Machine.link_simulate_left`,
  `Cslib.Crypto.Protocols.UC.Machine.link_simulate`: from activations to links.
* `Cslib.Crypto.Protocols.UC.Machine.simulate_closed`: a program with no imports, substituted, is
  its private sampling.
* `Cslib.Crypto.Protocols.UC.Machine.sample_closeProgram`: lifting a closed program back into the
  empty oracle interface recovers the original program.
* `Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_eq_simulate`: `liftRightProgram` is a
  substitution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιO ιE ιE₁ ιE₂ ιI₁ ιI₂ : Type} {O : ιO → Type} {E : ιE → Type} {E₁ : ιE₁ → Type}
  {E₂ : ιE₂ → Type} {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type} {α : Type}

/-- If translating each call of `O` and running it against `M₁` is running its translation against
`M₂` and then substituting `τ` for `M₂`'s imports, up to the state map `φ`, the same holds for
every program over `O`. -/
theorem runFrom_simulate (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ₁ : (q : ιO) → ProbOracleComp E₁ (O q)) (σ₂ : (q : ιO) → ProbOracleComp E₂ (O q))
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ₁ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom (σ₂ q) s))
    (Y : ProbOracleComp O α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ₁ Y) (φ s) =
      Prod.map _root_.id φ <$>
        ProbOracleComp.simulate τ (M₂.runFrom (ProbOracleComp.simulate σ₂ Y) s) := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, runFrom_bind,
      runFrom_sample, bind_map_left, map_bind, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, runFrom_bind, h,
      bind_map_left, map_bind, ih, Prod.map_fst, Prod.map_snd, id_eq]

/-- `runFrom_simulate` for programs over `M₂`'s own exports. -/
theorem runFrom_simulate_left (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ : (q : ιE₂) → ProbOracleComp E₁ (E₂ q)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E₂ α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ Y) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate M₁ M₂ φ σ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [runFrom_query]; exact h q s) Y s
  rwa [ProbOracleComp.simulate_query_self] at this

/-- `runFrom_simulate` for two machines with the same exports. -/
theorem runFrom_simulate_self (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E α) (s : M₂.State) :
    M₁.runFrom Y (φ s) = Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate_left M₁ M₂ φ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [runFrom_query]; exact h q s) Y s
  rwa [ProbOracleComp.simulate_query_self] at this

/-- Suppose running `σ i` through `M` from state `s` gives the same reply and import
program as `τ i` and leaves `s` unchanged. This also holds for adaptive programs
that use these translations. Only the behavior of `M` at `s` matters. -/
theorem runFrom_simulate_of_forward
    (M : Machine I₁ E₁) (s : M.State)
    (σ : (i : ιO) → ProbOracleComp E₁ (O i)) (τ : (i : ιO) → ProbOracleComp I₁ (O i))
    (h : ∀ i, M.runFrom (σ i) s = (fun x => (x, s)) <$> τ i)
    (p : ProbOracleComp O α) :
    M.runFrom (ProbOracleComp.simulate σ p) s = (fun x => (x, s)) <$>
      ProbOracleComp.simulate τ p := by
  have lift := Machine.runFrom_simulate_left M (Machine.id O) (fun _ => s) σ τ
    (by
      intro i u
      rw [← Machine.runFrom_query, Machine.runFrom_id, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, Functor.map_map]
      exact h i) p PUnit.unit
  rw [Machine.runFrom_id p PUnit.unit, ProbOracleComp.simulate_map, Functor.map_map] at lift
  exact lift

/-- Lift a substitution on both interfaces from individual calls to a linked program. -/
theorem link_simulate_left (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ : (q : ιE₂) → ProbOracleComp E₁ (E₂ q))
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i)) (hinit : M₁.init = φ <$> M₂.init)
    (h : ∀ q s, M₁.runFrom (σ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Z : ProbOracleComp E₂ α) :
    M₁.link (ProbOracleComp.simulate σ Z) = ProbOracleComp.simulate τ (M₂.link Z) := by
  simp only [link, hinit, ProbOracleComp.sample_map, bind_map_left,
    runFrom_simulate_left M₁ M₂ φ σ τ h, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, Functor.map_map]
  rfl

/-- Linking intertwines like running, when the initial states correspond. -/
theorem link_simulate (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i)) (hinit : M₁.init = φ <$> M₂.init)
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Z : ProbOracleComp E α) :
    M₁.link Z = ProbOracleComp.simulate τ (M₂.link Z) := by
  have he := link_simulate_left M₁ M₂ φ (fun q => ProbOracleComp.query q) τ hinit
    (fun q s => (runFrom_query _ _ _).trans (h q s)) Z
  rwa [ProbOracleComp.simulate_query_self] at he

/-- A program with no imports, run in any interface, is its private sampling. -/
theorem simulate_closed {ι' β : Type} {spec' : ι' → Type}
    (h : (q : Empty) → ProbOracleComp spec' (OracleSpec.empty q))
    (p : ProbOracleComp OracleSpec.empty β) :
    ProbOracleComp.simulate h p = ProbOracleComp.sample (closeProgram p) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, closeProgram_bind,
      closeProgram_sample, ProbOracleComp.sample_bind, ih]
  | query_bind q cont ih => exact q.elim

/-- Lifting a closed program back into the empty oracle interface recovers the original program. -/
theorem sample_closeProgram {β : Type} (p : ProbOracleComp OracleSpec.empty β) :
    ProbOracleComp.sample (spec := OracleSpec.empty) (closeProgram p) = p :=
  (simulate_closed ProbOracleComp.query p).symm.trans (ProbOracleComp.simulate_query_self p)

/-- `liftRightProgram` is the substitution sending each call to the right summand. -/
theorem liftRightProgram_eq_simulate {ιL ιR : Type} {R : ιR → Type} {β : Type} (L : ιL → Type)
    (p : ProbOracleComp R β) :
    liftRightProgram L p =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := L ⊕ₒ R) (.inr q)) p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [liftRightProgram_bind, liftRightProgram_sample, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [liftRightProgram_bind, liftRightProgram_query, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ih]

end Cslib.Crypto.Protocols.UC.Machine
