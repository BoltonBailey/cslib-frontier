/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Changing private register placement before composition

Two machines can implement the same interface using different private wires
and different classical states. `runEq_comp_of_place` lets us compare their
activations before attaching a common backend. It extends the wire permutation
by the identity on the backend and on the wires lent by the caller.

When two machines exchange positions, `innerWires_trans_sumComm` and
`compWires_trans_sumComm` describe the placements of their private registers
after the exchange. Neither changes the order of the caller's loan.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

section Transport

variable {ιJ ιE A B D L : Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

private theorem below_rename (P : QMachine D (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (e : A ≃ B) {β : Type} (p : ProbOracleComp (QPorts (A ⊕ L) LJ J) β) (s : P.State) :
    ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding)
        ((P.below A (Function.Embedding.refl _)).runFrom p s) =
      (P.below B (Function.Embedding.refl _)).runFrom
        (ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl L)).toEmbedding) p) s := by
  symm
  refine (Machine.runFrom_simulate_left (P.below B (Function.Embedding.refl _))
    (P.below A (Function.Embedding.refl _)) _root_.id
    (wireMap (Equiv.sumCongr e (Equiv.refl L)).toEmbedding)
    (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding)
    ?_ p s).trans (id_map _)
  rintro (op | ⟨j, f⟩) t
  · rw [wireMap_inl, Machine.runFrom_query, below_handle_inl, below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, wireMap_inl, Functor.map_map]
    have h : (Equiv.sumCongr e (Equiv.refl L)).toEmbedding.trans (compWires (OP := D)) =
        compWires.trans
          (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding := by
      ext x
      cases x <;> rfl
    exact congrArg (fun g : A ⊕ L ↪ (B ⊕ D) ⊕ L =>
      (fun a : op.action.Reply => (a, t)) <$> ProbOracleComp.query
        (spec := QPorts ((B ⊕ D) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (op.map g))) h
  · rw [wireMap_inr, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      simulate_wireMap_wireMap]
    refine Eq.trans ?_ (id_map _).symm
    congr 2
    ext (d | l)
    · rfl
    · change compWires (OP := D) ((Equiv.sumCongr e (Equiv.refl L)) (f l)) =
        (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)) (compWires (f l))
      cases f l <;> rfl

/-- A state map and a wire permutation respecting open activations remain valid
after closing both machines with the same backend, for every reference system. -/
theorem runEq_comp_of_place [Wires A] [Wires B] [Wires D]
    (X : QMachine A LJ J LE E) (Y : QMachine B LJ J LE E)
    (P : QMachine D (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (e : A ≃ B) (f : X.State → Y.State) (init : Y.init.eval = X.init.eval.map f)
    (step : ∀ q s, (fun x => (x.1, f x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr e (Equiv.refl (LE q))).toEmbedding) ((X.handle q).run s) =
      (Y.handle q).run (f s)) : RunEq (X.comp P) (Y.comp P) := by
  apply runEq_of_place (M := X.comp P) (N := Y.comp P) (Equiv.sumCongr e (Equiv.refl D))
    (Prod.map f _root_.id)
  · simp only [comp, ProbComp.eval_bind, ProbComp.eval_pure, init, PMF.map_bind, PMF.pure_map,
      PMF.bind_map]
    rfl
  · intro q ⟨a, b⟩
    change (fun x => (x.1, f x.2.1, x.2.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D))
        (Equiv.refl (LE q))).toEmbedding) (((X.comp P).handle q).run (a, b)) =
        ((Y.comp P).handle q).run (f a, b)
    rw [comp_handle_run_below, comp_handle_run_below, ProbOracleComp.simulate_map,
      below_rename, ← step, Machine.runFrom_map, Functor.map_map, Functor.map_map]
    rfl

end Transport

variable {D O : Type}

/-- Exchange the register placement of the inner machine. -/
@[simp] theorem innerWires_trans_sumComm {L : Type} :
    (innerWires (Function.Embedding.refl ((D ⊕ O) ⊕ L)) Function.Embedding.inr).trans
      (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding = compWires := by
  ext x
  cases x <;> rfl

/-- Exchange the register placement of the outer machine. -/
@[simp] theorem compWires_trans_sumComm {L : Type} :
    compWires.trans (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding =
      innerWires (Function.Embedding.refl ((O ⊕ D) ⊕ L)) Function.Embedding.inr := by
  ext x
  cases x <;> rfl

section Swap

variable {ιI ιE₁ ιE₂ γ : Type} {LI I : ιI → Type} {LE₁ E₁ : ιE₁ → Type} {LE₂ E₂ : ιE₂ → Type}
  (M₁ : QMachine O LI I LE₁ E₁) (M₂ : QMachine D LI I LE₂ E₂) {a : M₁.State} {b : M₂.State}

/-- Swap step when the outer machine forwards a query `j` whose handler returns a pure reply
without invoking the child machine. -/
theorem swap_forward_pure (j : ιE₁) (f : E₁ j → γ) {v : E₁ j}
    {r₁ : ProbOracleComp (QPorts (D ⊕ LE₁ j) LE₁ E₁) (γ × M₂.State)}
    {r₂ : ProbOracleComp (QPorts (O ⊕ LE₁ j) LE₂ E₂) (γ × M₁.State)}
    (hr₁ : r₁ = (fun r => (f r, b)) <$> ProbOracleComp.query
      (Sum.inr (Sigma.mk j Function.Embedding.inr)))
    (h₁ : (M₁.handle j).run a = pure (v, a)) (hr₂ : r₂ = pure (f v, a)) :
    (fun x : γ × M₂.State × M₁.State => (x.1, Prod.swap x.2)) <$>
      ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl (LE₁ j))).toEmbedding)
        (Equiv.prodAssoc γ M₂.State M₁.State <$>
          (M₁.below D (Function.Embedding.refl _)).runFrom r₁ a) =
    Equiv.prodAssoc γ M₁.State M₂.State <$>
      (M₂.below O (Function.Embedding.refl _)).runFrom r₂ b := by
  rw [hr₁, hr₂, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr, h₁,
    ProbOracleComp.simulate_pure, Machine.runFrom_pure]
  rfl

/-- Swap step when the outer machine forwards a mapped port query `j` to `M₁`, whose handler
factors through `p`, while `M₂` forwards `p'` past `b` into `p`. -/
theorem swap_forward_live {α : Type} (j : ιE₁) (f : E₁ j → γ) (g : α → E₁ j)
    {p : ProbOracleComp (QPorts (O ⊕ LE₁ j) LI I) (α × M₁.State)}
    {p' : ProbOracleComp (QPorts (O ⊕ LE₁ j) LE₂ E₂) (α × M₁.State)}
    {r₁ : ProbOracleComp (QPorts (D ⊕ LE₁ j) LE₁ E₁) (γ × M₂.State)}
    {r₂ : ProbOracleComp (QPorts (O ⊕ LE₁ j) LE₂ E₂) (γ × M₁.State)}
    (hr₁ : r₁ = (fun r => (f r, b)) <$> ProbOracleComp.query
      (Sum.inr (Sigma.mk j Function.Embedding.inr)))
    (h₁ : (M₁.handle j).run a = Prod.map g id <$> p)
    (h₂ : (M₂.below O (Function.Embedding.refl _)).runFrom p' b =
      (fun x => (x, b)) <$> ProbOracleComp.simulate (wireMap compWires) p)
    (hr₂ : r₂ = Prod.map (f ∘ g) id <$> p') :
    (fun x : γ × M₂.State × M₁.State => (x.1, Prod.swap x.2)) <$>
      ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl (LE₁ j))).toEmbedding)
        (Equiv.prodAssoc γ M₂.State M₁.State <$>
          (M₁.below D (Function.Embedding.refl _)).runFrom r₁ a) =
    Equiv.prodAssoc γ M₁.State M₂.State <$>
      (M₂.below O (Function.Embedding.refl _)).runFrom r₂ b := by
  rw [hr₁, hr₂, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr, h₁,
    Machine.runFrom_map, h₂]
  simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, innerWires_trans_sumComm,
    Functor.map_map]
  rfl

/-- Swap step when the outer wrapper relays a child query `k` to the simulator `M₂` whose
handler program `p₂` matches the forwarded simulator queries `p₁` through `M₁`. -/
theorem swap_forward_child (k : ιE₂) (g : E₂ k → γ)
    {p₁ : ProbOracleComp (QPorts (D ⊕ LE₂ k) LE₁ E₁) (E₂ k × M₂.State)}
    {p₂ : ProbOracleComp (QPorts (D ⊕ LE₂ k) LI I) (E₂ k × M₂.State)}
    {r₁ : ProbOracleComp (QPorts (D ⊕ LE₂ k) LE₁ E₁) (γ × M₂.State)}
    (hr₁ : r₁ = Prod.map g id <$> p₁)
    (h₁ : (M₁.below D (Function.Embedding.refl _)).runFrom p₁ a =
      (fun x => (x, a)) <$> ProbOracleComp.simulate (wireMap compWires) p₂)
    (h₂ : (M₂.handle k).run b = p₂) :
    (fun x : γ × M₂.State × M₁.State => (x.1, Prod.swap x.2)) <$>
      ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl (LE₂ k))).toEmbedding)
        (Equiv.prodAssoc γ M₂.State M₁.State <$>
          (M₁.below D (Function.Embedding.refl _)).runFrom r₁ a) =
    Equiv.prodAssoc γ M₁.State M₂.State <$>
      (M₂.below O (Function.Embedding.refl _)).runFrom
        ((fun r => (g r, a)) <$> ProbOracleComp.query
          (Sum.inr (Sigma.mk k Function.Embedding.inr))) b := by
  rw [hr₁, Machine.runFrom_map, h₁, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
    h₂]
  simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, compWires_trans_sumComm,
    Functor.map_map]
  rfl

end Swap

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
