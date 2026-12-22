/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
public import Cslib.Probability.PMF

/-!
# Output probabilities along a history with a finite reference

We evaluate a closed program by summing weighted output scores over measurement histories.
`pathMass_allPlus_eq_expect` identifies the result on a uniform table vector with the
expectation obtained by sampling the table once and running the ordinary closed handler.
`pathMass_read` splits a classical reply into branches without normalizing the branch
vectors. `pathMass_mono` compares two scores pointwise on outputs and tables.
If the score after the continuation is bounded separately for each table,
`pathMass_le_of_le` weights these bounds by the squared norms of the initial table slices.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle Matrix Finset

open scoped ENNReal Kronecker

/-- The register of a closed program on the wires `V`, next to the reference `Ref`. -/
abbrev ClosedDev (V : Type) [Wires V] (Ref : Type) : Type := (Fin (Wires.card V) → Bool) × Ref

section Placed

variable {V : Type} [Wires V]

/-- The unitary `U` on the wires `w`, placed on the register of a closed program and extended by
the identity on the reference, as `closedHandler` applies it. -/
@[expose]
noncomputable def placedGate (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- The projector of the outcome `x` of a measurement of the wires `w`, placed as
`closedHandler` applies it. -/
@[expose]
noncomputable def placedOutcome (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V)
    (x : Fin k → Bool) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  outcomeProjection (fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) x ⊗ₖ
    (1 : Matrix Ref Ref ℂ)

end Placed

section HistMass

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The path functional of a closed program** from the vector `u`, with the score `s` on its
outputs: `∑ h, weight h · s (output h) · ‖(K_h ⊗ 1) u‖²`. For `s` the indicator of `b` and a unit
`u`, it is the probability of the output `b` (`histMass_eq_sum_runWith`). -/
noncomputable def histMass (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h * s (History.output Y h) *
    ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin u‖ ^ 2

theorem histMass_pure (a : α) (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) u s = s a * ‖u‖ ^ 2 := by
  rw [histMass, History.sum_pure, History.output_pure, History.weight_pure, History.kraus_pure,
    one_kronecker_one, one_mul, Matrix.toLpLin_one, LinearMap.id_apply]

theorem histMass_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) u s =
      ∑ i, ((k : ℝ) + 1)⁻¹ * histMass (cont i) u s := by
  rw [histMass, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [histMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_sample, History.weight_sample, History.kraus_sample]
  ring

theorem histMass_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (u : EuclideanSpace ℂ (ClosedDev V Ref))
    (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u s =
      histMass (cont ()) ((placedGate Ref w U).toEuclideanLin u) s := by
  rw [histMass, History.sum_unitary, histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_unitary, History.weight_unitary, History.kraus_unitary,
    toEuclideanLin_mul_kronecker_one, placedGate]

theorem histMass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u s =
      ∑ x, histMass (cont x) ((placedOutcome Ref w x).toEuclideanLin u) s := by
  rw [histMass, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_measure, History.weight_measure, History.kraus_measure,
    toEuclideanLin_mul_kronecker_one, placedOutcome]

theorem histMass_smul (Y : ProbOracleComp (ClosedPorts V) α) (c : ℂ)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass Y (c • u) s = ‖c‖ ^ 2 * histMass Y u s := by
  rw [histMass, histMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, norm_smul, mul_pow]
  ring

theorem histMass_zero (Y : ProbOracleComp (ClosedPorts V) α) (s : α → ℝ) :
    histMass Y (0 : EuclideanSpace ℂ (ClosedDev V Ref)) s = 0 := by
  simp [histMass]

/-- **The path functional is the expected score of the run**, from a unit vector. -/
theorem histMass_eq_sum_runWith [Fintype α] (Y : ProbOracleComp (ClosedPorts V) α)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1) (s : α → ℝ) :
    histMass Y ψ s = ∑ b, s b *
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  classical
  have h1 : ∀ b, ((∑ h : History Y, if History.output Y h = b then
        ENNReal.ofReal (History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2) else 0 :
        ℝ≥0∞)).toReal =
      ∑ h : History Y, if History.output Y h = b then History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2 else 0 := by
    intro b
    rw [ENNReal.toReal_sum fun h _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _))
    · rfl
  simp_rw [map_fst_runWith_closedHandler_pure_apply, h1, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

end HistMass

section PathMass

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The purified path functional** of a family of closed programs, one per table, from a vector
of the purified space and with a score on outputs and tables:
`p(Y, φ, s) = ∑ T, ∑ h, weight h · s (output h) T · ‖(K_h ⊗ 1) φ(·, T)‖²`. -/
@[expose]
noncomputable def pathMass (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) : ℝ :=
  ∑ T, histMass (Y T) (slice φ T) fun a => s a T

theorem pathMass_pure (a : α) (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val))
    (s : α → Table Val → ℝ) :
    pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) φ s =
      ∑ T, s a T * ‖slice φ T‖ ^ 2 := by
  simp only [pathMass, histMass_pure]

theorem pathMass_sample (k : ℕ)
    (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)) φ s =
      ∑ i, ((k : ℝ) + 1)⁻¹ * pathMass (fun T => cont T i) φ s := by
  simp only [pathMass, histMass_sample, Finset.mul_sum]
  exact Finset.sum_comm

section Steps

variable [∀ x, DecidableEq (Val x)]

theorem pathMass_same {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T))
      φ s = pathMass (fun T => cont T ()) ((onDevice (placedGate Ref w U)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_unitary, slice_onDevice]

theorem pathMass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T))
        φ s =
      ∑ x, pathMass (fun T => cont T x)
        ((onDevice (placedOutcome Ref w x)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_measure, slice_onDevice]
  exact Finset.sum_comm

/-- A query applies the controlled gate `Σ_T U(T) ⊗ |T⟩⟨T|`. -/
theorem pathMass_query {k : ℕ} (w : Fin k ↪ V) (U : Table Val → Gate k)
    (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩))
      (cont T)) φ s =
      pathMass (fun T => cont T ())
        ((ctrl fun T => placedGate Ref w (U T)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_unitary, slice_ctrl]

/-- Split a table-dependent classical reply into branches. The projector for reply
`r` retains precisely the slices with `reply T = r`. This identity also holds for
replies outside the image of `reply`, whose projected vectors vanish. -/
theorem pathMass_read {β : Type*} [Fintype β] [DecidableEq β] (reply : Table Val → β)
    (cont : β → Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => cont (reply T) T) φ s =
      ∑ r, pathMass (cont r)
        ((ctrl fun T => if reply T = r then 1 else 0).toEuclideanLin φ) s := by
  simp only [pathMass, slice_ctrl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (reply T)]
  · simp
  · intro r _ hne
    simp [Ne.symm hne, histMass_zero]
  · simp

end Steps

/-- A score depending only on the table is unchanged by any continuation.
Each table contributes its score times the squared norm of its initial slice. -/
theorem pathMass_const (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (c : Table Val → ℝ) :
    pathMass Y φ (fun _ T => c T) = ∑ T, c T * ‖slice φ T‖ ^ 2 := by
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [histMass, ← History.sum_weight_mul_norm_sq (Y T) (slice φ T), Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The expected score is monotone in the score of each output on each table. -/
theorem pathMass_mono (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val))
    {s s' : α → Table Val → ℝ} (hs : ∀ a T, s a T ≤ s' a T) :
    pathMass Y φ s ≤ pathMass Y φ s' :=
  Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs _ T) (History.weight_nonneg (Y T) h)) (sq_nonneg _)

/-- Bound the score of a continuation separately for each table. The input vector need
not be normalized, as when it is one branch of a classical read. -/
theorem pathMass_le_of_le (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val))
    {s : α → Table Val → ℝ} {c : Table Val → ℝ} (hs : ∀ a T, s a T ≤ c T) :
    pathMass Y φ s ≤ ∑ T, c T * ‖slice φ T‖ ^ 2 := by
  rw [← pathMass_const Y]
  exact pathMass_mono Y φ (s' := fun _ T => c T) hs

/-- The value of `pathMass` at the purified state: the mean over tables of the path functional
from `ψ`. If there are no tables, both sides vanish. -/
theorem pathMass_allPlus
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (s : α → Table Val → ℝ) :
    pathMass Y (allPlus ψ) s =
      (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, histMass (Y T) ψ fun a => s a T := by
  simp only [pathMass, slice_allPlus, histMass_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- At the purified state of a unit vector `ψ`, `pathMass`
is the expected score of the runs `Y T` from `ψ` for a uniform table when one exists.
For an empty table space both sides vanish. -/
theorem pathMass_allPlus_eq_expect [Fintype α]
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (hψ : ‖ψ‖ = 1) (s : α → Table Val → ℝ) :
    pathMass Y (allPlus ψ) s = (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, s b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  rw [pathMass_allPlus]
  simp only [histMass_eq_sum_runWith _ ψ hψ]

end PathMass

end Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

open Cslib.Quantum Cslib.Quantum.PurifiedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Matrix Finset

open scoped Kronecker

section Placed

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A placed outcome projector is the outcome projector of the wires read off the register. -/
theorem placedOutcome_eq {k : ℕ} (w : Fin k ↪ V) (x : Fin k → Bool) :
    placedOutcome Ref w x = outcomeProjection
      ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) x := by
  rw [placedOutcome, outcomeProjection_comp_fst]

end Placed

section Functionals

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  {α : Type}

omit [Fintype Ref] in
variable (Ref) in
/-- The Kraus operator of a history, next to the reference: `K_h ⊗ 1`. -/
@[expose] noncomputable def placedKraus (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)

omit [Fintype Ref] in
theorem placedKraus_pure (a : α) :
    placedKraus Ref (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () = 1 := by
  change History.kraus (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () ⊗ₖ
    (1 : Matrix Ref Ref ℂ) = 1
  rw [History.kraus_pure, one_kronecker_one]

theorem placedKraus_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : History (cont ())) :
    placedKraus Ref (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h = placedKraus Ref (cont ()) h * placedGate Ref w U := by
  change History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h ⊗ₖ (1 : Matrix Ref Ref ℂ) =
    History.kraus (cont ()) h ⊗ₖ (1 : Matrix Ref Ref ℂ) * placedGate Ref w U
  rw [History.kraus_unitary, placedGate, ← mul_kronecker_mul, Matrix.mul_one]

theorem placedKraus_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α) (x : Fin k → Bool)
    (h : History (cont x)) :
    placedKraus Ref (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ =
      placedKraus Ref (cont x) h * placedOutcome Ref w x := by
  change History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ ⊗ₖ (1 : Matrix Ref Ref ℂ) =
    History.kraus (cont x) h ⊗ₖ (1 : Matrix Ref Ref ℂ) * placedOutcome Ref w x
  rw [History.kraus_measure, placedOutcome, ← mul_kronecker_mul, Matrix.mul_one]

end Functionals

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout
