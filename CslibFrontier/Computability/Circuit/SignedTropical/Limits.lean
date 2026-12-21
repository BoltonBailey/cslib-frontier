/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SignedTropical.Defs
public import CslibFrontier.Computability.Circuit.Tropical.Recession
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Recession homogenization and directional-derivative face restriction

Asymptotic reductions for signed-input extended scalar tropical circuits:

1. **Homogenization & `0 · g` elimination:** `homogenizeCircuit` strips affine biases and
   replaces `0 · g` gates with zero leaves without changing any of the seven complexity parameters,
   computing the recession limit `lim_{M → +∞} f(M • x) / M` (`homogenize_recession_tendsto`).
   Any circuit approximating a positively 1-homogeneous target up to raywise sublinear error
   homogenizes to an exact circuit on the domain (`homogenize_eq_target`).
2. **Finite-real directional-derivative face restriction:** `faceRestrictDir` restricts every
   `max`/`min` gate to its active `argmax`/`argmin` branches at base point `u`, yielding the exact
   right directional derivative `lim_{t → 0⁺} (f(u + t • v) - f(u)) / t`
   (`faceRestrictDir_tendsto`) without increasing any complexity parameter.

## Main definitions

* `Cslib.Circuits.SignedTropical.homogenizeLine`,
  `Cslib.Circuits.SignedTropical.homogenizeProgram`,
  `Cslib.Circuits.SignedTropical.homogenizeCircuit`
* `Cslib.Circuits.SignedTropical.argmaxFinset`, `Cslib.Circuits.SignedTropical.argminFinset`
* `Cslib.Circuits.SignedTropical.faceRestrictLine`,
  `Cslib.Circuits.SignedTropical.faceRestrictProgram`,
  `Cslib.Circuits.SignedTropical.faceRestrictDir`

## Main results

* `Cslib.Circuits.SignedTropical.homogenizeCircuit_statsLe`
* `Cslib.Circuits.SignedTropical.homogenize_recession_tendsto`
* `Cslib.Circuits.SignedTropical.homogenize_eq_target`
* `Cslib.Circuits.SignedTropical.tendsto_sup'_rightDeriv`,
  `Cslib.Circuits.SignedTropical.tendsto_inf'_rightDeriv`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_statsLe`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_tendsto`

## Implementation notes

* `argmaxFinset` and `argminFinset` name the active branch sets so `tendsto_sup'_rightDeriv`,
  `tendsto_inf'_rightDeriv`, and `faceRestrictLine` avoid inline `let`-bindings in statements and
  share their nonemptiness witnesses (`argmaxFinset_nonempty`, `argminFinset_nonempty`).
* `tendsto_inf'_rightDeriv` is derived from `tendsto_sup'_rightDeriv` by negation duality rather
  than duplicating the limit proof.
* Program-level wire inductions use `Wire.lastCases` together with `evalWire_castSucc` so the
  input and earlier-gate cases are discharged uniformly.
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset Filter Topology

variable {N g : ℕ}

/-! ### Lemma W1.1(1): Zero-elimination and recession homogenization -/

/-- Homogenize one line: drop affine biases and replace `0 · g` with the zero leaf `⟨0, x⟩ + 0`. -/
@[expose] noncomputable def homogenizeLine (l : Line (signature N) N g) :
    Line (signature N) N g :=
  open Classical in
  match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, w⟩ => if c = 0 then ⟨.affine 0 0, Fin.elim0⟩ else ⟨.scale c hc, w⟩
  | ⟨.add, w⟩ => ⟨.add, w⟩
  | ⟨.max r, w⟩ => ⟨.max r, w⟩
  | ⟨.min r, w⟩ => ⟨.min r, w⟩

/-- Homogenize a program preserving gate count and wire indexing. -/
@[expose] noncomputable def homogenizeProgram :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (homogenizeProgram p).gate (homogenizeLine l)

/-- Homogenize a single-output circuit (`C^∞`). -/
@[expose] noncomputable def homogenizeCircuit (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := C.size
  program := homogenizeProgram C.program
  outputs := C.outputs

private theorem allOps_homogenize {Q₁ Q₂ : Op N → Prop}
    (hstep : ∀ {g} (l : Line (signature N) N g), Q₁ l.op → Q₂ (homogenizeLine l).op)
    {P : Program (signature N) N g} (hP : AllOps Q₁ P) : AllOps Q₂ (homogenizeProgram P) := by
  induction P with
  | empty => trivial
  | gate p l ih => exact ⟨ih hP.1, hstep l hP.2⟩

private theorem allOps_true (P : Program (signature N) N g) : AllOps (fun _ => True) P := by
  induction P with
  | empty => trivial
  | gate _ _ ih => exact ⟨ih, trivial⟩

/-- Homogenizing a program produces a bias-free program. -/
theorem homogenizeProgram_isBiasFree (P : Program (signature N) N g) :
    IsBiasFree (homogenizeProgram P) :=
  allOps_homogenize (fun l _ => by
    classical
    rcases l with ⟨_ | ⟨c, hc⟩ | _ | _ | _, w⟩ <;> simp only [homogenizeLine, Op.IsBiasFree]
    split_ifs <;> simp) (allOps_true P)

theorem homogenizeProgram_isNoZeroScale (P : Program (signature N) N g) :
    IsNoZeroScale (homogenizeProgram P) :=
  allOps_homogenize (fun l _ => by
    classical
    rcases l with ⟨_ | ⟨c, hc⟩ | _ | _ | _, w⟩ <;> simp only [homogenizeLine, Op.IsNoZeroScale]
    split_ifs with h0
    · trivial
    · exact lt_of_le_of_ne hc (Ne.symm h0)) (allOps_true P)

theorem homogenizeProgram_isMonotoneSingleVar (P : Program (signature N) N g)
    (hm : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (homogenizeProgram P) :=
  allOps_homogenize (fun l hl => by
    classical
    rcases l with ⟨_ | ⟨c, hc⟩ | _ | _ | _, w⟩ <;>
      simp only [homogenizeLine, Op.IsMonotoneSingleVar] at hl ⊢
    · exact hl
    · split_ifs <;> simp) hm

private theorem homogenizeProgram_stat {F : ∀ {g}, Program (signature N) N g → ℕ}
    {f : Op N → ℕ} {op : ℕ → ℕ → ℕ}
    (hstep : ∀ {g} (p : Program (signature N) N g) (l : Line (signature N) N g),
      F (p.gate l) = op (F p) (f l.op))
    (h0 : ∀ a b, f (.affine a 0) = f (.affine a b))
    (h1 : ∀ c hc, f (.affine 0 0) = f (.scale c hc))
    (P : Program (signature N) N g) : F (homogenizeProgram P) = F P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rw [homogenizeProgram, hstep, hstep, ih]
    congr 1
    rcases l with ⟨_ | ⟨c, hc⟩ | _ | _ | _, _⟩ <;> simp only [homogenizeLine] <;> try split_ifs
    · exact h0 _ _
    · exact h1 _ _
    · rfl

theorem homogenizeProgram_addGates (P : Program (signature N) N g) :
    addGates (homogenizeProgram P) = addGates P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_maxGates (P : Program (signature N) N g) :
    maxGates (homogenizeProgram P) = maxGates P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_maxWires (P : Program (signature N) N g) :
    maxWires (homogenizeProgram P) = maxWires P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_minGates (P : Program (signature N) N g) :
    minGates (homogenizeProgram P) = minGates P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_minWires (P : Program (signature N) N g) :
    minWires (homogenizeProgram P) = minWires P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_minFanInProd (P : Program (signature N) N g) :
    minFanInProd (homogenizeProgram P) = minFanInProd P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeProgram_maxFanInProd (P : Program (signature N) N g) :
    maxFanInProd (homogenizeProgram P) = maxFanInProd P :=
  homogenizeProgram_stat (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) P

theorem homogenizeCircuit_statsLe (C : Circuit (signature N) N 1) :
    StatsLe (homogenizeCircuit C) C :=
  ⟨(homogenizeProgram_addGates C.program).le, (homogenizeProgram_maxGates C.program).le,
    (homogenizeProgram_maxWires C.program).le, (homogenizeProgram_minGates C.program).le,
    (homogenizeProgram_minWires C.program).le, (homogenizeProgram_minFanInProd C.program).le,
    (homogenizeProgram_maxFanInProd C.program).le⟩

/-- **Lemma W1.1(1) (wire-level recession limit):**
`evalWire P (M • x) w / M → evalWire P^∞ x w`. -/
theorem evalWire_homogenize_tendsto (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun M : ℝ => evalWire P (M • x) w / M) atTop
      (nhds (evalWire (homogenizeProgram P) x w)) := by
  classical
  induction P with
  | empty =>
    cases w with
    | input i =>
      exact tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun M hM => by
        simp [Pi.smul_apply, hM.ne']
    | gate j => exact j.elim0
  | gate p l ih =>
    induction w using Wire.lastCases with
    | last =>
      rcases l with ⟨⟨a, b⟩ | ⟨c, hc⟩ | _ | r | r, ws⟩ <;>
        simp only [homogenizeProgram, homogenizeLine]
      · simpa only [evalWire_gate_last, interpretation, add_zero] using
          (tendsto_const_nhds.add ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)).congr' <|
            (eventually_gt_atTop (0 : ℝ)).mono fun M hM => by
              simp only [Pi.smul_apply, smul_eq_mul, id_eq]
              rw [show ∑ i, a i * (M * x i) = M * ∑ i, a i * x i by sum_ring, add_div,
                mul_div_cancel_left₀ _ hM.ne']
      · split_ifs with h0
        · simp [h0, evalWire_gate_last, interpretation]
        · simpa only [evalWire_gate_last, interpretation, mul_div_assoc] using
            (ih (ws 0)).const_mul c
      · simpa only [evalWire_gate_last, interpretation, add_div] using (ih (ws 0)).add (ih (ws 1))
      · simp only [evalWire_gate_last, interpretation]
        exact (Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ => ih (ws i)).congr' <|
          (eventually_gt_atTop (0 : ℝ)).mono fun M hM =>
            (map_finset_sup' (OrderIso.divRight₀ M hM) Finset.univ_nonempty _).symm
      · simp only [evalWire_gate_last, interpretation]
        exact (Tendsto.finset_inf'_nhds_apply Finset.univ_nonempty fun i _ => ih (ws i)).congr' <|
          (eventually_gt_atTop (0 : ℝ)).mono fun M hM =>
            (map_finset_inf' (OrderIso.divRight₀ M hM) Finset.univ_nonempty _).symm
    | castSucc w =>
      simpa only [homogenizeProgram, evalWire_castSucc] using ih w

/-- **Lemma W1.1(1) (circuit-level recession limit).** -/
theorem homogenize_recession_tendsto (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    Tendsto (fun M : ℝ => evalCircuit C (M • x) / M) atTop
      (nhds (evalCircuit (homogenizeCircuit C) x)) :=
  evalWire_homogenize_tendsto C.program x (C.outputs 0)

/-- Any circuit approximating a positively 1-homogeneous `target` on a domain `D` up to raywise
sublinear error homogenizes to a bias-free, no-zero-scale circuit computing `target` identically
on `D`. -/
theorem homogenize_eq_target {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ}
    (hhom : ∀ x ∈ D, ∀ M : ℝ, 0 < M → target (M • x) = M * target x)
    (happrox : Tropical.ApproxRaywise D (evalCircuit C) target) :
    ∀ x ∈ D, evalCircuit (homogenizeCircuit C) x = target x :=
  happrox.eq_of_tendsto hhom fun x _ => homogenize_recession_tendsto C x

/-! ### Lemma W1.1(2): Finite-real directional-derivative face restriction -/

/-- Indices attaining the maximum of `a` on a finite nonempty type. -/
@[expose] noncomputable def argmaxFinset {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Finset ι :=
  open Classical in
  Finset.univ.filter fun i => a i = Finset.univ.sup' Finset.univ_nonempty a

/-- Indices attaining the minimum of `a` on a finite nonempty type. -/
@[expose] noncomputable def argminFinset {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Finset ι :=
  open Classical in
  Finset.univ.filter fun i => a i = Finset.univ.inf' Finset.univ_nonempty a

theorem argmaxFinset_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    (argmaxFinset a).Nonempty := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩

theorem argminFinset_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    (argminFinset a).Nonempty := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩

/-- Reindex a `Finset` onto `Fin (I.card - 1 + 1)` via `I.equivFin`. -/
private theorem sup'_equivFin {r : ℕ} (I : Finset (Fin (r + 1))) (hI : I.Nonempty)
    (ws : Fin (r + 1) → Wire N g) (f : Wire N g → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (I.card - 1 + 1) =>
        f (ws (I.equivFin.symm ⟨j.val,
          Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val)) =
      I.sup' hI (fun i => f (ws i)) := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun j _ => Finset.le_sup' (fun i => f (ws i)) (I.equivFin.symm _).property)
    (Finset.sup'_le _ _ fun i hi => ?_)
  let k := I.equivFin ⟨i, hi⟩
  exact (by simp [k] : f (ws i) = _).trans_le <| Finset.le_sup' _
    (Finset.mem_univ (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (Nat.sub_add_cancel hI.card_pos).symm⟩ :
      Fin (I.card - 1 + 1)))

private theorem inf'_equivFin {r : ℕ} (I : Finset (Fin (r + 1))) (hI : I.Nonempty)
    (ws : Fin (r + 1) → Wire N g) (f : Wire N g → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (I.card - 1 + 1) =>
        f (ws (I.equivFin.symm ⟨j.val,
          Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val)) =
      I.inf' hI (fun i => f (ws i)) := by
  simpa only [SignedTropical.neg_sup', neg_neg] using
    congrArg Neg.neg (sup'_equivFin I hI ws (fun w => -f w))

/-- Restrict one line to its active `argmax`/`argmin` branches at base point `u`. -/
@[expose] noncomputable def faceRestrictLine (val : Wire N g → ℝ)
    (l : Line (signature N) N g) : Line (signature N) N g :=
  match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, ws⟩
  | ⟨.add, ws⟩ => ⟨.add, ws⟩
  | ⟨.max r, ws⟩ =>
    let a : Fin (r + 1) → ℝ := fun i => val (ws i)
    let I := argmaxFinset a
    ⟨.max (I.card - 1), fun j =>
      ws (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (argmaxFinset_nonempty a).card_pos)⟩).val⟩
  | ⟨.min r, ws⟩ =>
    let a : Fin (r + 1) → ℝ := fun i => val (ws i)
    let I := argminFinset a
    ⟨.min (I.card - 1), fun j =>
      ws (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (argminFinset_nonempty a).card_pos)⟩).val⟩

/-- Program computing the right directional derivative `D f(u; ·)` of a bias-free program `P`. -/
@[expose] noncomputable def faceRestrictProgram (u : Fin N → ℝ) :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (faceRestrictProgram u p).gate (faceRestrictLine (evalWire p u) l)

/-- Circuit computing the right directional derivative `D f_C(u; ·)` on `ℝ^N`. -/
@[expose] noncomputable def faceRestrictDir (C : Circuit (signature N) N 1)
    (u : Fin N → ℝ) : Circuit (signature N) N 1 where
  size := C.size
  program := faceRestrictProgram u C.program
  outputs := C.outputs

private theorem allOps_faceRestrict {Q₁ Q₂ : Op N → Prop} (u : Fin N → ℝ)
    (hstep : ∀ {g} (val : Wire N g → ℝ) (l : Line (signature N) N g),
      Q₁ l.op → Q₂ (faceRestrictLine val l).op)
    {P : Program (signature N) N g} (hP : AllOps Q₁ P) : AllOps Q₂ (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih => exact ⟨ih hP.1, hstep _ l hP.2⟩

theorem faceRestrictProgram_isBiasFree (u : Fin N → ℝ)
    (P : Program (signature N) N g) : IsBiasFree (faceRestrictProgram u P) :=
  allOps_faceRestrict u (fun _ l _ => by
    rcases l with ⟨_ | _ | _ | _ | _, _⟩ <;> trivial) (allOps_true P)

theorem faceRestrictProgram_isNoZeroScale (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsNoZeroScale P) :
    IsNoZeroScale (faceRestrictProgram u P) :=
  allOps_faceRestrict u (fun _ l hl => by rcases l with ⟨_ | _ | _ | _ | _, _⟩ <;> exact hl) h

theorem faceRestrictProgram_isMonotoneSingleVar (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (faceRestrictProgram u P) :=
  allOps_faceRestrict u (fun _ l hl => by rcases l with ⟨_ | _ | _ | _ | _, _⟩ <;> exact hl) h

theorem faceRestrictDir_statsLe (C : Circuit (signature N) N 1) (u : Fin N → ℝ) :
    StatsLe (faceRestrictDir C u) C := by
  have hle {F : ∀ {g}, Program (signature N) N g → ℕ} {f : Op N → ℕ} {op : ℕ → ℕ → ℕ}
      (hop : ∀ a b c d, a ≤ b → c ≤ d → op a c ≤ op b d)
      (hstep : ∀ {g} (p : Program (signature N) N g) (l : Line (signature N) N g),
        F (p.gate l) = op (F p) (f l.op))
      (hf : ∀ {g} (val : Wire N g → ℝ) (l : Line (signature N) N g),
        f (faceRestrictLine val l).op ≤ f l.op)
      {g} (P : Program (signature N) N g) : F (faceRestrictProgram u P) ≤ F P := by
    induction P with
    | empty => exact le_rfl
    | gate p l ih =>
      exact (hstep _ _).trans_le <| (hop _ _ _ _ ih (hf _ l)).trans_eq (hstep _ _).symm
  have hcard {r : ℕ} (I : Finset (Fin (r + 1))) : I.card - 1 ≤ r :=
    Nat.sub_le_of_le_add ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine hle ?_ (fun _ _ => rfl) (fun _ l => ?_) C.program
    · first | exact fun _ _ _ _ => Nat.add_le_add | exact fun _ _ _ _ => Nat.mul_le_mul
    · rcases l with ⟨_ | _ | _ | _ | _, _⟩ <;> simp [faceRestrictLine, hcard]

/-- Right directional derivative of a finite nonempty `sup'` of functions admitting finite
right directional derivatives at `0`. -/
theorem tendsto_sup'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    Tendsto (fun t : ℝ =>
        (Finset.univ.sup' Finset.univ_nonempty (fun i => f i t) -
          Finset.univ.sup' Finset.univ_nonempty a) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((argmaxFinset a).sup' (argmaxFinset_nonempty a) d)) := by
  classical
  set μ := Finset.univ.sup' Finset.univ_nonempty a
  set I := argmaxFinset a
  obtain ⟨i₀, hi₀⟩ := argmaxFinset_nonempty a
  have hcont (i : ι) : Tendsto (f i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a i)) := by
    simpa using ((tendsto_const_nhds (x := a i)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (hf i))).congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by
        rw [id_eq, mul_div_cancel₀ _ ht.ne', add_sub_cancel]
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j ∉ I, f j t < f i₀ t :=
    eventually_all.mpr fun j => if hj : j ∈ I then .of_forall fun _ h => absurd hj h else
      ((hcont j).eventually_lt (hcont i₀) ((Finset.mem_filter.mp hi₀).2 ▸ lt_of_le_of_ne
        (Finset.le_sup' a (Finset.mem_univ j)) fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).mono fun _ ht _ => ht
  refine (Tendsto.finset_sup'_nhds_apply ⟨i₀, hi₀⟩ fun i _ => hf i).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hall] with t (ht : 0 < t) hlt
  rw [le_antisymm
    (Finset.sup'_le _ _ fun j _ => if hj : j ∈ I then Finset.le_sup' (fun i => f i t) hj
      else (hlt j hj).le.trans (Finset.le_sup' (fun i => f i t) hi₀))
    (Finset.sup'_le _ _ fun i _ => Finset.le_sup' (fun j => f j t) (Finset.mem_univ i))]
  refine (Finset.sup'_congr ⟨i₀, hi₀⟩ rfl fun i hi => ?_).trans
    (map_finset_sup' ((OrderIso.subRight μ).trans (OrderIso.divRight₀ t ht)) ⟨i₀, hi₀⟩ _).symm
  rw [show a i = μ from (Finset.mem_filter.mp hi).2]
  rfl

/-- Right directional derivative of a finite nonempty `inf'` of functions admitting finite
right directional derivatives at `0`, derived from `tendsto_sup'_rightDeriv` by negation. -/
theorem tendsto_inf'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    Tendsto (fun t : ℝ =>
        (Finset.univ.inf' Finset.univ_nonempty (fun i => f i t) -
          Finset.univ.inf' Finset.univ_nonempty a) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((argminFinset a).inf' (argminFinset_nonempty a) d)) := by
  classical
  have hset : argmaxFinset (fun i => -a i) = argminFinset a := by
    ext i
    simp [argmaxFinset, argminFinset, ← SignedTropical.neg_inf']
  have hsup := (tendsto_sup'_rightDeriv (f := fun i t => -f i t) (a := fun i => -a i)
    (d := fun i => -d i) fun i => (hf i).neg.congr fun t => by ring).neg
  rw [SignedTropical.neg_sup', Finset.inf'_congr _ hset fun i _ => neg_neg (d i)] at hsup
  exact hsup.congr fun t => by
    simp only [← SignedTropical.neg_inf']
    ring

/-- **Lemma W1.1(2) (wire-level finite-real directional derivative):** holds for every program
(note additive biases cancel in `(f(u + t • v) - f(u)) / t`). -/
theorem evalWire_faceRestrict_tendsto (P : Program (signature N) N g)
    (u v : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun t : ℝ => (evalWire P (u + t • v) w - evalWire P u w) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalWire (faceRestrictProgram u P) v w)) := by
  classical
  induction P with
  | empty =>
    cases w with
    | input i =>
      exact tendsto_const_nhds.congr' <|
        Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by
          simp [Pi.add_apply, Pi.smul_apply, ht.ne']
    | gate j => exact j.elim0
  | gate p l ih =>
    induction w using Wire.lastCases with
    | last =>
      rcases l with ⟨⟨a, b⟩ | ⟨c, hc⟩ | _ | r | r, ws⟩ <;>
        simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation]
      · exact tendsto_const_nhds.congr' <|
          Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]
            rw [show (∑ i : Fin N, a i * (u i + t * v i)) + b - ((∑ i : Fin N, a i * u i) + b) =
              t * ∑ i : Fin N, a i * v i by sum_ring, mul_div_cancel_left₀ _ ht.ne']
      · exact ((ih (ws 0)).const_mul c).congr fun t => by ring
      · exact ((ih (ws 0)).add (ih (ws 1))).congr fun t => by ring
      · exact (sup'_equivFin ..).symm ▸ tendsto_sup'_rightDeriv fun i => ih (ws i)
      · exact (inf'_equivFin ..).symm ▸ tendsto_inf'_rightDeriv fun i => ih (ws i)
    | castSucc w =>
      simpa only [faceRestrictProgram, evalWire_castSucc] using ih w

/-- **Lemma W1.1(2) (circuit-level directional derivative).** -/
theorem faceRestrictDir_tendsto (C : Circuit (signature N) N 1) (u v : Fin N → ℝ) :
    Tendsto (fun t : ℝ => (evalCircuit C (u + t • v) - evalCircuit C u) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalCircuit (faceRestrictDir C u) v)) :=
  evalWire_faceRestrict_tendsto C.program u v (C.outputs 0)

end Cslib.Circuits.SignedTropical
