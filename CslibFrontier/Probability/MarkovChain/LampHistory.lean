/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.LampChain
public import CslibFrontier.Probability.MarkovChain.PathLaw
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PMFSwap

/-!
# The lazy physical walk as a schedule of moves

A step of the lazy physical walk of [OpenAI2026HamiltonianPermanent, proof of Theorem 5.1] draws
a *move* independently of the state, from the law `Cslib.Probability.MarkovChain.Lamp.moveLaw`
(a hold with probability `1/2`, otherwise a uniform triple), and then applies it
(`Cslib.Probability.MarkovChain.Lamp.applyMove`): a hold, a move of one cell by `P`, or the
addition of the hash to one lamp (`Cslib.Probability.MarkovChain.Lamp.lazy_physWalk_eq`).

For any initial cell law and a fixed time horizon,
`Cslib.Probability.MarkovChain.Lamp.zLaw_lazy_pow` identifies the displacement law with the
following experiment. Draw the move schedule, count each cell's moves with
`Cslib.Probability.MarkovChain.Lamp.nMoves`, and sample independent histories of these lengths
from `Cslib.Probability.MarkovChain.cellLaw`. The displacement is
`Cslib.Probability.MarkovChain.Lamp.zOf` applied to the schedule and the histories.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.MarkovChain

variable {V : Type*} (T : ℕ)

/-- The index `min n T` of `Fin (T + 1)`. -/
@[expose] def idx (n : ℕ) : Fin (T + 1) := ⟨min n T, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- A path of length `n + 1` inside the horizon `T`: entries beyond `n` repeat the first. -/
@[expose] def embedPath {n : ℕ} (y : Fin (n + 1) → V) : Fin (T + 1) → V :=
  fun k => if h : k.val ≤ n then y ⟨k.val, Nat.lt_succ_of_le h⟩ else y 0

/-- The law of a cell's history after `n` moves, inside the horizon `T`. -/
@[expose] noncomputable def cellLaw (π : PMF V) (P : V → PMF V) (n : ℕ) : PMF (Fin (T + 1) → V) :=
  (pathLaw π P n).map (embedPath T)

private theorem embedPath_idx {n : ℕ} (hn : n ≤ T) (y : Fin (n + 1) → V) :
    embedPath T y (idx T n) = y (Fin.last n) := by
  simp [embedPath, idx, min_eq_left hn, Fin.last]

private theorem embedPath_snoc {n : ℕ} (hn : n + 1 ≤ T) (y : Fin (n + 1) → V) (v : V) :
    embedPath T (Fin.snoc y v : Fin (n + 2) → V) =
      Function.update (embedPath T y) (idx T (n + 1)) v := by
  funext k
  by_cases hk : k = idx T (n + 1)
  · subst hk
    simp only [Function.update_self, embedPath, idx, min_eq_left hn]
    rw [dite_eq_left le_rfl]
    have : (⟨n + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [this, Fin.snoc_last]
  · rw [Function.update_of_ne hk]
    have hk' : k.val ≠ n + 1 := fun h => hk (Fin.ext (by simp [idx, min_eq_left hn, h]))
    simp only [embedPath]
    by_cases hkn : k.val ≤ n
    · rw [dite_eq_left (by omega), dite_eq_left hkn]
      have : (⟨k.val, by omega⟩ : Fin (n + 2)) =
          (⟨k.val, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    · rw [dite_eq_right (by omega), dite_eq_right hkn]
      have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]

private theorem cellLaw_zero (π : PMF V) (P : V → PMF V) :
    cellLaw T π P 0 = π.map (fun v _ => v) := by
  change ((π.map fun v (_ : Fin 1) => v).map (embedPath T)) = _
  rw [PMF.map_comp]
  congr 1
  funext v k
  simp [embedPath]

/-- **One move of a cell**: the history after `n + 1` moves is the history after `n` moves with
entry `n + 1` drawn by `P` from entry `n`. -/
theorem cellLaw_succ (π : PMF V) (P : V → PMF V) {n : ℕ} (hn : n + 1 ≤ T) :
    cellLaw T π P (n + 1) = (cellLaw T π P n).bind fun H =>
      (P (H (idx T n))).map fun v => Function.update H (idx T (n + 1)) v := by
  rw [cellLaw, pathLaw_succ, PMF.map_bind, cellLaw, PMF.bind_map]
  congr 1
  funext y
  simp only [Function.comp_apply, PMF.map_comp, embedPath_idx T (Nat.le_of_succ_le hn)]
  congr 1
  funext v
  exact embedPath_snoc T hn y v

end Cslib.Probability.MarkovChain

namespace Cslib.Probability.MarkovChain.Lamp

variable {V A : Type} [AddCommGroup A] {r m : ℕ}

/-- The law of a move of the lazy walk: a hold (`none`) with probability `1/2`, otherwise a
uniform triple. -/
@[expose] noncomputable def moveLaw (r m : ℕ) [NeZero r] [NeZero m] :
    PMF (Option (Move r m)) :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    if b then (PMF.uniformOfFintype (Move r m)).map some else PMF.pure none

/-- Applying a move: hold, add the hash to lamp `j` (if `k = 0`), or move cell `i` by `P`. -/
@[expose] noncomputable def applyMove (P : V → PMF V) (hash : (Fin r → V) → A) :
    Option (Move r m) → (Fin r → V) × (Fin m → A) →
      PMF ((Fin r → V) × (Fin m → A))
  | none, p => PMF.pure p
  | some t, (u, s) => if t.kind.val = 0 then PMF.pure (u, s + Pi.single t.lamp (hash u))
      else (P (u t.cell)).map fun v => (Function.update u t.cell v, s)

/-- **The lazy physical walk draws a move and applies it.** -/
theorem lazy_physWalk_eq [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A)
    (p : (Fin r → V) × (Fin m → A)) :
    (physWalk P hash).lazy p = (moveLaw r m).bind fun x => applyMove P hash x p := by
  obtain ⟨u, s⟩ := p
  have hstep : (physWalk P hash) (u, s) =
      (PMF.uniformOfFintype (Move r m)).bind fun t =>
        applyMove P hash (some t) (u, s) := by
    change (physStep P hash u).map (shift s) = _
    rw [physStep, PMF.map_bind]
    congr 1
    funext t
    simp only [applyMove]
    split_ifs
    · simp [PMF.pure_map, shift]
    · rw [PMF.map_comp]
      congr 1
      funext v
      simp [shift]
  ext q
  rw [MarkovChain.lazy_apply_eq, moveLaw, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
    Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ite_true,
    Bool.false_eq_true, ite_false, PMF.pure_bind, PMF.bind_map, Function.comp_def, hstep]
  rfl

/-- The cell moved by a move, if any. -/
@[expose] def moveOf : Option (Move r m) → Option (Fin r)
  | some t => if t.kind.val = 0 then none else some t.cell
  | none => none

/-- The increment of the lamps by a move from the reservoir `u`. -/
@[expose] def lampInc (hash : (Fin r → V) → A) :
    Option (Move r m) → (Fin r → V) → Fin m → A
  | some t, u => if t.kind.val = 0 then Pi.single t.lamp (hash u) else 0
  | none, _ => 0

/-! ### The walk with histories -/

section History

variable (T : ℕ)

/-- The states of the walk with histories: move counts, cell histories in the horizon `T`, and
the translation of the lamps. -/
private structure HState (V A : Type) (r m T : ℕ) where
  /-- Number of moves taken by each cell. -/
  counts : Fin r → ℕ
  /-- The cell paths through the fixed horizon. -/
  histories : Fin r → Fin (T + 1) → V
  /-- Accumulated lamp displacement. -/
  lamps : Fin m → A

/-- The current reservoir of a state with histories. -/
private def cur (n : Fin r → ℕ) (H : Fin r → Fin (T + 1) → V) : Fin r → V :=
  fun c => H c (idx T (n c))

/-- Applying a move to a state with histories: a cell move writes the next entry of the cell's
history and counts it. -/
private noncomputable def histMove (P : V → PMF V) (hash : (Fin r → V) → A) :
    Option (Move r m) → HState V A r m T → PMF (HState V A r m T)
  | x, st =>
    match moveOf x with
    | none => PMF.pure { st with lamps := st.lamps + lampInc hash x (cur T st.counts st.histories) }
    | some i => (P (st.histories i (idx T (st.counts i)))).map fun v =>
        { st with counts := Function.update st.counts i (st.counts i + 1)
                  histories := Function.update st.histories i
                    (Function.update (st.histories i) (idx T (st.counts i + 1)) v) }

/-- Forgetting the histories. -/
private def project (st : HState V A r m T) : (Fin r → V) × (Fin m → A) :=
  (cur T st.counts st.histories, st.lamps)

private theorem cur_update (n : Fin r → ℕ) (H : Fin r → Fin (T + 1) → V) (i : Fin r) (v : V) :
    cur T (Function.update n i (n i + 1))
      (Function.update H i (Function.update (H i) (idx T (n i + 1)) v)) =
      Function.update (cur T n H) i v := by
  funext c
  by_cases hc : c = i
  · subst hc; simp [cur]
  · simp [cur, hc]

/-- **Forgetting the histories after a move** is applying the move. -/
private theorem map_project_histMove (P : V → PMF V) (hash : (Fin r → V) → A)
    (x : Option (Move r m)) (st : HState V A r m T) :
    (histMove T P hash x st).map (project T) = applyMove P hash x (project T st) := by
  obtain ⟨n, H, z⟩ := st
  cases x with
  | none => simp [histMove, moveOf, lampInc, applyMove, PMF.pure_map, project]
  | some t =>
    simp only [histMove, applyMove, moveOf, lampInc, project]
    split_ifs
    · simp [PMF.pure_map, project]
    · rw [PMF.map_comp]
      congr 1
      funext v
      simp only [Function.comp_apply, project]
      rw [cur_update]

/-- The walk with histories for `t` steps. -/
private noncomputable def histWalk [NeZero r] [NeZero m] (P : V → PMF V)
    (hash : (Fin r → V) → A) : ℕ → HState V A r m T → PMF (HState V A r m T)
  | 0, st => PMF.pure st
  | t + 1, st => (histWalk P hash t st).bind fun st' =>
      (moveLaw r m).bind fun x => histMove T P hash x st'

/-- **Forgetting the histories along the walk** gives the lazy physical walk. -/
private theorem map_project_histWalk [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A)
    (t : ℕ) (st : HState V A r m T) :
    (histWalk T P hash t st).map (project T) = ((physWalk P hash).lazy ^ t) (project T st) := by
  induction t with
  | zero => simp [histWalk, PMF.pure_map]
  | succ t ih =>
    rw [histWalk, PMF.map_bind, MarkovChain.pow_succ_apply, ← ih, PMF.bind_map]
    congr 1
    funext st'
    simp only [Function.comp_apply, PMF.map_bind, map_project_histMove,
      lazy_physWalk_eq]

/-! ### Drawing the schedule first -/

/-- The deterministic schedule `ω` of moves, applied in order. -/
private noncomputable def detWalk (P : V → PMF V) (hash : (Fin r → V) → A) :
    (t : ℕ) → (Fin t → Option (Move r m)) → HState V A r m T →
      PMF (HState V A r m T)
  | 0, _, st => PMF.pure st
  | t + 1, ω, st => (detWalk P hash t (Fin.init ω) st).bind (histMove T P hash (ω (Fin.last t)))

/-- **The schedule can be drawn first**: the walk with histories is a schedule of independent moves
applied in order. -/
private theorem histWalk_eq [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A) (t : ℕ)
    (st : HState V A r m T) :
    histWalk T P hash t st =
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω => detWalk T P hash t ω st := by
  induction t with
  | zero =>
    have : (PMF.pi fun _ : Fin 0 => moveLaw r m) = PMF.pure Fin.elim0 := by
      ext ω
      simp [PMF.pi_apply, PMF.pure_apply, Subsingleton.elim ω Fin.elim0]
    rw [this, PMF.pure_bind]
    rfl
  | succ t ih =>
    rw [histWalk, ih, PMF.pi_fin_succ_last_dep (fun _ => moveLaw r m)]
    pmf_swap with ω x
    simp only [detWalk, Fin.init_snoc, Fin.snoc_last]

/-! ### Counting moves -/

/-- The number of moves of cell `c` among the first `k` moves of the schedule `ω`. -/
@[expose] def nMovesBefore {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r)
    (k : ℕ) : ℕ :=
  ∑ τ : Fin t, if τ.val < k ∧ moveOf (ω τ) = some c then 1 else 0

/-- The number of moves of cell `c` in the schedule `ω`. -/
@[expose] def nMoves {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r) : ℕ :=
  nMovesBefore ω c t

/-- The cell move count is monotone in the length of the schedule prefix. -/
theorem nMovesBefore_mono {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r) {a b : ℕ}
    (hab : a ≤ b) : nMovesBefore ω c a ≤ nMovesBefore ω c b :=
  sum_le_sum fun σ _ => by
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd ⟨by omega, h1.2⟩ h2 | simp

/-- Every step moves at most one cell, so the total number of cell moves is at most `t`. -/
theorem sum_nMoves_le {t : ℕ} (ω : Fin t → Option (Move r m)) :
    ∑ c, nMoves ω c ≤ t := by
  classical
  calc ∑ c, nMoves ω c =
      ∑ τ : Fin t, ∑ c, (if τ.val < t ∧ moveOf (ω τ) = some c then 1 else 0) := by
        simp only [nMoves, nMovesBefore]
        exact sum_comm
    _ ≤ ∑ _τ : Fin t, 1 := sum_le_sum fun τ _ => by
        rcases h : moveOf (ω τ) with _ | c0
        · simp
        · rw [sum_eq_single c0]
          · split_ifs <;> simp
          · intro c _ hc
            rw [ite_eq_right]
            rintro ⟨-, h'⟩
            exact hc (Option.some_injective _ h').symm
          · simp
    _ = t := by simp

/-- The translation of the lamps by the schedule `ω`, read from the histories `H`. -/
@[expose] def zOf (hash : (Fin r → V) → A) {t : ℕ} (ω : Fin t → Option (Move r m))
    (H : Fin r → Fin (T + 1) → V) : Fin m → A :=
  ∑ τ : Fin t, lampInc hash (ω τ) fun c => H c (idx T (nMovesBefore ω c τ))

/-- An individual cell moves at most once per step. -/
theorem nMoves_le {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r) :
    nMoves ω c ≤ t :=
  (single_le_sum (f := nMoves ω) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans
    (sum_nMoves_le ω)

private theorem nMovesBefore_init {t : ℕ} (ω : Fin (t + 1) → Option (Move r m))
    (c : Fin r) {k : ℕ} (hk : k ≤ t) : nMovesBefore ω c k = nMovesBefore (Fin.init ω) c k := by
  rw [nMovesBefore, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [ite_eq_right (fun h => absurd h.1 (by omega)), add_zero]
  rfl

private theorem nMoves_succ {t : ℕ} (ω : Fin (t + 1) → Option (Move r m)) (c : Fin r) :
    nMoves ω c = nMoves (Fin.init ω) c + if moveOf (ω (Fin.last t)) = some c then 1 else 0 := by
  rw [nMoves, nMovesBefore, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_add_one, true_and]
  congr 1
  rw [nMoves, nMovesBefore]
  refine sum_congr rfl fun τ _ => ?_
  have hτ : τ.val < t + 1 := Nat.lt_succ_of_lt τ.isLt
  simp only [hτ, τ.isLt, true_and]
  rfl

private theorem zOf_succ (hash : (Fin r → V) → A) {t : ℕ}
    (ω : Fin (t + 1) → Option (Move r m)) (H : Fin r → Fin (T + 1) → V) :
    zOf T hash ω H = zOf T hash (Fin.init ω) H +
      lampInc hash (ω (Fin.last t)) fun c => H c (idx T (nMoves (Fin.init ω) c)) := by
  rw [zOf, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun τ _ => ?_
    simp only [Fin.val_castSucc]
    congr 1
    funext c
    rw [nMovesBefore_init ω c (Nat.le_of_lt τ.isLt)]
  · simp only [Fin.val_last]
    congr 1
    funext c
    rw [nMovesBefore_init ω c le_rfl]
    rfl

private theorem idx_injOn {a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) (h : idx T a = idx T b) : a = b := by
  have := congrArg Fin.val h
  simpa [idx, min_eq_left ha, min_eq_left hb] using this

/-- Writing entry `nMoves ω i + 1` of a history does not change the translation. -/
private theorem zOf_update (hash : (Fin r → V) → A) {t : ℕ}
    (ω : Fin t → Option (Move r m)) (H : Fin r → Fin (T + 1) → V) (i : Fin r)
    (hT : nMoves ω i + 1 ≤ T) (v : V) :
    zOf T hash ω (Function.update H i (Function.update (H i) (idx T (nMoves ω i + 1)) v)) =
      zOf T hash ω H := by
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  funext c
  by_cases hc : c = i
  · subst hc
    rw [Function.update_self, Function.update_of_ne]
    intro h
    have hle : nMovesBefore ω c τ ≤ nMoves ω c := nMovesBefore_mono ω c τ.isLt.le
    have := idx_injOn T (by omega) hT h
    omega
  · rw [Function.update_of_ne hc]

/-! ### Independent histories along a fixed schedule -/

/-- Independent cells with initial law `π`, constant histories, zero counts and zero
displacement. -/
private noncomputable def startLaw [Finite V] (π : PMF V) : PMF (HState V A r m T) :=
  (PMF.pi fun _ : Fin r => π).map fun u => ⟨0, fun c _ => u c, 0⟩

/-- **Along a fixed schedule of at most `T` moves, the cell paths are independent.**
Each path starts from `π` and has length given by its move count. Reading the paths yields
the displacement. -/
private theorem startLaw_bind_detWalk [Finite V] (π : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {t : ℕ} (ω : Fin t → Option (Move r m)) (ht : t ≤ T) :
    (startLaw T π).bind (detWalk T P hash t ω) =
      (PMF.pi fun c => cellLaw T π P (nMoves ω c)).map
        fun H => ⟨nMoves ω, H, zOf T hash ω H⟩ := by
  classical
  induction t with
  | zero =>
    have hn : nMoves ω = 0 := by funext c; simp [nMoves, nMovesBefore]
    have hz : ∀ H : Fin r → Fin (T + 1) → V, zOf T hash ω H = 0 := fun H => by simp [zOf]
    change (startLaw T π).bind PMF.pure = _
    simp only [PMF.bind_pure, hn, Pi.zero_apply, cellLaw_zero, hz, Cslib.Probability.PMF.pi_map,
      PMF.map_comp, startLaw]
    rfl
  | succ t ih =>
    change (startLaw T π).bind (fun st =>
      (detWalk T P hash t (Fin.init ω) st).bind (histMove T P hash (ω (Fin.last t)))) = _
    rw [← PMF.bind_bind, ih (Fin.init ω) (Nat.le_of_succ_le ht), PMF.bind_map]
    cases hx : moveOf (ω (Fin.last t)) with
    | none =>
      have hn : nMoves ω = nMoves (Fin.init ω) := by funext c; simp [nMoves_succ ω c, hx]
      simp only [Function.comp_def, histMove, hx]
      rw [← PMF.bind_pure_comp, hn]
      congr 1
      funext H
      simp only [Function.comp_apply, zOf_succ T hash ω]
      rfl
    | some i =>
      have hn : nMoves ω = Function.update (nMoves (Fin.init ω)) i (nMoves (Fin.init ω) i + 1) := by
        funext c
        rw [nMoves_succ]
        by_cases hc : c = i <;> simp [hx, hc, Ne.symm]
      have hTi : nMoves (Fin.init ω) i + 1 ≤ T := Nat.succ_le_succ (nMoves_le _ i) |>.trans ht
      have hInc (u : Fin r → V) : lampInc hash (ω (Fin.last t)) u = 0 := by
        cases he : ω (Fin.last t) with
        | none => simp [lampInc]
        | some tr =>
          by_cases hk : tr.kind.val = 0
          · simp [he, moveOf, hk] at hx
          · simp [lampInc, hk]
      change _ = (PMF.pi (cellLaw T π P ∘ nMoves ω)).map _
      rw [hn, Function.comp_update, cellLaw_succ T π P hTi]
      erw [← Cslib.Probability.PMF.pi_bind_update_coord (cellLaw T π P ∘ nMoves (Fin.init ω)) i]
      rw [PMF.map_bind]
      congr 1
      funext H
      simp only [Function.comp_apply, histMove, hx, PMF.map_comp]
      congr 1
      funext v
      simp only [Function.comp_apply, zOf_succ T hash ω, hInc, add_zero,
        zOf_update T hash (Fin.init ω) H i hTi v]

/-- **The translation of the lamps by the lazy walk** uses a schedule drawn from independent copies
of `moveLaw`, followed by independent cell histories started from `π`, read by `zOf`. -/
theorem zLaw_lazy_pow [Finite V] [NeZero r] [NeZero m] (π : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {t : ℕ} (ht : t ≤ T) :
    zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P hash).lazy ^ t) =
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω =>
        (PMF.pi fun c => cellLaw T π P (nMoves ω c)).map fun H => zOf T hash ω H := by
  have hstart : ∀ u : Fin r → V,
      project T (⟨0, fun c _ => u c, 0⟩ : HState V A r m T) = (u, 0) := fun u => rfl
  have h1 : zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P hash).lazy ^ t) =
      ((startLaw (A := A) (r := r) (m := m) T π).bind (histWalk T P hash t)).map
        (fun st => (project T st).2) := by
    rw [zLaw, startLaw]
    pmf_swap with u
    rw [← hstart u, ← map_project_histWalk]
    pmf_swap
  rw [h1, show histWalk T P hash t = fun st =>
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω => detWalk T P hash t ω st from
    funext fun st => histWalk_eq T P hash t st]
  pmf_swap with ω
  rw [← PMF.bind_bind, startLaw_bind_detWalk T π P hash ω ht]
  pmf_swap

end History

end Cslib.Probability.MarkovChain.Lamp
