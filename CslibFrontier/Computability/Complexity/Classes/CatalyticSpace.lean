/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView

/-!
# Deterministic catalytic space (`CSPACE`, `CL`)

Formalizes deterministic catalytic Turing machines directly on
`Turing.MultiTapeTM (k + 1) Bool State` ([BuhrmanCleveKouckyLoffSpeelman2014];
[KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–4):

- Tapes `0, …, k - 1` (`Fin.castSucc`) are **clean** work tapes initialized to blank (`none`),
  with head positions confined to the symmetric window `[-s, s]`
  (`Cslib.Complexity.CatalyticStep.CleanInWindow`), so the machine visits at most
  `k * (2 * s + 1)` clean cells (`O(s)` clean space).
- Tape `k` (`Fin.last k`) is an **in-place strictly binary catalytic tape** preloaded with an
  arbitrary initial string `τ : List Bool` of length `c`
  (`Cslib.Complexity.CatalyticStep.catalyticTape`,
  `Cslib.Complexity.CatalyticStep.catalyticInit`). Throughout the run, cells `0, …, c - 1` stay
  strictly binary (`some false` or `some true`, never `none`), cells outside `[0, c)` remain
  `none`, and the catalytic head stays in `[-1, c]`
  (`Cslib.Complexity.CatalyticStep.IsBinaryCatalytic`).
- On every input `a` and every initial catalytic string `τ` of length `c |enc a|`, the machine
  must halt with output `[decide (a ∈ A)]` and **restore tape `Fin.last k` identically to
  `catalyticTape τ`** (`Cslib.Complexity.CatalyticStep.DecidesCatalytically`), with no time
  bound beyond halting.
- `Cslib.Complexity.CSPACE` enforces the addressability side condition `∀ n, c n ≤ 2 ^ s n`
  ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3), matching `CNSPACE`,
  `CBPSPACE`, and `CPrSPACE`. `Cslib.Complexity.CL` specializes to logarithmic clean space
  `O(log n)` and polynomial catalyst length `poly(n)` (Definition 4).

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticTape`,
  `Cslib.Complexity.CatalyticStep.catalyticInit`: initial binary catalytic tape and preloaded
  `MultiTapeTM` configuration.
* `Cslib.Complexity.CatalyticStep.CleanInWindow`,
  `Cslib.Complexity.CatalyticStep.IsBinaryCatalytic`: clean workspace and in-place strictly
  binary catalytic invariants.
* `Cslib.Complexity.CatalyticStep.DecidesCatalytically`: deterministic catalytic decidability on
  `MultiTapeTM`.
* `Cslib.Complexity.CSPACE` and `Cslib.Complexity.CL`: deterministic catalytic space and
  catalytic logspace.

## Main results

* `Cslib.Complexity.CSPACE_mono_space`: monotonicity of `CSPACE` in the clean space bound.
* `Cslib.Complexity.mem_CSPACE_of_decidableInTimeAndSpace`: adjoining an untouched catalyst tape
  lifts any deterministic space-bounded decider into `CSPACE` for every admissible catalyst
  length `c ≤ 2 ^ s`.
* `Cslib.Complexity.exists_mem_CSPACE_of_mem_DSPACE`: ordinary `DSPACE` embeds into `CSPACE`.
* `Cslib.Complexity.L_subset_CL`: deterministic logarithmic space is contained in `CL`.
* `Cslib.Complexity.compl_mem_CSPACE`, `Cslib.Complexity.compl_mem_CL`,
  `Cslib.Complexity.compl_mem_CL_iff`: closure of `CSPACE` and `CL` under complement.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Catalytic tape and step-model invariants -/

/-- A `ℤ`-indexed tape storing `τ : List Bool` on cells `0, …, τ.length - 1` and `none` outside. -/
@[expose] def catalyticTape (τ : List Bool) : ℤ → Option Bool :=
  fun z => if 0 ≤ z then τ[z.toNat]? else none

@[simp] theorem catalyticTape_nil : catalyticTape [] = fun _ => none := by
  funext z
  simp [catalyticTape]

theorem catalyticTape_injective {τ₁ τ₂ : List Bool}
    (h : catalyticTape τ₁ = catalyticTape τ₂) : τ₁ = τ₂ := by
  refine List.ext_getElem? fun i => ?_
  have hz := congrFun h (i : ℤ)
  simpa only [catalyticTape, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using hz

/-- Initial configuration of a `(k + 1)`-tape machine with `k` blank clean work tapes and tape
`Fin.last k` preloaded with the binary catalytic word `τ`. -/
@[expose] def catalyticInit {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (input τ : List Bool) : Cfg (k + 1) Bool State input where
  state := some tm.q₀
  inputPos := 1
  workTapes i := if i = Fin.last k then catalyticTape τ else fun _ => none
  workTapePos _ := 0
  output := []

/-- All `k` clean work-tape heads (`Fin.castSucc`) lie inside the symmetric window `[-s, s]`. -/
@[expose] def CleanInWindow {k : ℕ} {State : Type*} {input : List Bool} (s : ℕ)
    (cfg : Cfg (k + 1) Bool State input) : Prop :=
  ∀ i : Fin k, (cfg.workTapePos i.castSucc).natAbs ≤ s

/-- In-place strictly binary catalytic invariant on `c` cells: head in `[-1, c]`, cells in `[0, c)`
strictly binary (`some false` or `some true`), and cells outside `[0, c)` blank (`none`). -/
@[expose] def IsBinaryCatalytic (c : ℕ) (tape : ℤ → Option Bool) (pos : ℤ) : Prop :=
  -1 ≤ pos ∧ pos ≤ c ∧ ∀ z : ℤ, if 0 ≤ z ∧ z < c then (tape z).isSome else tape z = none

/-- Every initial binary catalytic word `τ` satisfies `IsBinaryCatalytic τ.length` at head `0`. -/
theorem isBinaryCatalytic_catalyticTape (τ : List Bool) :
    IsBinaryCatalytic τ.length (catalyticTape τ) 0 := by
  refine ⟨by omega, Int.natCast_nonneg τ.length, fun z => ?_⟩
  split_ifs with hz
  · have hlt : z.toNat < τ.length := by omega
    simp only [catalyticTape, hz.1, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.isSome_some]
  · by_cases h0 : 0 ≤ z
    · simp only [catalyticTape, h0, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)
    · simp [catalyticTape, h0]

/-- `tm` catalytically decides `A` (under `enc`) in clean space `s` and catalytic space `c`: for
every input `a` and every binary string `τ` of length `c a`, clean heads stay within `[-s a, s a]`,
the catalytic tape stays strictly binary on `[0, c a)` with head in `[-1, c a]`, and `tm` halts
with output `[decide (a ∈ A)]` while restoring tape `Fin.last k` identically to
`catalyticTape τ`. -/
@[expose] def DecidesCatalytically {α : Type} {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    (∀ t, CleanInWindow (s a) (tm.step^[t] (catalyticInit tm (enc a) τ))) ∧
    (∀ t, IsBinaryCatalytic (c a)
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapePos (Fin.last k))) ∧
    ∃ T, (tm.step^[T] (catalyticInit tm (enc a) τ)).Halted ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k) = catalyticTape τ ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).output =
        [open scoped Classical in decide (a ∈ A)]

/-- Adapter that negates every bit emitted onto the write-only output tape. -/
private def negateOutputAdapter (k : ℕ) (State : Type) :
    MultiTapeNTM.Adapter k k Bool State State where
  read := id
  action _ a := { a with output := a.output.map (!·) }

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM CatalyticStep

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- Deterministic catalytic space `CSPACE(s, c)` [BuhrmanCleveKouckyLoffSpeelman2014]: each of
the `k` clean work-tape heads stays within `[-s(|enc a|), s(|enc a|)]` (at most `k * (2 * s + 1)`
clean cells, `O(s)` clean space), while the strictly binary in-place catalytic tape has length
`c(|enc a|)` subject to the unscaled addressability bound `∀ n, c n ≤ 2 ^ s n`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3). -/
@[expose] def CSPACE (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1) Bool State),
      DecidesCatalytically tm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CL`**: deterministic catalytic logarithmic space, `CSPACE(O(log n), poly(n))`
([BuhrmanCleveKouckyLoffSpeelman2014]; [KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2,
Definition 4). -/
@[expose] def CL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CSPACE` empty.
private example : CSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1 0
    omega

/-- Deterministic catalytic space is monotone in the clean space bound. -/
theorem CSPACE_mono_space {s₁ s₂ c : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    CSPACE enc s₁ c ⊆ CSPACE enc s₂ c := by
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  refine ⟨fun n => (haddr n).trans (Nat.pow_le_pow_right (by omega) (h n)),
    k, State, hFin, tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, hhalt⟩ := hdec a τ hlen
  exact ⟨fun t i => (hclean t i).trans (h _), hcat, hhalt⟩

/-- Any problem decidable by an ordinary deterministic machine in space `space` belongs to
`CSPACE enc space catalystLength` for every admissible catalyst length
`catalystLength ≤ 2 ^ space`, by adjoining an untouched catalyst tape. -/
theorem mem_CSPACE_of_decidableInTimeAndSpace {t : α → ℕ} {space catalystLength : ℕ → ℕ}
    (haddr : ∀ n, catalystLength n ≤ 2 ^ space n)
    (hA : MultiTapeTM.DecidableInTimeAndSpace A enc t fun a => space (enc a).length) :
    A ∈ CSPACE enc space catalystLength := by
  classical
  obtain ⟨k, State, hFin, tm, htm⟩ := hA
  refine ⟨haddr, k, State, hFin, tm.extendTapes Fin.castSuccEmb, fun a τ hτ => ?_⟩
  obtain ⟨⟨uHalt, hhalt_u, hout_u⟩, _, hspace⟩ := htm a
  have hview : viewCfg Fin.castSuccEmb
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) = tm.initCfg (enc a) := by
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i
    simp [viewCfg, catalyticInit, MultiTapeNTM.initCfg, Fin.castSucc_ne_last]
  have hrun (u : ℕ) : (tm.extendTapes Fin.castSuccEmb).step^[u]
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) =
      ⟨(tm.step^[u] (tm.initCfg (enc a))).state,
       (tm.step^[u] (tm.initCfg (enc a))).inputPos,
       Fin.lastCases (catalyticTape τ) (tm.step^[u] (tm.initCfg (enc a))).workTapes,
       Fin.lastCases 0 (tm.step^[u] (tm.initCfg (enc a))).workTapePos,
       (tm.step^[u] (tm.initCfg (enc a))).output⟩ := by
    change (tm.extendTapes Fin.castSuccEmb).runFrom
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) u = _
    rw [runFrom_extendTapes, embed_castSucc, hview]
    simp [catalyticInit, MultiTapeTM.runFrom]
  refine ⟨fun u i => ?_, fun u => ?_, uHalt, ?_, ?_, ?_⟩
  · rw [hrun u]
    simp only [Fin.lastCases_castSucc]
    let p : tm.toMultiTapeNTM.ComputationPath (enc a) :=
      ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg (enc a)) u, rfl⟩
    have hlt := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath i
      (fun _ => rfl) rfl).1
    have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤ space (enc a).length :=
      (Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hspace p)
    exact (Nat.le_of_lt hlt).trans hle
  · rw [hrun u]
    simp only [Fin.lastCases_last, ← hτ]
    exact isBinaryCatalytic_catalyticTape τ
  · change ((tm.extendTapes Fin.castSuccEmb).step^[uHalt] _).state = none
    rw [hrun uHalt]
    exact hhalt_u
  · rw [hrun uHalt]
    simp only [Fin.lastCases_last]
  · rw [hrun uHalt]
    change (tm.runFrom (tm.initCfg (enc a)) uHalt).output = _
    rw [hout_u]
    simp [MultiTapeTM.indicator]

/-- Every problem in `DSPACE enc s` lies in `CSPACE` for an affine bound `c₁ * s n + c₂` and any
admissible catalyst length. -/
theorem exists_mem_CSPACE_of_mem_DSPACE {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s) :
    ∃ c₁ c₂ : ℕ, ∀ catalystLength : ℕ → ℕ,
      (∀ n, catalystLength n ≤ 2 ^ (c₁ * s n + c₂)) →
      A ∈ CSPACE enc (fun n => c₁ * s n + c₂) catalystLength := by
  obtain ⟨c₁, c₂, t, hdec⟩ := hA
  exact ⟨c₁, c₂, fun _ haddr => mem_CSPACE_of_decidableInTimeAndSpace haddr hdec⟩

/-- **Deterministic logarithmic space is contained in catalytic logspace** (`L ⊆ CL`):
an ordinary logspace decider runs identically alongside an untouched `0`-bit catalyst tape. -/
theorem L_subset_CL : L enc ⊆ CL enc := by
  intro A hA
  obtain ⟨c₁, c₂, t, hdec⟩ := mem_L_iff.mp hA
  refine ⟨c₁ + c₂, 0,
    mem_CSPACE_of_decidableInTimeAndSpace (fun _ => by simp)
      (hdec.mono (fun _ => le_rfl) fun a => by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega)⟩

/-- Deterministic catalytic space is closed under complement: negating every emitted output bit
preserves the clean space window, binary catalytic invariants, and catalyst restoration. -/
theorem compl_mem_CSPACE {s c : ℕ → ℕ} (hA : A ∈ CSPACE enc s c) :
    Aᶜ ∈ CSPACE enc s c := by
  classical
  obtain ⟨haddr, k, State, hFin, tm, hdec⟩ := hA
  let tm' := tm.adapt (negateOutputAdapter (k + 1) State)
  refine ⟨haddr, k, State, hFin, tm', fun a τ hτ => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hτ
  let negateCfg (c : Cfg (k + 1) Bool State (enc a)) : Cfg (k + 1) Bool State (enc a) :=
    { c with output := c.output.map (!·) }
  let f : (tm.stepRel (enc a)).Hom (tm'.stepRel (enc a)) :=
    follows_adapt.stepHom negateCfg (fun _ => Option.map_id_apply) (fun _ => rfl) fun c act => by
      refine Cfg.ext rfl rfl rfl rfl ?_
      cases ho : act.output <;> simp [Action.apply, negateOutputAdapter, negateCfg, ho]
  have hstep (t : ℕ) : tm'.step^[t] (catalyticInit tm' (enc a) τ) =
      negateCfg (tm.step^[t] (catalyticInit tm (enc a) τ)) := by
    change tm'.runFrom (f (catalyticInit tm (enc a) τ)) t =
      f (tm.runFrom (catalyticInit tm (enc a) τ) t)
    exact runFrom_map f (catalyticInit tm (enc a) τ) t
  refine ⟨fun t i => ?_, fun t => ?_, T, ?_, ?_, ?_⟩
  · rw [hstep]
    exact hclean t i
  · rw [hstep]
    exact hcat t
  · change (tm'.step^[T] _).state = none
    rw [hstep]
    exact hhalt
  · rw [hstep]
    exact hrest
  · rw [hstep]
    dsimp only [negateCfg]
    rw [hout]
    simp [Set.mem_compl_iff]

/-- **Catalytic logspace is closed under complement (`coCL = CL`).** -/
theorem compl_mem_CL (hA : A ∈ CL enc) : Aᶜ ∈ CL enc := by
  obtain ⟨d, p, h⟩ := hA
  exact ⟨d, p, compl_mem_CSPACE h⟩

/-- A language lies in `CL` iff its complement lies in `CL`. -/
theorem compl_mem_CL_iff : Aᶜ ∈ CL enc ↔ A ∈ CL enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_CL h, compl_mem_CL⟩

end Cslib.Complexity
