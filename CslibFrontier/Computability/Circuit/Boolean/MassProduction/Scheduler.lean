/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DuplicateFlags
public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Schedule
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Foundations.Data.BitString.Basic
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import CslibFrontier.Computability.Circuit.Boolean.BatchOr
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.NoZeroSMulDivisors.Basic

/-!
# A near-linear nonuniform scheduler circuit

For `2 ^ D` requests, a fixed De Morgan circuit maps the bits of arbitrary target points of
`K ^ ℓ`, which may repeat, to listed punctured lines through them with nonzero directions and
pairwise disjoint lines, in the original request order (`IsScheduler`). Universal menus of
direction tuples are a hypothesis: for every `0 < k ≤ 2 ^ D` pending requests some menu of `r`
entries with `k * r ≤ 2 ^ D * (2 + 3 ℓ b) + 2 k` serves every state with `2 ^ D` occupied lines.

The construction proceeds in five parts:

1. **Sorting and prefix-OR synthesis helpers**: permutation reindexing
   (`Cslib.ForMathlib.List.Perm.exists_equiv_ofFn`), sorted flag thresholds
   (`eq_true_iff_lt_card_of_sorted`, `sort_flag_eq_true_iff`), and shared prefix disjunctions
   (`Synthesis.prefixOr`).
2. **Scheduler states** (`Scheduler.Good`, `Scheduler.initialSubstitution`,
   `Scheduler.finalOutput`): fixed-position record arrays holding request labels, targets, and
   accepted lines, together with initialization (`Scheduler.good_initial`) and final label sorting
   (`Scheduler.finalOutput_eq_lineBits`).
3. **One halving phase** (`Scheduler.next`, `Scheduler.clean_iff`, `Scheduler.good_next`): tests a
   universal menu, selects the first entry with at least half of pending requests clean, sorts
   pending records with clean ones first, and accepts `⌈2 ^ p / 2⌉` more requests.
4. **Phase circuit synthesis and gate budgets** (`Scheduler.exists_next_circuit`,
   `Scheduler.phaseCost_le`, `Scheduler.size_bitonicSortCircuit_le`): realizes one phase in eight
   synthesized stages within `16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4` gates.
5. **Iterated halving scheduler** (`exists_isScheduler`): composes initialization, `D + 1` halving
   phases, and final label sorting within `schedulerBound D ℓ b s` gates.

The size counts every gate, including constants, and is at most
`524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5` (`schedulerBound`). The circuit is obtained
existentially from synthesis bounds; its size does not certify the running time of any
constructor.

## Main definitions

* `Cslib.Circuits.Boolean.prefixOr`: the disjunction of the first `j + 1` of `r` functions.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.width`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.Good`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.initialSubstitution`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.finalOutput`: record layout, state invariant,
  initial state, and final output.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.clean`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.next`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.phaseCost`: one halving phase and its gate
  budget.
* `Cslib.Circuits.Boolean.MassProduction.schedulerBound`: the overall gate bound.

## Main results

* `Cslib.Circuits.Synthesis.prefixOr`: all prefix disjunctions of `r` available functions.
* `Cslib.ForMathlib.List.Perm.exists_equiv_ofFn`, `Cslib.Circuits.Boolean.sort_flag_eq_true_iff`:
  array reindexing and sorted flag positions.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.good_initial`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.clean_iff`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.good_next`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.finalOutput_eq_lineBits`: invariant
  initialization, phase preservation, and final schedule recovery.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.exists_next_circuit`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.phaseCost_le`: phase circuit synthesis and
  gate bound.
* `Cslib.Circuits.Boolean.MassProduction.exists_isScheduler`: a scheduler circuit within
  `schedulerBound` gates.

## References

* Adapted from MassProduction/Nonuniform/{FlagSelection,OrderedPermutation,BufferModel,
  BufferEndpoints,RecordArray,MenuClean,MenuSelection,PointConflicts,BufferedPhase,
  BufferStepCorrectness,BufferedPhaseCost,BufferOccupancy,CandidateSelection,ConstantTranslations,
  MaskedOr,BufferIteration,BufferIterationCost,SchedulerCircuit}.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction],
  using the sorting network of
  [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968].
-/

@[expose] public section

/-! ### Synthesis and sorting tools -/

section Helpers

open Finset

/-- Permuted finite arrays differ by a permutation of their positions. -/
theorem Cslib.ForMathlib.List.Perm.exists_equiv_ofFn {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  have hf : (List.ofFn f).length = n := List.length_ofFn
  have hg : (List.ofFn g).length = n := List.length_ofFn
  refine ⟨⟨fun i => Fin.cast hg (h.idxBij (Fin.cast hf.symm i)),
    fun j => Fin.cast hf (h.symm.idxBij (Fin.cast hg.symm j)),
    fun _ => by simp [List.Perm.idxBij_symm_idxBij],
    fun _ => by simp [List.Perm.idxBij_idxBij_symm]⟩, fun i => ?_⟩
  have hi := h.getElem_idxBij_eq_getElem (Fin.cast hf.symm i)
  simp only [List.getElem_ofFn, Fin.val_cast, Fin.eta] at hi
  exact hi.symm.trans (congrArg g (Fin.ext rfl))

namespace Cslib.Circuits

variable {n : ℕ}

namespace Boolean

/-- Every flag is false after a false flag; flags are sorted with true flags first. -/
theorem eq_true_iff_lt_card_of_sorted {k : ℕ} (g : Fin k → Bool)
    (sorted : ∀ i j, i ≤ j → g i = false → g j = false) (j : Fin k) :
    g j = true ↔ j.val < #{i | g i = true} := by
  refine ⟨fun hj => ?_, fun hj => by_contra fun hn => ?_⟩
  · have := card_le_card (show Iic j ⊆ ({i | g i = true} : Finset (Fin k)) by grind)
    grind [Fin.card_Iic]
  · have := card_le_card (show ({i | g i = true} : Finset (Fin k)) ⊆ Iio j by grind)
    grind [Fin.card_Iio]

/-- On one coordinate, lexicographic order is the order of the bit. -/
theorem apply_zero_le_of_toLex_le {x y : Fin 1 → Bool} (h : toLex x ≤ toLex y) : x 0 ≤ y 0 :=
  Pi.apply_le_of_toLex h fun j hj => absurd hj (Fin.not_lt_zero j)

/-- Sorting records by a one-bit key with true keys first puts a true key at position `j` exactly
when `j` is less than the number of true keys. -/
theorem sort_flag_eq_true_iff {α : Type*} (φ : α → Fin 1 → Bool) (p : ℕ)
    (input : Fin (BitonicSort.arity p) → α) (j : Fin (BitonicSort.arity p)) :
    φ (BitonicSort.sort (fun r => toLex (φ r)) p false input j) 0 = true ↔
      j.val < #{i | φ (input i) 0 = true} := by
  rw [← (BitonicSort.sort_perm (fun r => toLex (φ r)) p false input).card_filter_ofFn_eq
    (fun r => φ r 0 = true)]
  refine eq_true_iff_lt_card_of_sorted
    (fun j => φ (BitonicSort.sort (fun r => toLex (φ r)) p false input j) 0)
    (fun j j' hjj' hj => ?_) j
  have h := apply_zero_le_of_toLex_le
    (BitonicSort.antitone_sort (fun r => toLex (φ r)) p input hjj')
  exact le_bot_iff.mp (h.trans_eq hj)

/-- The disjunction of the first `j + 1` of `r` functions. -/
def prefixOr {r : ℕ} (F : Fin r → BooleanFunction n) (j : ℕ) : BooleanFunction n :=
  fun x => decide (∃ e : Fin r, e.val ≤ j ∧ F e x = true)

end Boolean

open Boolean in
/-- All prefix disjunctions of `r` available functions, sharing each prefix with the next: one OR
gate per function after the first. -/
theorem Synthesis.prefixOr {r : ℕ} {s : Set (BooleanFunction n)} (F : Fin r → BooleanFunction n)
    (hF : ∀ e, F e ∈ s) :
    Synthesis interpretation s (Set.range fun e : Fin r => Boolean.prefixOr F e.val) r := by
  suffices h : ∀ J ≤ r, Synthesis interpretation s
      {f | ∃ e : Fin r, e.val < J ∧ f = Boolean.prefixOr F e.val} J from
    (h r le_rfl).mono Set.Subset.rfl (fun _ ⟨e, he⟩ => ⟨e, e.isLt, he.symm⟩) le_rfl
  intro J
  induction J with
  | zero => exact fun _ => Synthesis.of_subset fun _ ⟨_, he, _⟩ => absurd he (Nat.not_lt_zero _)
  | succ J ih =>
    intro hJ
    have hstep : Synthesis interpretation (s ∪ {f | ∃ e : Fin r, e.val < J ∧
        f = Boolean.prefixOr F e.val}) {Boolean.prefixOr F J} 1 := by
      rcases J with _ | J
      · refine ((Synthesis.of_mem (Or.inl (hF ⟨0, hJ⟩))).mono Set.Subset.rfl Set.Subset.rfl
            (by omega)).congr_iff fun x => ?_
        simp only [Boolean.prefixOr, decide_eq_true_iff]
        exact ⟨fun hx => ⟨⟨0, hJ⟩, le_rfl, hx⟩, fun ⟨e, he, hx⟩ => by grind [Fin.ext_iff]⟩
      · refine ((Synthesis.of_mem (Or.inr ⟨⟨J, by omega⟩, by simp, rfl⟩)).or
            (Synthesis.of_mem (Or.inl (hF ⟨J + 1, hJ⟩)))).congr_iff fun x => ?_
        simp only [Boolean.prefixOr, Bool.or_eq_true, decide_eq_true_iff]
        exact ⟨by grind, fun ⟨e, he, hx⟩ => by grind [Fin.ext_iff]⟩
    exact ((ih (by omega)).comp hstep).mono Set.Subset.rfl (fun _ ⟨e, he, hf⟩ => by grind) le_rfl

end Cslib.Circuits

end Helpers

namespace Cslib.Circuits.Boolean.MassProduction.Scheduler

/-! ### Scheduler states -/

section State

open Finset BitString LineCode

variable {K : Type*} [Field K] {ℓ b s D : ℕ}

/-! ### Points -/

variable [Fintype K] [DecidableEq K]

/-- The punctured line lists the points `u + scalar c • v`. -/
theorem mem_puncturedLine_iff (scalar : Fin s ≃ {c : K // c ≠ 0}) {u v w : Fin ℓ → K} :
    w ∈ puncturedLine u v ↔ ∃ c, u + (scalar c : K) • v = w := by
  simp only [puncturedLine, mem_image, mem_erase, mem_univ, and_true]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨scalar.symm ⟨c, hc⟩, by simpa using h⟩,
    fun ⟨c, h⟩ => ⟨scalar c, (scalar c).property, h⟩⟩

omit [Fintype K] [DecidableEq K] in
/-- A line with a nonzero direction lists distinct points. -/
theorem add_smul_injective (scalar : Fin s ≃ {c : K // c ≠ 0}) {u v : Fin ℓ → K} (hv : v ≠ 0) :
    Function.Injective fun c => u + (scalar c : K) • v := fun c c' h =>
  have h' : ((scalar c : K) - scalar c') • v = 0 :=
    (sub_smul (scalar c : K) (scalar c') v).trans (sub_eq_zero.mpr (add_left_cancel h))
  scalar.injective (Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv)))

/-! ### Records -/

/-- A record: `D` label bits, a target point of `L` bits, and `s` listed points. -/
abbrev width (D L s : ℕ) : ℕ := D + (L + s * L)

/-- The position of a label bit in a record. -/
def labelBit {L : ℕ} (j : Fin D) : Fin (width D L s) := Fin.castAdd _ j

/-- The position of a target bit in a record. -/
def targetBit {L : ℕ} (β : Fin L) : Fin (width D L s) := Fin.natAdd D (Fin.castAdd (s * L) β)

/-- The position of a bit of a listed point in a record. -/
def lineBit {L : ℕ} (c : Fin s) (β : Fin L) : Fin (width D L s) :=
  Fin.natAdd D (Fin.natAdd L (finProdFinEquiv (c, β)))

variable {t L : ℕ}

/-- The label bits of record `m`. -/
def label (x : BitString (t * width D L s)) (m : Fin t) : BitString D :=
  fun j => x (finProdFinEquiv (m, labelBit j))

/-- The target bits of record `m`. -/
def target (x : BitString (t * width D L s)) (m : Fin t) : BitString L :=
  fun β => x (finProdFinEquiv (m, targetBit β))

/-- The bits of listed point `c` of record `m`. -/
def line (x : BitString (t * width D L s)) (m : Fin t) (c : Fin s) : BitString L :=
  fun β => x (finProdFinEquiv (m, lineBit c β))

variable (D) in
/-- The label of an original request: its binary numbering. -/
def encode (i : Fin (2 ^ D)) : BitString D := (BitString.equivFin D).symm i

/-- Distinct requests have distinct labels. -/
theorem encode_injective : Function.Injective (encode D) := (BitString.equivFin D).symm.injective

/-- The state invariant after `a` acceptances: the records are a permutation `π` of the labelled
requests, every accepted record lists the punctured line through its target with a nonzero
direction, and accepted lines are pairwise disjoint. -/
def Good (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (targets : Fin (2 ^ D) → Fin ℓ → K) (a : ℕ) (x : BitString (2 ^ D * width D (ℓ * b) s)) :
    Prop :=
  ∃ (π : Equiv.Perm (Fin (2 ^ D))) (dirs : Fin (2 ^ D) → Fin ℓ → K),
    (∀ m, label x m = encode D (π m)) ∧
    (∀ m, target x m = pointBits bits (targets (π m))) ∧
    (∀ m, m.val < a → dirs m ≠ 0 ∧
      ∀ c, line x m c = pointBits bits (targets (π m) + (scalar c : K) • dirs m)) ∧
    ∀ m m', m.val < a → m'.val < a → m ≠ m' →
      Disjoint (puncturedLine (targets (π m)) (dirs m)) (puncturedLine (targets (π m')) (dirs m'))

/-! ### The initial state -/

/-- The initial records: each request in its original position, labelled by its position, with
its target bits and an empty line. -/
def initialSubstitution (D L s : ℕ) : Fin (2 ^ D * width D L s) → Fin (2 ^ D * L) ⊕ Bool := fun q =>
  let mf := finProdFinEquiv.symm q
  Fin.addCases (fun j => .inr (encode D mf.1 j))
    (Fin.addCases (fun β => .inl (finProdFinEquiv (mf.1, β))) (fun _ => .inr false)) mf.2

/-- The initial state is good with no accepted requests. -/
theorem good_initial (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (targets : Fin (2 ^ D) → Fin ℓ → K) :
    Good bits scalar targets 0
      (substitute (initialSubstitution D (ℓ * b) s) (targetBits bits targets)) :=
  ⟨Equiv.refl _, 0,
    fun _ => funext fun _ => by simp [label, labelBit, initialSubstitution, substitute],
    fun _ => funext fun _ => by
      simp [target, targetBit, initialSubstitution, substitute, targetBits],
    fun _ hm => absurd hm (Nat.not_lt_zero _), fun _ _ hm => absurd hm (Nat.not_lt_zero _)⟩

/-! ### Restoring the original order -/

open Classical in
/-- The sorted position of a label: the number of smaller labels. -/
noncomputable def rank (i : Fin (2 ^ D)) : Fin (2 ^ D) :=
  ⟨#{i' | toLex (encode D i') < toLex (encode D i)}, by
    calc #{i' | toLex (encode D i') < toLex (encode D i)}
        < #(univ : Finset (Fin (2 ^ D))) :=
          card_lt_card ⟨subset_univ _, fun h => by
            have h' := h (mem_univ i)
            simp only [mem_filter, mem_univ, true_and] at h'
            exact lt_irrefl _ h'⟩
      _ = 2 ^ D := by simp⟩

/-- Records sorted by label. -/
noncomputable def sortedByLabel (x : BitString (2 ^ D * width D L s)) :
    Fin (BitonicSort.arity D) → BitString (width D L s) :=
  BitonicSort.sort (fun record => toLex (record ∘ labelBit)) D true
    fun j f => x (finProdFinEquiv (Fin.cast (BitonicSort.arity_eq_two_pow D) j, f))

/-- Every request's listed line, read from its label's sorted position. -/
noncomputable def finalOutput (x : BitString (2 ^ D * width D L s)) :
    BitString (2 ^ D * (s * L)) := fun q =>
  let ip := finProdFinEquiv.symm q
  let cb := finProdFinEquiv.symm ip.2
  sortedByLabel x (Fin.cast (BitonicSort.arity_eq_two_pow D).symm (rank ip.1)) (lineBit cb.1 cb.2)

/-- Sorting by distinct labels places the record of request `i` at its rank. -/
theorem sortedByLabel_rank {x : BitString (2 ^ D * width D L s)} (π : Equiv.Perm (Fin (2 ^ D)))
    (hlabel : ∀ m, label x m = encode D (π m)) (i : Fin (2 ^ D)) :
    sortedByLabel x (Fin.cast (BitonicSort.arity_eq_two_pow D).symm (rank i)) =
      fun f => x (finProdFinEquiv (π.symm i, f)) := by
  have h2 := BitonicSort.arity_eq_two_pow D
  let key : BitString (width D L s) → Lex (Fin D → Bool) := fun record => toLex (record ∘ labelBit)
  have hkey (j : Fin (BitonicSort.arity D)) :
      key (fun f => x (finProdFinEquiv (Fin.cast h2 j, f))) =
        toLex (encode D (π (Fin.cast h2 j))) :=
    congrArg toLex (hlabel (Fin.cast h2 j))
  refine List.Perm.apply_ofFn_eq_of_rank (BitonicSort.sort_perm key D true _).symm key
    (BitonicSort.monotone_sort key D _) (Fin.cast h2.symm (π.symm i)) _ (fun j hj => ?_) ?_
  · rw [hkey, hkey] at hj
    have h' : π (Fin.cast h2 j) = i := by simpa using encode_injective (toLex_inj.mp hj)
    exact Fin.cast_injective h2 (by simp [← h'])
  · simp only [Fin.val_cast, rank, hkey]
    simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
    exact card_equiv ((finCongr h2).trans π) fun _ => by
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, finCongr_apply]; rfl

/-- When every record is accepted, the final output lists, for every request in its original
position, a punctured line through its target; the lines have nonzero directions and are
pairwise disjoint. -/
theorem finalOutput_eq_lineBits (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    {targets : Fin (2 ^ D) → Fin ℓ → K} {x : BitString (2 ^ D * width D (ℓ * b) s)}
    (hx : Good bits scalar targets (2 ^ D) x) :
    ∃ directions : Fin (2 ^ D) → Fin ℓ → K, (∀ i, directions i ≠ 0) ∧
      (∀ i j, i ≠ j → Disjoint (puncturedLine (targets i) (directions i))
        (puncturedLine (targets j) (directions j))) ∧
      finalOutput x = lineBits bits (fun c => (scalar c : K)) targets directions := by
  obtain ⟨π, dirs, hlabel, -, hline, hdisj⟩ := hx
  refine ⟨fun i => dirs (π.symm i), fun i => (hline _ (π.symm i).isLt).1,
    fun i j hij => by
      simpa only [Equiv.apply_symm_apply] using
        hdisj _ _ (π.symm i).isLt (π.symm j).isLt (π.symm.injective.ne hij),
    funext fun q => ?_⟩
  obtain ⟨⟨i, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective q'
  simpa only [finalOutput, lineBits, blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, sortedByLabel_rank π hlabel, line] using
    congrFun ((hline (π.symm i) (π.symm i).isLt).2 c) β

end State

/-! ### One scheduler phase -/

section Phase

open Finset BitString LineCode BitonicSort

variable {K : Type*} [Field K] {ℓ b s D p a r : ℕ}

section Definitions

variable (hk : a + arity p = 2 ^ D)

/-- The position of pending request `i`. -/
def pending (i : Fin (arity p)) : Fin (2 ^ D) := Fin.cast hk (Fin.natAdd a i)

/-- The position of accepted request `m`. -/
def accepted (m : Fin a) : Fin (2 ^ D) := Fin.cast hk (Fin.castAdd (arity p) m)

variable (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))

/-- The bits of candidate point `c` of request `i` for menu entry `e`: the target bits plus the
fixed bits of `scalar c • menu e i`. -/
def candidate (e : Fin r) (i : Fin (arity p)) (c : Fin s) : BitString (ℓ * b) :=
  target x (pending hk i) + pointBits bits ((scalar c : K) • menu e i)

/-- A candidate lies on an accepted line. -/
def occupied (e : Fin r) (i : Fin (arity p)) (c : Fin s) : Bool :=
  decide (∃ m : Fin a, ∃ c' : Fin s,
    line x (accepted hk m) c' = candidate hk bits scalar menu x e i c)

/-- Another candidate of the same menu entry is the same point. -/
def duplicate (e : Fin r) (i : Fin (arity p)) (c : Fin s) : Bool :=
  decide (∃ i' c', (i', c') ≠ (i, c) ∧
    candidate hk bits scalar menu x e i' c' = candidate hk bits scalar menu x e i c)

/-- No candidate of request `i` for entry `e` is occupied or a duplicate. -/
def clean (e : Fin r) (i : Fin (arity p)) : Bool :=
  decide (∀ c, occupied hk bits scalar menu x e i c = false ∧
    duplicate hk bits scalar menu x e i c = false)

/-- At least half of the pending requests are clean for entry `e`. -/
def success (e : Fin r) : Bool :=
  decide (arity p ≤ 2 * #{i | clean hk bits scalar menu x e i = true})

/-- Entry `e` is the first successful entry. -/
def chosen (e : Fin r) : Bool :=
  decide (success hk bits scalar menu x e = true ∧
    ∀ e' < e, success hk bits scalar menu x e' = false)

/-- Request `i` is clean for the chosen entry. -/
def flag (i : Fin (arity p)) : Bool :=
  decide (∃ e, chosen hk bits scalar menu x e = true ∧ clean hk bits scalar menu x e i = true)

/-- Bit `β` of candidate point `c` of request `i` for the chosen entry. -/
def newLine (i : Fin (arity p)) (c : Fin s) (β : Fin (ℓ * b)) : Bool :=
  decide (∃ e, chosen hk bits scalar menu x e = true ∧
    candidate hk bits scalar menu x e i c β = true)

/-- A pending record with its clean flag in front and its candidate line for the chosen entry. -/
def enriched (i : Fin (arity p)) : BitString (1 + width D (ℓ * b) s) :=
  Fin.append (fun _ => flag hk bits scalar menu x i)
    (Fin.append (label x (pending hk i)) (Fin.append (target x (pending hk i))
      fun q => newLine hk bits scalar menu x i (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2))

/-- The flag key of an enriched record. -/
def flagKey : Fin 1 → Fin (1 + width D (ℓ * b) s) := Fin.castAdd _

/-- The enriched pending records, sorted with clean records first. -/
noncomputable def sortedPending : Fin (arity p) → BitString (1 + width D (ℓ * b) s) :=
  sort (fun record => toLex (record ∘ flagKey)) p false (enriched hk bits scalar menu x)

/-- The state after the phase: accepted records stay, and the sorted enriched pending records
follow without their flags. -/
noncomputable def next : BitString (2 ^ D * width D (ℓ * b) s) := fun q =>
  Fin.addCases (motive := fun _ => Bool)
    (fun m => x (finProdFinEquiv (accepted hk m, (finProdFinEquiv.symm q).2)))
    (fun j => sortedPending hk bits scalar menu x j (Fin.natAdd 1 (finProdFinEquiv.symm q).2))
    (Fin.cast hk.symm (finProdFinEquiv.symm q).1)

end Definitions

variable {hk : a + arity p = 2 ^ D}

/-- Accepted request `m` sits at position `m`. -/
theorem val_accepted (m : Fin a) : (accepted (p := p) hk m).val = m.val := rfl

/-- Every position is accepted or pending. -/
theorem accepted_or_pending (m : Fin (2 ^ D)) :
    (∃ m', m = accepted hk m') ∨ ∃ i, m = pending hk i :=
  (Nat.lt_or_ge m.val a).imp (fun h => ⟨⟨m.val, h⟩, Fin.ext rfl⟩)
    (fun h => ⟨⟨m.val - a, by omega⟩,
      Fin.ext (by simp only [pending, Fin.val_cast, Fin.val_natAdd]; omega)⟩)

/-- A phase keeps the accepted records. -/
theorem next_accepted (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))
    (m : Fin a) (f : Fin (width D (ℓ * b) s)) :
    next hk bits scalar menu x (finProdFinEquiv (accepted hk m, f)) =
      x (finProdFinEquiv (accepted hk m, f)) := by
  simp only [next, Equiv.symm_apply_apply,
    show Fin.cast hk.symm (accepted hk m) = Fin.castAdd (arity p) m from Fin.ext rfl,
    Fin.addCases_left]

/-- After a phase, the pending block holds the sorted enriched records without their flags. -/
theorem next_pending (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))
    (j : Fin (arity p)) (f : Fin (width D (ℓ * b) s)) :
    next hk bits scalar menu x (finProdFinEquiv (pending hk j, f)) =
      sortedPending hk bits scalar menu x j (Fin.natAdd 1 f) := by
  simp only [next, Equiv.symm_apply_apply,
    show Fin.cast hk.symm (pending hk j) = Fin.natAdd a j from Fin.ext rfl, Fin.addCases_right]

section Correctness

variable [Fintype K] [DecidableEq K]
variable (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K) {x : BitString (2 ^ D * width D (ℓ * b) s)}
  {T : Fin (2 ^ D) → Fin ℓ → K} {dirs : Fin (2 ^ D) → Fin ℓ → K}

/-- The accepted lines of a state, padded by unused slots. -/
def acceptedLines (a : ℕ) (T dirs : Fin (2 ^ D) → Fin ℓ → K) :
    Fin (2 ^ D) → Option ((Fin ℓ → K) × (Fin ℓ → K)) :=
  fun m => if m.val < a then some (T m, dirs m) else none

/-- The occupied points are the points of the accepted lines. -/
theorem mem_occupiedPoints_acceptedLines {w : Fin ℓ → K} :
    w ∈ occupiedPoints (acceptedLines a T dirs) ↔
      ∃ m : Fin (2 ^ D), m.val < a ∧ w ∈ puncturedLine (T m) (dirs m) := by
  simp only [occupiedPoints, mem_biUnion, mem_univ, true_and, acceptedLines]
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, h, hm⟩ => ⟨m, by simp [h, hm]⟩⟩
  split_ifs at hm with h
  exacts [⟨m, h, hm⟩, absurd hm (Finset.notMem_empty w)]

variable (htarget : ∀ m, target x m = pointBits bits (T m))
include htarget

omit [Fintype K] [DecidableEq K] in
/-- A candidate lists the bits of its point. -/
private theorem candidate_eq (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    candidate hk bits scalar menu x e i c =
      pointBits bits (T (pending hk i) + (scalar c : K) • menu e i) := by
  rw [candidate, htarget, pointBits_add]

variable (hline : ∀ m, m.val < a → dirs m ≠ 0 ∧
  ∀ c, line x m c = pointBits bits (T m + (scalar c : K) • dirs m))
include hline

/-- A candidate is occupied exactly when its point lies on an accepted line. -/
theorem occupied_iff (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    occupied hk bits scalar menu x e i c = true ↔
      T (pending hk i) + (scalar c : K) • menu e i ∈ occupiedPoints (acceptedLines a T dirs) := by
  rw [occupied, decide_eq_true_iff, mem_occupiedPoints_acceptedLines]
  refine ⟨fun ⟨m, c', h⟩ => ⟨accepted hk m, m.isLt, (mem_puncturedLine_iff scalar).mpr ⟨c', ?_⟩⟩,
    fun ⟨m, hm, hw⟩ => ?_⟩
  · rw [(hline _ m.isLt).2, candidate_eq bits scalar menu htarget] at h
    exact pointBits_injective bits h
  · obtain ⟨c', hc'⟩ := (mem_puncturedLine_iff scalar).mp hw
    exact ⟨⟨m.val, hm⟩, c', by
      rw [show accepted hk ⟨m.val, hm⟩ = m from Fin.ext rfl, (hline m hm).2,
        candidate_eq bits scalar menu htarget, hc']⟩

omit hline [Fintype K] [DecidableEq K] in
/-- A candidate is a duplicate exactly when another candidate of its entry is the same point. -/
theorem duplicate_iff (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    duplicate hk bits scalar menu x e i c = true ↔
      ∃ i' c', (i', c') ≠ (i, c) ∧ T (pending hk i') + (scalar c' : K) • menu e i' =
        T (pending hk i) + (scalar c : K) • menu e i := by
  simp only [duplicate, decide_eq_true_iff, candidate_eq bits scalar menu htarget,
    (pointBits_injective bits).eq_iff]

/-- The clean flags are exactly the clean requests of `LineCode.IsClean`, for nonzero menu
directions. -/
theorem clean_iff (hmenu : ∀ e i, menu e i ≠ 0) (e : Fin r) (i : Fin (arity p)) :
    clean hk bits scalar menu x e i = true ↔
      IsClean (occupiedPoints (acceptedLines a T dirs)) (fun i => T (pending hk i)) (menu e) i := by
  simp only [clean, decide_eq_true_iff, ← Bool.not_eq_true,
    occupied_iff bits scalar menu htarget hline, duplicate_iff bits scalar menu htarget,
    IsClean, disjoint_left, mem_puncturedLine_iff scalar]
  refine ⟨fun h => ⟨fun _ ⟨c, hc⟩ => hc ▸ (h c).1, fun j hji _ ⟨c, hc⟩ ⟨c', hc'⟩ =>
    (h c).2 ⟨j, c', by simp [hji], hc'.trans hc.symm⟩⟩,
    fun ⟨h1, h2⟩ c => ⟨fun hocc => h1 ⟨c, rfl⟩ hocc, ?_⟩⟩
  rintro ⟨i', c', hne, heq⟩
  rcases eq_or_ne i' i with rfl | hi
  · exact hne (by rw [add_smul_injective scalar (hmenu e i') heq])
  · exact h2 i' hi ⟨c, rfl⟩ ⟨c', heq⟩

end Correctness

/-- A phase with a universal menu keeps the state good and accepts `⌈2 ^ p / 2⌉` more
requests. -/
theorem good_next [Fintype K] [DecidableEq K] (bits : K ≃+ BitString b)
    (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (hmenu : IsUniversalMenu (2 ^ D) menu)
    {targets : Fin (2 ^ D) → Fin ℓ → K} {x : BitString (2 ^ D * width D (ℓ * b) s)}
    (hx : Good bits scalar targets a x) :
    Good bits scalar targets (a + (arity p + 1) / 2) (next hk bits scalar menu x) := by
  obtain ⟨π, dirs, hlabel, htarget, hline, hdisj⟩ := hx
  set T := fun m => targets (π m)
  set P := fun i => T (pending hk i)
  have hclean := clean_iff (hk := hk) bits scalar menu (x := x) (T := T) (dirs := dirs)
    htarget hline hmenu.1
  obtain ⟨e₀, C, hC, hCclean⟩ := hmenu.2 (acceptedLines a T dirs) P
  obtain ⟨e, he, hmin⟩ := exists_min_image ({e | success hk bits scalar menu x e = true} :
    Finset (Fin r)) id ⟨e₀, by
      simpa [success] using hC.trans <| Nat.mul_le_mul_left 2 <| card_le_card fun i hi =>
        mem_filter.mpr ⟨mem_univ _, (hclean e₀ i).mpr (hCclean i hi)⟩⟩
  simp only [mem_filter, mem_univ, true_and, id] at he hmin
  have hchosen (e' : Fin r) : chosen hk bits scalar menu x e' = true ↔ e' = e := by
    simp only [chosen, decide_eq_true_iff]
    exact ⟨fun ⟨hs, hf⟩ => (hmin e' hs).antisymm' (not_lt.mp fun h => by simp [hf e h] at he),
      fun h => h ▸ ⟨he, fun e'' h'' => Bool.eq_false_iff.mpr fun hn => (hmin e'' hn).not_gt h''⟩⟩
  have hflag (i) : flag hk bits scalar menu x i = clean hk bits scalar menu x e i := by
    simp [flag, hchosen]
  obtain ⟨σ, hσ⟩ := Cslib.ForMathlib.List.Perm.exists_equiv_ofFn
    (sort_perm (fun record => toLex (record ∘ flagKey)) p false (enriched hk bits scalar menu x))
  have hfront (j : Fin (arity p)) (hj : j.val < (arity p + 1) / 2) :
      IsClean (occupiedPoints (acceptedLines a T dirs)) P (menu e) (σ j) :=
    (hclean e (σ j)).mp <| by
      simpa [enriched, flagKey, hflag] using
        (congrArg (fun r => r (flagKey 0)) (hσ j)).symm.trans <|
        (sort_flag_eq_true_iff (fun record => record ∘ flagKey) p
          (enriched hk bits scalar menu x) j).mpr <| by
          simp only [Function.comp_apply, flagKey, enriched, Fin.append_left, hflag]
          have := of_decide_eq_true he
          omega
  let E : Fin a ⊕ Fin (arity p) ≃ Fin (2 ^ D) := finSumFinEquiv.trans (finCongr hk)
  have hEl (m : Fin a) : E (.inl m) = accepted hk m := Fin.ext rfl
  have hEr (i : Fin (arity p)) : E (.inr i) = pending hk i := Fin.ext rfl
  let τ : Equiv.Perm (Fin (2 ^ D)) := E.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans E)
  let dirs' : Fin (2 ^ D) → Fin ℓ → K :=
    fun m => Sum.elim (fun m' => dirs (accepted hk m')) (fun j => menu e (σ j)) (E.symm m)
  have hτa (m) : τ (accepted hk m) = accepted hk m := by simp [τ, ← hEl]
  have hτp (i) : τ (pending hk i) = pending hk (σ i) := by simp [τ, ← hEr]
  have hda (m) : dirs' (accepted hk m) = dirs (accepted hk m) := by simp [dirs', ← hEl]
  have hdp (i) : dirs' (pending hk i) = menu e (σ i) := by simp [dirs', ← hEr]
  have hnew_acc (m : Fin (2 ^ D)) (hm : m.val < a + (arity p + 1) / 2) :
      (∃ m', m = accepted hk m') ∨ ∃ j, m = pending hk j ∧ j.val < (arity p + 1) / 2 :=
    (accepted_or_pending (hk := hk) m).imp_right fun ⟨j, hj⟩ =>
      ⟨j, hj, by have : m.val = a + j.val := congrArg Fin.val hj; omega⟩
  have hsub (m : Fin a) : puncturedLine (T (accepted hk m)) (dirs (accepted hk m)) ⊆
      occupiedPoints (acceptedLines a T dirs) := fun _ hw =>
    mem_occupiedPoints_acceptedLines.mpr ⟨accepted hk m, m.isLt, hw⟩
  refine ⟨τ.trans π, dirs', fun m => ?_, fun m => ?_, fun m hm => ?_, fun m m' hm hm' hne => ?_⟩
  · rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩ <;> exact funext fun _ => by
      simp [label, next_accepted, next_pending, hτa, hτp, sortedPending, hσ, enriched, labelBit,
        ← hlabel]
  · rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩ <;> exact funext fun _ => by
      simp [target, next_accepted, next_pending, hτa, hτp, sortedPending, hσ, enriched, targetBit,
        ← htarget]
  · rcases hnew_acc m hm with ⟨m', rfl⟩ | ⟨j, rfl, hj⟩
    · exact ⟨by simpa [hda] using (hline (accepted hk m') m'.isLt).1, fun c => funext fun β => by
        simpa [line, next_accepted, hτa, hda] using
          congrFun ((hline (accepted hk m') m'.isLt).2 c) β⟩
    · exact ⟨by simpa [hdp] using hmenu.1 e (σ j), fun c => funext fun β => by
        simp only [line, next_pending, Equiv.trans_apply, hτp, hdp, sortedPending, hσ, enriched,
          lineBit, Fin.append_right, Equiv.symm_apply_apply, newLine, hchosen, exists_eq_left,
          Bool.decide_eq_true, candidate_eq bits scalar menu htarget]⟩
  · rcases hnew_acc m hm with ⟨m₁, rfl⟩ | ⟨j, rfl, hj⟩ <;>
      rcases hnew_acc m' hm' with ⟨m₂, rfl⟩ | ⟨j', rfl, hj'⟩ <;>
      simp only [Equiv.trans_apply, hτa, hτp, hda, hdp]
    · exact hdisj _ _ m₁.isLt m₂.isLt hne
    · exact ((hfront j' hj').1.mono_right (hsub m₁)).symm
    · exact (hfront j hj).1.mono_right (hsub m₂)
    · exact (hfront j hj).2 (σ j') fun h => hne (by rw [σ.injective h])

end Phase

/-! ### A circuit for one scheduler phase -/

section PhaseCircuit

open Finset BitString BitonicSort

variable {K : Type*} [Field K] {ℓ b s D p a r : ℕ}
  (hk : a + arity p = 2 ^ D) (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K)
  {src : Set (BooleanFunction (2 ^ D * width D (ℓ * b) s))}

/-- Stage 1: each candidate bit is an input bit or its negation. -/
private theorem synthesis_candidate (hin : inputs _ ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
        fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2)
      (r * arity p * s * (ℓ * b)) := by
  refine (Synthesis.family _ (fun _ => 1) fun ⟨e, i, c, β⟩ => ?_).mono Set.Subset.rfl Set.Subset.rfl
    (by simp [Nat.mul_assoc])
  have hw : (fun x : BitString (2 ^ D * width D (ℓ * b) s) =>
      x (finProdFinEquiv (pending hk i, targetBit (D := D) (s := s) β))) ∈ src := hin ⟨_, rfl⟩
  cases hb : pointBits bits ((scalar c : K) • menu e i) β
  · exact ((Synthesis.of_mem hw).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)).congr_iff
      fun x => by simp [candidate, target, hb, Bool.add_eq_xor]
  · exact (Synthesis.of_mem hw).not.congr_iff
      fun x => by simp [candidate, target, hb, Bool.add_eq_xor]

/-- Stage 2: occupancy by one shared OR lookup among the accepted line points. -/
private theorem synthesis_occupied (hin : inputs _ ⊆ src)
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
        fun x => occupied hk bits scalar menu x q.1 q.2.1 q.2.2)
      (48 * (r * arity p * s + a * s + 1) * (Nat.clog 2 (r * arity p * s + a * s) + 1) ^ 2 *
        (ℓ * b + 1 + 1)) := by
  classical
  let ι := (Fin a × Fin s × Fin (ℓ * b)) ⊕ (Fin r × Fin (arity p) × Fin s × Fin (ℓ * b))
  let eι := Fintype.equivFin ι
  let eS := Fintype.equivFin (Fin a × Fin s)
  let eQ := Fintype.equivFin (Fin r × Fin (arity p) × Fin s)
  let g : Fin (Fintype.card ι) → BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w =>
    Sum.elim (fun q x => x (finProdFinEquiv (accepted hk q.1, lineBit q.2.1 q.2.2)))
      (fun q x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) (eι.symm w)
  let sK (q) (β : Fin (ℓ * b)) : Fin (Fintype.card ι) ⊕ Bool :=
    .inl (eι (.inl ((eS.symm q).1, (eS.symm q).2, β)))
  let sV : Fin (Fintype.card (Fin a × Fin s)) → Fin 1 → Fin (Fintype.card ι) ⊕ Bool :=
    fun _ _ => .inr true
  let qK (q) (β : Fin (ℓ * b)) : Fin (Fintype.card ι) ⊕ Bool :=
    .inl (eι (.inr ((eQ.symm q).1, (eQ.symm q).2.1, (eQ.symm q).2.2, β)))
  refine (Synthesis.circuit (batchOrCircuit sK sV qK) g fun w => by
    cases h : eι.symm w with
    | inl q => simpa [g, h] using hin ⟨_, rfl⟩
    | inr q => simpa [g, h] using hcand ⟨q, rfl⟩).mono Set.Subset.rfl ?_
      (by simpa [Nat.mul_assoc] using size_batchOrCircuit_le sK sV qK)
  rintro _ ⟨⟨e, i, c⟩, rfl⟩
  refine ⟨finProdFinEquiv (eQ (e, i, c), 0), funext fun x => Bool.eq_iff_iff.mpr ?_⟩
  have hsk (q) : substitute (sK q) (fun w => g w x) =
      line x (accepted hk (eS.symm q).1) (eS.symm q).2 :=
    funext fun _ => by simp [substitute, sK, g, line]
  have hqk : substitute (qK (eQ (e, i, c))) (fun w => g w x) =
      candidate hk bits scalar menu x e i c :=
    funext fun _ => by simp [substitute, qK, g]
  simp only [eval_batchOrCircuit_iff, occupied, decide_eq_true_iff, hsk, hqk, substitute,
    sV, Sum.elim_inr, id_eq, and_true]
  exact ⟨fun ⟨q, hq⟩ => ⟨(eS.symm q).1, (eS.symm q).2, hq⟩,
    fun ⟨m, c', hm⟩ => ⟨eS (m, c'), by simpa using hm⟩⟩

/-- Stage 3: for each menu entry, duplicate flags among its candidates. Padding records carry a
true tag bit, so they never repeat a candidate. -/
private theorem synthesis_duplicate
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
        fun x => duplicate hk bits scalar menu x q.1 q.2.1 q.2.2)
      (r * ((duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1))
        (Nat.clog 2 (arity p * s))).size + 2)) := by
  classical
  let d := Nat.clog 2 (arity p * s)
  have hpad : arity p * s + (arity d - arity p * s) = arity d :=
    Nat.add_sub_of_le (arity_eq_two_pow d ▸ Nat.le_pow_clog Nat.one_lt_two _)
  let eι := Fintype.equivFin (Fin (arity p) × Fin s × Fin (ℓ * b))
  let slot (ic : Fin (arity p) × Fin s) : Fin (arity d) :=
    Fin.cast hpad (Fin.castAdd _ (finProdFinEquiv ic))
  let ρ : Fin (arity d * (ℓ * b + 1)) → Fin (Fintype.card _) ⊕ Bool := fun q =>
    Fin.addCases (motive := fun _ => Fin (Fintype.card _) ⊕ Bool)
      (fun j => Fin.cases (.inr false) (fun β => .inl (eι ((finProdFinEquiv.symm j).1,
        (finProdFinEquiv.symm j).2, β))) (finProdFinEquiv.symm q).2)
      (fun _ => Fin.cases (.inr true) (fun _ => .inr false) (finProdFinEquiv.symm q).2)
      (Fin.cast hpad.symm (finProdFinEquiv.symm q).1)
  refine (Synthesis.iUnion
    (fun e : Fin r => Set.range fun q : Fin (arity p) × Fin s =>
      fun x => duplicate hk bits scalar menu x e q.1 q.2)
    (fun _ => (duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1)) d).size + 2)
    fun e => ?_).mono
    Set.Subset.rfl (fun _ ⟨⟨e, i, c⟩, h⟩ => Set.mem_iUnion.mpr ⟨e, ⟨(i, c), h⟩⟩) (by simp [d])
  let g : Fin _ → BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w x =>
    candidate hk bits scalar menu x e (eι.symm w).1 (eι.symm w).2.1 (eι.symm w).2.2
  refine (Synthesis.circuit ((duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1)) d).comp
    (substituteCircuit ρ)) g fun w => hcand ⟨(e, eι.symm w), rfl⟩).mono
    Set.Subset.rfl ?_ (by simp [Nat.add_comm])
  rintro _ ⟨⟨i, c⟩, rfl⟩
  refine ⟨slot (i, c), funext fun x => Bool.eq_iff_iff.mpr ?_⟩
  let row := BitString.block (substitute ρ fun w => g w x)
  have hreal (i' c') :
      row (slot (i', c')) = Fin.cons false (candidate hk bits scalar menu x e i' c') :=
    funext fun f => by
      simp only [row, BitString.block, substitute, ρ, slot, Equiv.symm_apply_apply,
        Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
      exact Fin.cases rfl (fun _ => by simp only [Fin.cases_succ, Fin.cons_succ, Sum.elim_inl, g,
        Equiv.symm_apply_apply]) f
  simp only [Circuit.eval_comp, eval_substituteCircuit, eval_duplicateFlagsCircuit_iff,
    duplicate, decide_eq_true_iff, Function.comp_id]
  change (∃ j, j ≠ slot (i, c) ∧ row j = row (slot (i, c))) ↔ _
  refine ⟨fun ⟨j, hne, heq⟩ => ?_, fun ⟨i', c', hne, heq⟩ =>
    ⟨slot (i', c'), fun h => hne (finProdFinEquiv.injective
      (Fin.castAdd_injective _ _ (Fin.cast_injective hpad h))), by rw [hreal, hreal, heq]⟩⟩
  obtain ⟨j, rfl⟩ := (finCongr hpad).surjective j
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective j
    change row (slot (i', c')) = row (slot (i, c)) at heq
    rw [hreal, hreal] at heq
    exact ⟨i', c', fun h => hne (congrArg slot h), funext fun β => congrFun heq β.succ⟩
  | right j =>
    have h0 := congrFun heq 0
    simp only [row, BitString.block, substitute, ρ, Equiv.symm_apply_apply, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, Fin.cases_zero, Sum.elim_inr, id,
      hreal, Fin.cons_zero, Bool.true_eq_false] at h0

/-- Stage 4: a request is clean when no candidate is occupied or a duplicate. -/
private theorem synthesis_clean
    (hocc : (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
      fun x => occupied hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src)
    (hdup : (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
      fun x => duplicate hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) => fun x => clean hk bits scalar menu x q.1 q.2)
      (r * arity p * (2 * s + 2)) := by
  refine (Synthesis.family _ (fun _ => 2 * s + 2) fun ⟨e, i⟩ => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (by simp)
  exact ((Synthesis.exists_mem (s := src) univ
    (fun c x => occupied hk bits scalar menu x e i c || duplicate hk bits scalar menu x e i c)
    (fun _ => 1) fun c _ => (Synthesis.of_mem (hocc ⟨(e, i, c), rfl⟩)).or
      (Synthesis.of_mem (hdup ⟨(e, i, c), rfl⟩))).not.congr_iff
    fun x => by simp [clean, ← Bool.not_eq_true]).mono Set.Subset.rfl Set.Subset.rfl
    (by simp; omega)

/-- Stage 5: an entry succeeds when its sorted clean flags are true at position
`⌈2 ^ p / 2⌉ - 1`. -/
private theorem synthesis_success
    (hclean : (Set.range fun q : Fin r × Fin (arity p) =>
      fun x => clean hk bits scalar menu x q.1 q.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun e : Fin r => fun x => success hk bits scalar menu x e)
      (r * (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size) := by
  let j₀ : Fin (arity p) := ⟨(arity p + 1) / 2 - 1, by grind [arity_eq_two_pow]⟩
  refine (Synthesis.iUnion
    (fun e : Fin r => Set.range fun _ : Unit => fun x => success hk bits scalar menu x e)
    (fun _ => (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size) fun e => ?_).mono
    Set.Subset.rfl (fun _ ⟨e, h⟩ => Set.mem_iUnion.mpr ⟨e, ⟨(), h⟩⟩) (by simp)
  let g : Fin (arity p * 1) → BooleanFunction (2 ^ D * width D (ℓ * b) s) :=
    fun q x => clean hk bits scalar menu x e (finProdFinEquiv.symm q).1
  refine (Synthesis.circuit (bitonicSortCircuit id p false) g fun _ => hclean ⟨(e, _), rfl⟩).mono
    Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨-, rfl⟩
  refine ⟨finProdFinEquiv (j₀, 0), funext fun x => ?_⟩
  have h := congrFun
    (congrFun (eval_bitonicSortCircuit (id : Fin 1 → Fin 1) p false (fun q => g q x)) j₀) 0
  rw [show BitString.block (fun q => g q x) = fun i _ => clean hk bits scalar menu x e i from
    funext₂ fun _ _ => by simp only [BitString.block, g, Equiv.symm_apply_apply]] at h
  beta_reduce
  rw [show (bitonicSortCircuit id p false).eval interpretation (fun q => g q x)
    (finProdFinEquiv (j₀, 0)) = _ from h, Bool.eq_iff_iff, success, decide_eq_true_iff]
  refine (sort_flag_eq_true_iff (fun r : BitString 1 => r ∘ id) p
    (fun i _ => clean hk bits scalar menu x e i) j₀).trans ?_
  simp only [Function.comp_id, j₀]
  grind [arity_eq_two_pow]

/-- Stage 6: the first successful entry, from shared prefix disjunctions. -/
private theorem synthesis_chosen
    (hsucc : (Set.range fun e : Fin r => fun x => success hk bits scalar menu x e) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) (3 * r) := by
  let F : Fin r → BooleanFunction (2 ^ D * width D (ℓ * b) s) :=
    fun e x => success hk bits scalar menu x e
  refine ((Synthesis.prefixOr F fun e => hsucc ⟨e, rfl⟩).trans
    (Synthesis.family _ (fun _ => 2) fun e => ?_)).mono Set.Subset.rfl Set.Subset.rfl
    (by simp; omega)
  rcases he : e.val with _ | j
  · exact ((Synthesis.of_mem (Or.inl (hsucc ⟨e, rfl⟩))).mono Set.Subset.rfl Set.Subset.rfl
      (by omega)).congr_iff fun x => by simp [chosen, Fin.lt_def, he]
  · refine ((Synthesis.of_mem (Or.inl (hsucc ⟨e, rfl⟩))).and
      (Synthesis.of_mem (Or.inr ⟨⟨j, by omega⟩, rfl⟩)).not).congr_iff fun x => ?_
    simp only [chosen, Boolean.prefixOr, F, decide_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true, Fin.lt_def]
    grind

/-- Stage 7: the clean flag of each request for the chosen entry. -/
private theorem synthesis_flag
    (hchosen : (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) ⊆ src)
    (hclean : (Set.range fun q : Fin r × Fin (arity p) =>
      fun x => clean hk bits scalar menu x q.1 q.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun i : Fin (arity p) => fun x => flag hk bits scalar menu x i)
      (arity p * (2 * r + 1)) := by
  refine (Synthesis.family _ (fun _ => 2 * r + 1) fun i => ?_).mono Set.Subset.rfl Set.Subset.rfl
    (by simp)
  exact ((Synthesis.exists_mem (s := src) univ
    (fun e x => chosen hk bits scalar menu x e && clean hk bits scalar menu x e i)
    (fun _ => 1) fun e _ => (Synthesis.of_mem (hchosen ⟨e, rfl⟩)).and
      (Synthesis.of_mem (hclean ⟨(e, i), rfl⟩))).congr_iff
    fun x => by simp [flag]).mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)

/-- Stage 7: the candidate line of each request for the chosen entry. -/
private theorem synthesis_newLine
    (hchosen : (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) ⊆ src)
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin (arity p) × Fin s × Fin (ℓ * b) =>
        fun x => newLine hk bits scalar menu x q.1 q.2.1 q.2.2)
      (arity p * s * (ℓ * b) * (2 * r + 1)) := by
  refine (Synthesis.family _ (fun _ => 2 * r + 1) fun ⟨i, c, β⟩ => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (by simp [Nat.mul_assoc])
  exact ((Synthesis.exists_mem (s := src) univ
    (fun e x => chosen hk bits scalar menu x e && candidate hk bits scalar menu x e i c β)
    (fun _ => 1) fun e _ => (Synthesis.of_mem (hchosen ⟨e, rfl⟩)).and
      (Synthesis.of_mem (hcand ⟨(e, i, c, β), rfl⟩))).congr_iff
    fun x => by simp [newLine]).mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)

/-- Stage 8: the enriched pending records, sorted with clean records first. -/
private theorem synthesis_sortedPending (hin : inputs _ ⊆ src)
    (hflag : (Set.range fun i : Fin (arity p) => fun x => flag hk bits scalar menu x i) ⊆ src)
    (hnew : (Set.range fun q : Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => newLine hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin (arity p) × Fin (1 + width D (ℓ * b) s) =>
        fun x => sortedPending hk bits scalar menu x q.1 q.2)
      (bitonicSortCircuit (flagKey (D := D) (ℓ := ℓ) (b := b) (s := s)) p false).size := by
  let g : Fin (arity p * (1 + width D (ℓ * b) s)) →
      BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w x =>
    enriched hk bits scalar menu x (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  refine (Synthesis.circuit (bitonicSortCircuit flagKey p false) g fun w => ?_).mono
    Set.Subset.rfl ?_ le_rfl
  · obtain ⟨⟨i, f⟩, rfl⟩ := finProdFinEquiv.surjective w
    simp only [g, Equiv.symm_apply_apply]
    induction f using Fin.addCases with
    | left _ => simpa [enriched] using hflag ⟨i, rfl⟩
    | right f => induction f using Fin.addCases with
      | left _ => simpa [enriched, label] using hin ⟨_, rfl⟩
      | right f => induction f using Fin.addCases with
        | left _ => simpa [enriched, target] using hin ⟨_, rfl⟩
        | right q =>
          simpa [enriched] using
            hnew ⟨(i, (finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2), rfl⟩
  · rintro _ ⟨⟨j, f⟩, rfl⟩
    refine ⟨finProdFinEquiv (j, f), funext fun x => ?_⟩
    have h := congrFun (congrFun (eval_bitonicSortCircuit flagKey p false (fun w => g w x)) j) f
    rwa [show BitString.block (fun w => g w x) = enriched hk bits scalar menu x from
      funext₂ fun _ _ => by simp only [BitString.block, g, Equiv.symm_apply_apply]] at h

/-- The phase output is available once the sorted pending records are. -/
theorem next_mem (hin : inputs _ ⊆ src)
    (hsort : (Set.range fun q : Fin (arity p) × Fin (1 + width D (ℓ * b) s) =>
      fun x => sortedPending hk bits scalar menu x q.1 q.2) ⊆ src)
    (q : Fin (2 ^ D * width D (ℓ * b) s)) : (fun x => next hk bits scalar menu x q) ∈ src := by
  obtain ⟨⟨m, f⟩, rfl⟩ := finProdFinEquiv.surjective q
  rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩
  · simpa only [next_accepted] using hin ⟨_, rfl⟩
  · simpa only [next_pending] using hsort ⟨(j, Fin.natAdd 1 f), rfl⟩

/-- The gate budget of one phase with `2 ^ p` pending and `a` accepted records and a menu of `r`
entries: the sum of the eight stage budgets. It counts every gate, including constants. -/
def phaseCost (D L s p a r : ℕ) : ℕ :=
  r * arity p * s * L +
  48 * (r * arity p * s + a * s + 1) * (Nat.clog 2 (r * arity p * s + a * s) + 1) ^ 2 *
    (L + 1 + 1) +
  r * ((duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1))
    (Nat.clog 2 (arity p * s))).size + 2) +
  r * arity p * (2 * s + 2) +
  r * (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size +
  3 * r +
  arity p * (2 * r + 1) +
  arity p * s * L * (2 * r + 1) +
  (bitonicSortCircuit (Fin.castAdd (width D L s) : Fin 1 → Fin (1 + width D L s)) p false).size

/-- **One scheduler phase.** Some circuit computes `next` exactly, on every input, within
`phaseCost` gates; the size counts every gate, including constants. -/
theorem exists_next_circuit :
    ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
      c.Computes interpretation (next hk bits scalar menu) ∧
        c.size ≤ phaseCost D (ℓ * b) s p a r := by
  have h := ((((((((synthesis_candidate hk bits scalar menu (src := inputs _) Set.Subset.rfl
    |>.comp (synthesis_occupied hk bits scalar menu Set.subset_union_left Set.subset_union_right))
    |>.comp (synthesis_duplicate hk bits scalar menu fun _ h => by simp [h]))
    |>.comp (synthesis_clean hk bits scalar menu (fun _ h => by simp [h]) (fun _ h => by simp [h])))
    |>.comp (synthesis_success hk bits scalar menu fun _ h => by simp [h]))
    |>.comp (synthesis_chosen hk bits scalar menu fun _ h => by simp [h]))
    |>.comp (synthesis_flag hk bits scalar menu (fun _ h => by simp [h]) (fun _ h => by simp [h])))
    |>.comp (synthesis_newLine hk bits scalar menu
      (fun _ h => by simp [h]) (fun _ h => by simp [h])))
    |>.comp (synthesis_sortedPending hk bits scalar menu
      (fun _ h => by simp [h]) (fun _ h => by simp [h]) (fun _ h => by simp [h])))
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs <| h.trans <|
    Synthesis.of_subset fun _ ⟨q, hq⟩ => hq ▸ next_mem hk bits scalar menu
      (fun _ h => by simp [h]) (fun _ h => by simp [h]) q
  exact ⟨c, hc, hsize.trans (by simp [phaseCost, flagKey])⟩

end PhaseCircuit

/-! ### Gate budgets of the scheduler -/

section Cost

open BitonicSort

/-- A sort of `2 ^ p` records of width `R` by `k` key bits uses at most
`(p + 1) ^ 2 * 2 ^ p * (2 * k + 2 * R + 1)` gates. -/
theorem size_bitonicSortCircuit_le {k R : ℕ} (key : Fin k → Fin R) (p : ℕ) (ascending : Bool) :
    (bitonicSortCircuit key p ascending).size ≤ (p + 1) ^ 2 * 2 ^ p * (2 * k + 2 * R + 1) := by
  have h := four_mul_size_bitonicSortCircuit key p ascending
  have := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ p) (Nat.mul_le_mul_right (p + 1) p.le_succ))
    (show (if R = 0 then 0 else 6 * k + 6 * R + 2) ≤ 3 * (2 * k + 2 * R + 1) by split_ifs <;> omega)
  ring_nf at h this ⊢
  lia

/-- **The phase budget.** Under the menu-size bound and `s < 2 ^ b`, one phase costs at most
`16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4` gates, counting every gate. -/
theorem phaseCost_le {D L b s p a r : ℕ} (hk : a + arity p = 2 ^ D)
    (hr : arity p * r ≤ 2 ^ D * (2 + 3 * L) + 2 * arity p) (hs : s < 2 ^ b) :
    phaseCost D L s p a r ≤ 16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4 := by
  have hk1 : 1 ≤ arity p := arity_eq_two_pow p ▸ Nat.one_le_two_pow
  have hkn : arity p ≤ 2 ^ D := by omega
  have hpD : p ≤ D := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (arity_eq_two_pow p ▸ hkn)
  have hrk : r * arity p ≤ 4 * 2 ^ D * (D + L + b + 2) := by
    ring_nf at hr ⊢
    omega
  set W := D + L + b + 2
  set n := 2 ^ D
  set S := s + 1
  set k := arity p
  have hW1 : 1 ≤ W := by omega
  have hS1 : 1 ≤ S := Nat.succ_pos s
  have han : a ≤ n := by omega
  have hsS : s ≤ S := Nat.le_succ s
  have hL2 : L + 1 + 1 ≤ W := by omega
  have hLW : L ≤ W := by omega
  have hpW : p + 1 ≤ W := by omega
  have hnW : n ≤ n * W := Nat.le_mul_of_pos_right n hW1
  have hr' : r ≤ 4 * n * W := (Nat.le_mul_of_pos_right r hk1).trans hrk
  have hX : r * k * s + a * s + 1 ≤ 6 * n * S * W := by
    have : 1 ≤ n * W * S := Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow hW1) hS1
    exact (show r * k * s + a * s + 1 ≤ 4 * n * W * S + n * W * S + n * W * S by
      gcongr
      lia).trans_eq (by ring)
  have hY : Nat.clog 2 (r * k * s + a * s) + 1 ≤ 7 * W :=
    Nat.succ_le_of_lt <| (Nat.clog_le_of_le_pow (y := D + b + 4 * W) <|
      (((by gcongr : r * k * s + a * s ≤ 4 * n * W * s + n * s).trans_eq
        (by ring : _ = n * s * (4 * W + 1))).trans <|
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs.le) Nat.lt_two_pow_self).trans_eq
          (by simp only [n, ← pow_add])).trans_lt (by omega)
  have t2 : 48 * (r * k * s + a * s + 1) * (Nat.clog 2 (r * k * s + a * s) + 1) ^ 2 *
      (L + 1 + 1) ≤ 14112 * n * S * W ^ 4 :=
    (by gcongr : _ ≤ 48 * (6 * n * S * W) * (7 * W) ^ 2 * W).trans_eq (by ring)
  have t3 : r * ((duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1))
      (Nat.clog 2 (k * s))).size + 2) ≤ 264 * n * S * W ^ 4 := by
    set d := Nat.clog 2 (k * s)
    have hAd : arity d ≤ 2 * (k * s) + 1 := arity_eq_two_pow d ▸ (eq_or_ne s 0).elim
      (fun h => by simp [d, h]) fun h =>
        (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.mul_ne_zero (by omega) h)).trans (Nat.le_succ _)
    have hA : r * arity d ≤ 12 * n * W * S :=
      (((Nat.mul_le_mul_left r hAd).trans_eq (by ring : _ = 2 * (r * k) * s + r * 1)).trans
        (by gcongr : _ ≤ 2 * (4 * n * W) * S + 4 * n * W * S)).trans_eq (by ring)
    have hd1 : d + 1 ≤ W := Nat.succ_le_of_lt <|
      (Nat.clog_le_of_le_pow ((pow_add 2 D b).symm ▸ Nat.mul_le_mul hkn hs.le)).trans_lt (by omega)
    have hsts : sortTraceSize d ≤ W ^ 2 * arity d := by
      have := arity_eq_two_pow d ▸ four_mul_sortTraceSize d
      have := (Nat.mul_le_mul_right (arity d) (Nat.mul_le_mul (by omega : d ≤ W) hd1)).trans_eq
        (by ring : _ = W ^ 2 * arity d)
      omega
    have hsize : (duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1)) d).size + 2 ≤
        22 * W ^ 3 * arity d := by
      have hA1 : 1 ≤ arity d := arity_eq_two_pow d ▸ Nat.one_le_two_pow
      have hW3 : W ≤ W ^ 3 := Nat.le_self_pow (by decide) W
      have := (Nat.mul_le_mul hsts (by omega : 6 * (L + 1) + 6 * (L + 1) + 8 ≤ 12 * W)).trans_eq
        (by ring : _ = 12 * W ^ 3 * arity d)
      have := (Nat.mul_le_mul (Nat.sub_le (arity d) 1)
        (by omega : 6 * (L + 1) + 1 ≤ 6 * W ^ 3)).trans_eq (by ring : _ = 6 * W ^ 3 * arity d)
      have : 4 * arity d ≤ 4 * W ^ 3 * arity d :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 4 (Nat.pow_pos hW1))
      rw [size_duplicateFlagsCircuit]
      lia
    exact ((Nat.mul_le_mul_left r hsize).trans_eq (by ring : _ = 22 * W ^ 3 * (r * arity d))).trans
      ((Nat.mul_le_mul_left (22 * W ^ 3) hA).trans_eq (by ring))
  have hpoly : r * k * s * L + k * s * L * (2 * r + 1) +
      r * k * (2 * s + 2) + 3 * r + k * (2 * r + 1) ≤ 42 * (n * S * W ^ 2) :=
    (le_of_eq_of_le (by
      dsimp only [S]
      ring)
      (show (3 * (r * k) + k) * s * L +
          (2 * (r * k) * S + 3 * r * 1 + 2 * (r * k) * 1 + k * 1 * 1) * 1 ≤
          (13 * n * W) * S * W +
          (2 * (4 * n * W) * S + 3 * (4 * n * W) * S + 2 * (4 * n * W) * S + n * S * W) * W by
        gcongr
        lia)).trans_eq (by ring)
  have t5 : r * (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size ≤ 20 * (n * S * W ^ 3) :=
    ((Nat.mul_le_mul_left r (by simpa only [← arity_eq_two_pow] using
      size_bitonicSortCircuit_le (id : Fin 1 → Fin 1) p false : _ ≤ (p + 1) ^ 2 * k * 5)).trans_eq
        (by ring : _ = 5 * (p + 1) ^ 2 * (r * k) * 1)).trans
      ((by gcongr : _ ≤ 5 * W ^ 2 * (4 * n * W) * S).trans_eq (by ring))
  have t9 : (bitonicSortCircuit (Fin.castAdd (width D L s) : Fin 1 → Fin (1 + width D L s))
      p false).size ≤ 7 * (n * S * W ^ 3) := by
    have hR0 : 2 * 1 + 2 * (1 + width D L s) + 1 ≤ 5 * (1 * W) + 2 * (s * L) := by
      dsimp only [width]
      omega
    have hR : 2 * 1 + 2 * (1 + width D L s) + 1 ≤ 7 * (S * W) :=
      (hR0.trans (by gcongr : _ ≤ 5 * (S * W) + 2 * (S * W))).trans_eq (by ring)
    have hp2 : 2 ^ p ≤ n := arity_eq_two_pow p ▸ hkn
    exact ((size_bitonicSortCircuit_le _ p false).trans
      (by gcongr : _ ≤ W ^ 2 * n * (7 * (S * W)))).trans_eq (by ring)
  have hM2 : n * S * W ^ 2 ≤ n * S * W ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by decide))
  have hM3 : n * S * W ^ 3 ≤ n * S * W ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by decide))
  unfold phaseCost
  lia

end Cost

end Cslib.Circuits.Boolean.MassProduction.Scheduler

/-! ### Iterated halving scheduler -/

namespace Cslib.Circuits.Boolean.MassProduction

open BitString LineCode BitonicSort Scheduler

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s D : ℕ}

namespace Scheduler

/-- Some circuit computes `finalOutput` exactly, by sorting the records by label and reading every
request's line from the rank of its label, within the displayed number of gates. -/
private theorem exists_finalOutput_circuit (D L s : ℕ) :
    ∃ c : Circuit signature (2 ^ D * width D L s) (2 ^ D * (s * L)),
      c.Computes interpretation finalOutput ∧
        c.size ≤ (D + 1) ^ 2 * 2 ^ D * (2 * D + 2 * width D L s + 1) := by
  have h2 := arity_eq_two_pow D
  let g : Fin (arity D * width D L s) → BooleanFunction (2 ^ D * width D L s) := fun w x =>
    x (finProdFinEquiv (Fin.cast h2 (finProdFinEquiv.symm w).1, (finProdFinEquiv.symm w).2))
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs <|
    (Synthesis.circuit (I := interpretation) (s := inputs _)
      (bitonicSortCircuit labelBit D true) g fun _ => ⟨_, rfl⟩).mono Set.Subset.rfl
      (t' := Set.range fun q x => finalOutput (D := D) (L := L) (s := s) x q) (by
        rintro _ ⟨q, rfl⟩
        let ip := finProdFinEquiv.symm q
        let cb := finProdFinEquiv.symm ip.2
        refine ⟨finProdFinEquiv (Fin.cast h2.symm (rank ip.1), lineBit cb.1 cb.2),
          funext fun x => ?_⟩
        have h := congrFun (congrFun (eval_bitonicSortCircuit labelBit D true (fun i => g i x))
          (Fin.cast h2.symm (rank ip.1))) (lineBit cb.1 cb.2)
        rwa [show BitString.block (fun i => g i x) =
            fun j f => x (finProdFinEquiv (Fin.cast h2 j, f)) from
          funext₂ fun _ _ => by simp only [BitString.block, g, Equiv.symm_apply_apply]] at h) le_rfl
  exact ⟨c, hc,
    hsize.trans (size_bitonicSortCircuit_le (labelBit (D := D) (L := L) (s := s)) D true)⟩

/-- The phases with `2 ^ p, 2 ^ (p - 1), …, 1` pending requests accept every remaining request:
some circuit maps every good state with `2 ^ D - 2 ^ p` accepted records to a good state with all
records accepted, within `p + 1` phase budgets. -/
private theorem exists_phases_circuit (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (hmenu : ∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu)
    (hs : s < 2 ^ b) (p : ℕ) (hp : p ≤ D) :
    ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
      (∀ targets x, Good bits scalar targets (2 ^ D - arity p) x →
        Good bits scalar targets (2 ^ D) (c.eval interpretation x)) ∧
      c.size ≤ (p + 1) * (16384 * 2 ^ D * (s + 1) * (D + ℓ * b + b + 2) ^ 4) := by
  have hkD (q : ℕ) (hq : q ≤ D) : arity q ≤ 2 ^ D :=
    arity_eq_two_pow q ▸ Nat.pow_le_pow_right (by decide) hq
  have phase (q : ℕ) (hq : q ≤ D) :
      ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
        (∀ targets x, Good bits scalar targets (2 ^ D - arity q) x →
          Good bits scalar targets (2 ^ D - arity q + (arity q + 1) / 2)
            (c.eval interpretation x)) ∧
        c.size ≤ 16384 * 2 ^ D * (s + 1) * (D + ℓ * b + b + 2) ^ 4 := by
    obtain ⟨r, hr, menu, hU⟩ := hmenu (arity q) (arity_eq_two_pow q ▸ Nat.two_pow_pos q) (hkD q hq)
    have hk : 2 ^ D - arity q + arity q = 2 ^ D := Nat.sub_add_cancel (hkD q hq)
    obtain ⟨c, hc, hsize⟩ := exists_next_circuit hk bits scalar menu
    exact ⟨c, fun _ _ hx => hc _ ▸ good_next bits scalar menu hU hx,
      hsize.trans (phaseCost_le hk hr hs)⟩
  induction p with
  | zero =>
    obtain ⟨c, hc, hsize⟩ := phase 0 (Nat.zero_le D)
    have h0 : 2 ^ D - arity 0 + (arity 0 + 1) / 2 = 2 ^ D := by
      have := hkD 0 (Nat.zero_le D)
      rw [arity_eq_two_pow, pow_zero] at this ⊢
      omega
    exact ⟨c, fun targets x hx =>
      Eq.subst (motive := fun a => Good bits scalar targets a _) h0 (hc targets x hx), by lia⟩
  | succ p ih =>
    obtain ⟨c', hc', hsize'⟩ := ih (by omega)
    obtain ⟨c, hc, hsize⟩ := phase (p + 1) hp
    have h1 : arity p + arity p ≤ 2 ^ D := hkD (p + 1) hp
    have h2 : 2 ^ D - arity (p + 1) + (arity (p + 1) + 1) / 2 = 2 ^ D - arity p := by
      change 2 ^ D - (arity p + arity p) + (arity p + arity p + 1) / 2 = 2 ^ D - arity p
      omega
    exact ⟨c'.comp c, fun targets x hx =>
      Circuit.eval_comp .. ▸ hc' targets _ (h2 ▸ hc targets x hx), by rw [Circuit.size_comp]; lia⟩

end Scheduler

/-- The gate bound of the scheduler: `524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5`. -/
def schedulerBound (D ℓ b s : ℕ) : ℕ := 524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5

/-- **A near-linear scheduler circuit.** Given universal menus for every number `0 < k ≤ 2 ^ D`
of pending requests, of `r` entries with `k * r ≤ 2 ^ D * (2 + 3 ℓ b) + 2 k`, some De Morgan
circuit schedules `2 ^ D` requests: for all targets, repeated or not, it outputs in the
original order listed punctured lines through them with nonzero directions and pairwise disjoint
lines. Its size, counting every gate including constants, is at most `schedulerBound D ℓ b s`. -/
theorem exists_isScheduler (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (hmenu : ∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu) :
    ∃ c : Circuit signature (2 ^ D * (ℓ * b)) (2 ^ D * (s * (ℓ * b))),
      IsScheduler bits scalar c ∧ c.size ≤ schedulerBound D ℓ b s := by
  have hs : s < 2 ^ b :=
    (by simpa using Fintype.card_congr scalar : s = Fintype.card {c : K // c ≠ 0}) ▸
      (by simpa using Fintype.card_congr bits.toEquiv : Fintype.card K = 2 ^ b) ▸
        Fintype.card_subtype_lt (x := (0 : K)) (by simp)
  have hℓ : 0 < ℓ := by
    obtain ⟨_, -, menu, hU⟩ := hmenu 1 one_pos Nat.one_le_two_pow
    obtain ⟨e, -⟩ := hU.2 (fun _ => none) (fun _ => 0)
    by_contra h
    exact hU.1 e 0 (funext fun i => (show ℓ = 0 by omega ▸ i).elim0)
  obtain ⟨cP, hP, hPsize⟩ := exists_phases_circuit bits scalar hmenu hs D le_rfl
  obtain ⟨cF, hF, hFsize⟩ := exists_finalOutput_circuit D (ℓ * b) s
  let cI := substituteCircuit (initialSubstitution D (ℓ * b) s)
  refine ⟨cF.comp (cP.comp cI), fun targets => ?_, ?_⟩
  · have h0 : Good bits scalar targets (2 ^ D - arity D)
        (cI.eval interpretation (targetBits bits targets)) := by
      rw [eval_substituteCircuit, arity_eq_two_pow, Nat.sub_self]
      exact good_initial bits scalar targets
    obtain ⟨dirs, hne, hdisj, heq⟩ := finalOutput_eq_lineBits bits scalar (hP targets _ h0)
    exact ⟨dirs, hne, hdisj, by rw [Circuit.eval_comp, Circuit.eval_comp, hF, heq]⟩
  · set V := D + ℓ * b + 2
    have hV1 : 1 ≤ V := by omega
    have hbL : b ≤ ℓ * b := Nat.le_mul_of_pos_left b hℓ
    have hP' : cP.size ≤ 262144 * 2 ^ D * (s + 1) * V ^ 5 :=
      (hPsize.trans
        (by gcongr <;> omega : _ ≤ V * (16384 * 2 ^ D * (s + 1) * (2 * V) ^ 4))).trans_eq
        (by ring)
    have hF' : cF.size ≤ 6 * 2 ^ D * (s + 1) * V ^ 5 := by
      have hW : 2 * D + 2 * Scheduler.width D (ℓ * b) s + 1 ≤ 6 * ((s + 1) * V) :=
        ((by dsimp only [Scheduler.width]; omega : _ ≤ 4 * (1 * V) + 2 * (s * (ℓ * b))).trans
          (by gcongr <;> omega : _ ≤ 4 * ((s + 1) * V) + 2 * ((s + 1) * V))).trans_eq (by ring)
      exact ((hFsize.trans (by gcongr; omega : _ ≤ V ^ 2 * 2 ^ D * (6 * ((s + 1) * V)))).trans_eq
        (by ring : _ = 6 * 2 ^ D * (s + 1) * V ^ 3)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hV1 (by decide)))
    have h2 : 1 ≤ 2 ^ D * (s + 1) * V ^ 5 :=
      Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos s)) (Nat.pow_pos hV1)
    rw [Circuit.size_comp, Circuit.size_comp, size_substituteCircuit, schedulerBound]
    lia

end Cslib.Circuits.Boolean.MassProduction
