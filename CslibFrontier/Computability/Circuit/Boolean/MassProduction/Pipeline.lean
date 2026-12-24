/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Schedule
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Fin.Append
import Mathlib.Algebra.BigOperators.Pi

/-!
# Scheduled line recovery pipeline and composition bound

Split the inputs of `f : BooleanFunction (p + w)` into a prefix `a` of `p` bits and a suffix `z`
of `w` bits, and pack `f` into `copies` copies of a line-parity code on `K ^ ℓ` along an injection
`place` of the prefixes into copies, information points and bit positions (`Pipeline.packedBit`,
`Pipeline.codeword`, `Pipeline.resource`). Every bit of every codeword value is a Boolean function
of the suffix alone, and summing the resources along any punctured line through a request's
information point recovers `f (Fin.append a z)` (`Pipeline.sum_resource`).

The recovery circuit (`Pipeline.recoveryCircuit`) answers `t` requests in six stages:

1. metadata lookup (`Pipeline.lookupStage`, by `batchLookupCircuit`);
2. line scheduling (`Pipeline.scheduleStage`);
3. suffix scatter (`Pipeline.scatterCircuit`, by `batchOrCircuit`);
4. resource bank evaluation (`Pipeline.bankCircuit`);
5. resource bit gather (`Pipeline.gatherCircuit`, by `batchOrCircuit`);
6. parity sums along each line (`Pipeline.lineSums`).

If every function of `w` bits has a circuit of size `L`, then `t` independent copies of `f` cost
the scheduler, one circuit of size `L` per resource, and an overhead `pipelineOverhead`
(`complexity_directProduct_le_of_isScheduler`), which is quasi-linear in
`2 ^ p + t |K| + copies |K| ^ ℓ` (`pipelineOverhead_le`,
`complexity_directProduct_le_explicit_of_isScheduler`).

Sizes count all gates, constants and negations included. They bound circuit size only and do
not certify the running time of a circuit constructor.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.Pipeline.packedBit`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.codeword`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.resource`: line-code packing of a Boolean
  function.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.slotEquiv`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.slotKey`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.metaWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.stateWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.metadata`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.prefixWires`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.incidenceKey`: slot numbering, wire widths,
  prefix metadata, and incidence lookup keys.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.recoveryCircuit`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.lineSums`,
  `Cslib.Circuits.Boolean.MassProduction.Pipeline.slotResource`: the scheduled recovery circuit
  and final parity stage.
* `Cslib.Circuits.Boolean.MassProduction.pipelineOverhead`: the gates of the lookup, scatter,
  gather and decoding stages.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.Pipeline.sum_resource`: recovery along a line.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.succ_eq_two_pow`: `s + 1 = 2 ^ b`.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.lineSums_eval_recoveryCircuit`: correctness of
  scheduled recovery.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.size_recoveryCircuit`: the exact gate count.
* `Cslib.Circuits.Boolean.MassProduction.Pipeline.complexity_lineSums_le`: the cost of the sums.
* `Cslib.Circuits.Boolean.MassProduction.complexity_directProduct_le_of_isScheduler`: the
  composition bound.
* `Cslib.Circuits.Boolean.MassProduction.pipelineOverhead_le`: the closed-form estimate.
* `Cslib.Circuits.Boolean.MassProduction.complexity_directProduct_le_explicit_of_isScheduler`:
  both combined.

## References

* Adapted from MassProduction/HighRate/{BooleanRecovery,ResourceLayout,PrefixMetadata}.lean and
  MassProduction/Nonuniform/{IncidenceEvaluation,MaskedScatter,ResourceBank,ResourceGather,
  RuntimeComposition,ScheduledRecovery}.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.MassProduction.Pipeline

/-! ### Packing a Boolean function into line-parity codes -/

section Packing

open Finset LineCode

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s p w copies : ℕ}

/-- Bit `r` of the information symbol at `u` in copy `c` for the suffix `z`: the value of `f` at
the prefix placed at `(c, u, r)`, and `false` if no prefix is placed there. -/
def packedBit (C : LineCode K ℓ) (place : BitString p ↪ Fin copies × C.info × Fin b)
    (f : BooleanFunction (p + w)) (z : BitString w) (c : Fin copies) (u : Fin ℓ → K)
    (r : Fin b) : Bool :=
  decide (∃ a, let (c', u', r') := place a
    c' = c ∧ (u' : Fin ℓ → K) = u ∧ r' = r ∧ f (Fin.append a z) = true)

/-- The codeword of copy `c` for the suffix `z`, extending the packed information symbols. -/
def codeword (bits : K ≃+ BitString b) (C : LineCode K ℓ)
    (place : BitString p ↪ Fin copies × C.info × Fin b) (f : BooleanFunction (p + w))
    (z : BitString w) (c : Fin copies) : (Fin ℓ → K) → K :=
  C.extend fun u => bits.symm (packedBit C place f z c u)

/-- The resource of copy `c`, point `y` and bit `r`: bit `r` of the codeword value at `y`, as a
function of the suffix. -/
def resource (bits : K ≃+ BitString b) (C : LineCode K ℓ)
    (place : BitString p ↪ Fin copies × C.info × Fin b) (f : BooleanFunction (p + w))
    (c : Fin copies) (y : Fin ℓ → K) (r : Fin b) : BooleanFunction w :=
  fun z => bits (codeword bits C place f z c y) r

variable {C : LineCode K ℓ} {place : BitString p ↪ Fin copies × C.info × Fin b}
  {f : BooleanFunction (p + w)}

/-- The packed bit at a placed prefix is the value of `f` there. -/
private theorem packedBit_place (a : BitString p) (z : BitString w) :
    packedBit C place f z (place a).1 (place a).2.1 (place a).2.2 = f (Fin.append a z) := by
  apply Bool.eq_iff_iff.mpr
  rw [packedBit, decide_eq_true_iff]
  constructor
  · rintro ⟨a', hc, hu, hr, hf⟩
    have : place a' = place a := Prod.ext hc (Prod.ext (Subtype.ext hu) hr)
    rwa [← place.injective this]
  · exact fun hf => ⟨a, rfl, rfl, rfl, hf⟩

/-- Numbering the nonzero scalars by `scalar` sums over the punctured line. -/
theorem sum_scalar {M : Type*} [AddCommMonoid M] (scalar : Fin s ≃ {c : K // c ≠ 0})
    (g : K → M) : ∑ j, g (scalar j : K) = ∑ c ∈ (univ : Finset K).erase 0, g c := by
  rw [Finset.sum_subtype ((univ : Finset K).erase 0) (p := fun c => c ≠ 0)
    (fun c => by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) g]
  exact Equiv.sum_comp scalar (fun c => g c)

/-- **Recovery along a line.** The resources of the request `(a, z)`, at the points
`u + scalar j • v` of a punctured line through its information point `u`, sum to
`f (Fin.append a z)`. -/
theorem sum_resource (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (a : BitString p) (z : BitString w) {v : Fin ℓ → K} (hv : v ≠ 0) :
    (let (c, u, r) := place a
      ∑ j, resource bits C place f c (u + (scalar j : K) • v) r z) = f (Fin.append a z) := by
  simp only [resource]
  rw [← Finset.sum_apply, ← map_sum, sum_scalar scalar
      (fun c => codeword bits C place f z (place a).1 ((place a).2.1 + c • v)),
    codeword, C.sum_extend _ _ _ hv, C.extend_eq _ _ (place a).2.1.property,
    AddEquiv.apply_symm_apply]
  exact packedBit_place a z

section Card

variable {K : Type*}

/-- A type whose elements are the bit strings of length `b` has `2 ^ b` elements. -/
theorem card_eq_two_pow [Add K] [Fintype K] (bits : K ≃+ BitString b) :
    Fintype.card K = 2 ^ b := by
  rw [Fintype.card_congr bits.toEquiv, BitString.card]

/-- Numbering the nonzero elements by `Fin s` leaves `s + 1` elements. -/
theorem succ_eq_card [Zero K] [Fintype K] (scalar : Fin s ≃ {c : K // c ≠ 0}) :
    s + 1 = Fintype.card K := by
  classical
  have h := Fintype.card_congr scalar
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  have : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  omega

/-- The sizes agree: `s + 1 = 2 ^ b`. -/
theorem succ_eq_two_pow [Add K] [Zero K] (bits : K ≃+ BitString b)
    (scalar : Fin s ≃ {c : K // c ≠ 0}) : s + 1 = 2 ^ b := by
  let := Fintype.ofEquiv _ bits.symm.toEquiv
  exact (succ_eq_card scalar).trans (card_eq_two_pow bits)

end Card

end Packing

/-! ### The scheduled recovery circuit -/

section Circuit

open Finset BitString LineCode

/-! ### Shared OR lookup with one matching value -/

/-- If some source matches a query and every matching source carries the value `V`, the shared
OR lookup returns `V` to that query. -/
theorem block_eval_batchOrCircuit {input sources requests k v : ℕ}
    (sourceKeys : Fin sources → Fin k → Fin input ⊕ Bool)
    (sourceValues : Fin sources → Fin v → Fin input ⊕ Bool)
    (queryKeys : Fin requests → Fin k → Fin input ⊕ Bool) (x : BitString input)
    (request : Fin requests) {V : BitString v}
    (hex : ∃ source, substitute (sourceKeys source) x = substitute (queryKeys request) x)
    (hall : ∀ source, substitute (sourceKeys source) x = substitute (queryKeys request) x →
      substitute (sourceValues source) x = V) :
    BitString.block ((batchOrCircuit sourceKeys sourceValues queryKeys).eval interpretation x)
      request = V := by
  funext bit
  apply Bool.eq_iff_iff.mpr
  change (batchOrCircuit sourceKeys sourceValues queryKeys).eval interpretation x
    (finProdFinEquiv (request, bit)) = true ↔ _
  rw [eval_batchOrCircuit_iff]
  exact ⟨fun ⟨s, hk, hv⟩ => hall s hk ▸ hv, fun hV =>
    let ⟨s, hk⟩ := hex
    ⟨s, hk, (hall s hk).symm ▸ hV⟩⟩

/-! ### Encodings -/

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t p w ℓ b s copies : ℕ}

/-- Slots are numbered by a copy and the bits of a point. -/
def slotEquiv : Fin copies × BitString (ℓ * b) ≃ Fin (copies * 2 ^ (ℓ * b)) :=
  (Equiv.prodCongr (Equiv.refl _) (BitString.equivFin _)).trans finProdFinEquiv

/-- The key of a slot: its copy index followed by its point bits. -/
def slotKey (q : Fin (copies * 2 ^ (ℓ * b))) : BitString (Nat.clog 2 copies + ℓ * b) :=
  Fin.append (indexBits (slotEquiv.symm q).1) (slotEquiv.symm q).2

/-- The key of `slotEquiv (c, y)` is the binary index of `c` followed by `y`. -/
theorem slotKey_slotEquiv (c : Fin copies) (y : BitString (ℓ * b)) :
    slotKey (slotEquiv (c, y)) = Fin.append (indexBits c) y := by
  simp only [slotKey, Equiv.symm_apply_apply]

/-- The width of the metadata of a request: its target point, copy and bit position. -/
abbrev metaWidth (ℓ b copies : ℕ) : ℕ := ℓ * b + (Nat.clog 2 copies + Nat.clog 2 b)

/-- The width of the circuit state after scheduling: listed lines, metadata and the input. -/
abbrev stateWidth (t p w ℓ b s copies : ℕ) : ℕ :=
  t * (s * (ℓ * b)) + (t * metaWidth ℓ b copies + t * (p + w))

/-- Distinct slots have distinct lookup keys. -/
theorem slotKey_injective : Function.Injective (slotKey (copies := copies) (ℓ := ℓ) (b := b)) :=
  fun _ _ h => slotEquiv.symm.injective <|
    have h := Cslib.ForMathlib.Fin.append_inj.mp h
    Prod.ext (indexBits_injective h.1) h.2

/-! ### The stages -/

variable (bits : K ≃+ BitString b) (C : LineCode K ℓ)
  (place : BitString p ↪ Fin copies × C.info × Fin b)

/-- The metadata of a prefix: the bits of its information point, its copy and its bit index. -/
def metadata (a : BitString p) : BitString (metaWidth ℓ b copies) :=
  let (c, u, r) := place a
  Fin.append (pointBits bits (u : Fin ℓ → K)) (Fin.append (indexBits c) (indexBits r))

variable (t p w) in
/-- The input wires of the prefixes of the requests, as `t` consecutive blocks. -/
def prefixWires (y : Fin (t * p)) : Fin (t * (p + w)) :=
  finProdFinEquiv ((finProdFinEquiv.symm y).1, Fin.castAdd w (finProdFinEquiv.symm y).2)

/-- Stage one: look up the metadata of every prefix in one shared table, keeping the input. -/
def lookupStage (t w : ℕ) :
    Circuit signature (t * (p + w)) (t * metaWidth ℓ b copies + t * (p + w)) :=
  ((batchLookupCircuit (metadata bits C place) t).comp
      (Circuit.wiring signature (prefixWires t p w))).append (Circuit.id signature _)

variable {bits C place}

/-- Stage two: list the lines of the scheduler through the target points, keeping the state. -/
def scheduleStage (sched : Circuit signature (t * (ℓ * b)) (t * (s * (ℓ * b))))
    (p w copies : ℕ) :
    Circuit signature (t * metaWidth ℓ b copies + t * (p + w)) (stateWidth t p w ℓ b s copies) :=
  (sched.comp (Circuit.wiring signature fun y => Fin.castAdd (t * (p + w))
      (finProdFinEquiv ((finProdFinEquiv.symm y).1,
        Fin.castAdd (Nat.clog 2 copies + Nat.clog 2 b) (finProdFinEquiv.symm y).2)))).append
    (Circuit.id signature _)

variable (t p w ℓ b s copies) in
/-- The state wires of the key of incidence `(i, j)`: the copy index of request `i`, then
point `j` of its line. -/
def incidenceKey (y : Fin (t * s)) :
    Fin (Nat.clog 2 copies + ℓ * b) → Fin (stateWidth t p w ℓ b s copies) :=
  Fin.append
    (fun k => Fin.natAdd (t * (s * (ℓ * b))) (Fin.castAdd (t * (p + w))
      (finProdFinEquiv ((finProdFinEquiv.symm y).1,
        Fin.natAdd (ℓ * b) (Fin.castAdd (Nat.clog 2 b) k)))))
    (fun k => Fin.castAdd (t * metaWidth ℓ b copies + t * (p + w))
      (finProdFinEquiv ((finProdFinEquiv.symm y).1,
        finProdFinEquiv ((finProdFinEquiv.symm y).2, k))))

variable (t p w ℓ b s copies) in
/-- Stage three: every incidence sends the suffix of its request to the slot of its key. -/
def scatterCircuit :
    Circuit signature (stateWidth t p w ℓ b s copies) (copies * 2 ^ (ℓ * b) * w) :=
  batchOrCircuit (fun y => Sum.inl ∘ incidenceKey t p w ℓ b s copies y)
    (fun y k => .inl (Fin.natAdd (t * (s * (ℓ * b))) (Fin.natAdd (t * metaWidth ℓ b copies)
      (finProdFinEquiv ((finProdFinEquiv.symm y).1, Fin.natAdd p k)))))
    (fun q => Sum.inr ∘ slotKey q)

/-- Stage four: every slot runs one circuit per bit position on its suffix. -/
def bankCircuit (members : Fin (copies * 2 ^ (ℓ * b)) → Fin b → Circuit signature w 1) :
    Circuit signature (copies * 2 ^ (ℓ * b) * w) (copies * 2 ^ (ℓ * b) * b) :=
  Circuit.parallelFamily fun q => Circuit.pi (members q)

variable (t p w ℓ b s copies) in
/-- Stage five: every incidence reads the bank output at the slot of its key and the bit
position of its request. -/
def gatherCircuit :
    Circuit signature (copies * 2 ^ (ℓ * b) * b + stateWidth t p w ℓ b s copies) (t * s * 1) :=
  batchOrCircuit
    (fun y => Sum.inr ∘ Fin.append (slotKey (finProdFinEquiv.symm y).1)
      (indexBits (finProdFinEquiv.symm y).2))
    (fun y _ => .inl (Fin.castAdd _ y))
    (fun y => Sum.inl ∘ Fin.append (Fin.natAdd _ ∘ incidenceKey t p w ℓ b s copies y)
      (fun k => Fin.natAdd (copies * 2 ^ (ℓ * b) * b) (Fin.natAdd (t * (s * (ℓ * b)))
        (Fin.castAdd (t * (p + w)) (finProdFinEquiv ((finProdFinEquiv.symm y).1,
          Fin.natAdd (ℓ * b) (Fin.natAdd (Nat.clog 2 copies) k)))))))

variable (bits C place) in
/-- The scheduled recovery circuit. Output `(i, j)` is the resource bit of request `i` at point
`j` of its line. -/
def recoveryCircuit (sched : Circuit signature (t * (ℓ * b)) (t * (s * (ℓ * b))))
    (members : Fin (copies * 2 ^ (ℓ * b)) → Fin b → Circuit signature w 1) :
    Circuit signature (t * (p + w)) (t * s * 1) :=
  (gatherCircuit t p w ℓ b s copies).comp
    ((((bankCircuit members).comp (scatterCircuit t p w ℓ b s copies)).append
        (Circuit.id signature _)).comp
      ((scheduleStage sched p w copies).comp (lookupStage bits C place t w)))

/-- Every gate is counted, including the constants of the lookups. -/
theorem size_recoveryCircuit (sched : Circuit signature (t * (ℓ * b)) (t * (s * (ℓ * b))))
    (members : Fin (copies * 2 ^ (ℓ * b)) → Fin b → Circuit signature w 1) :
    (recoveryCircuit bits C place sched members).size =
      (batchLookupCircuit (metadata bits C place) t).size + sched.size +
        (scatterCircuit t p w ℓ b s copies).size + (∑ q, ∑ r, (members q r).size) +
        (gatherCircuit t p w ℓ b s copies).size := by
  simp only [circuit_simps, recoveryCircuit, lookupStage, scheduleStage, bankCircuit,
    Circuit.size_parallelFamily]
  ring

variable (t s) in
/-- Stage six, as a function: request `i` sums its `s` gathered bits. -/
def lineSums (y : BitString (t * s * 1)) (i : Fin t) : Bool :=
  ∑ j : Fin s, y (finProdFinEquiv (finProdFinEquiv (i, j), 0))

/-- Summing the gathered bits costs four gates per bit and one constant per request. -/
theorem complexity_lineSums_le : complexity interpretation (lineSums t s) ≤ t * (4 * s + 1) := by
  have h : Synthesis interpretation (inputs (t * s * 1))
      (Set.range fun i y => lineSums t s y i) (∑ _i : Fin t, ((∑ _j : Fin s, (0 + 4)) + 1)) :=
    Synthesis.family _ _ fun i => Synthesis.sum univ _ (fun _ => 0) fun j _ =>
      Synthesis.of_mem ⟨finProdFinEquiv (finProdFinEquiv (i, j), 0), rfl⟩
  obtain ⟨c, hc, hsize⟩ := h.exists_circuit_outputs
  refine (complexity_le_of_computes c hc).trans (hsize.trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Correctness -/

variable (bits C place) in
/-- The resource of slot `q` and bit position `r`. -/
def slotResource (f : BooleanFunction (p + w)) (q : Fin (copies * 2 ^ (ℓ * b))) (r : Fin b) :
    BooleanFunction w :=
  resource bits C place f (slotEquiv.symm q).1 ((pointEquiv bits).symm (slotEquiv.symm q).2) r

/-- **Correctness of scheduled recovery.** Given a scheduler and circuits for the slot resources,
the outputs of every request along its line sum to `f` at its input block. -/
theorem lineSums_eval_recoveryCircuit (scalar : Fin s ≃ {c : K // c ≠ 0})
    {sched : Circuit signature (t * (ℓ * b)) (t * (s * (ℓ * b)))}
    (hsched : IsScheduler bits scalar sched) {f : BooleanFunction (p + w)}
    {members : Fin (copies * 2 ^ (ℓ * b)) → Fin b → Circuit signature w 1}
    (hmembers : ∀ q r,
      (members q r).Computes interpretation (single (slotResource bits C place f q r)))
    (x : BitString (t * (p + w))) :
    lineSums t s ((recoveryCircuit bits C place sched members).eval interpretation x) =
      directProduct f t x := by
  funext i
  -- The requests, their targets and the scheduled lines.
  set a : Fin t → BitString p := fun i k => BitString.block x i (Fin.castAdd w k) with ha
  set z : Fin t → BitString w := fun i k => BitString.block x i (Fin.natAdd p k) with hz
  set targets : Fin t → Fin ℓ → K := fun i => ((place (a i)).2.1 : Fin ℓ → K) with htargets
  obtain ⟨dirs, hdirs, hdisj, hlines⟩ := hsched targets
  set point : Fin t → Fin s → Fin ℓ → K := fun i j => targets i + (scalar j : K) • dirs i
    with hpoint
  have hmem (i : Fin t) (j : Fin s) : point i j ∈ puncturedLine (targets i) (dirs i) :=
    mem_image_of_mem _ (mem_erase.mpr ⟨(scalar j).property, mem_univ _⟩)
  -- Stage one.
  set M := blockMap (metadata bits C place) t (x ∘ prefixWires t p w) with hM
  have hMapply (i : Fin t) (k : Fin (metaWidth ℓ b copies)) :
      M (finProdFinEquiv (i, k)) = metadata bits C place (a i) k := by
    rw [hM, blockMap_apply]
    exact congrArg (fun u => metadata bits C place u k) (funext fun _ => by
      simp only [BitString.block, prefixWires, Function.comp_apply, Equiv.symm_apply_apply, ha])
  have h1 : (lookupStage bits C place t w).eval interpretation x = Fin.append M x := by
    simp only [circuit_simps, lookupStage, eval_batchLookupCircuit]; rfl
  -- Stage two.
  set L := lineBits bits (fun j => (scalar j : K)) targets dirs with hL
  set W := Fin.append L (Fin.append M x) with hW
  have h2 : (scheduleStage sched p w copies).eval interpretation (Fin.append M x) = W := by
    simp only [circuit_simps, scheduleStage]
    rw [hW, ← hlines]
    congr 2 with y : 1
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [Function.comp_apply, Fin.append_left, hMapply, metadata,
      targetBits, blocksEquiv_symm_apply, Equiv.symm_apply_apply, htargets]
  have hLapply (i : Fin t) (j : Fin s) (k : Fin (ℓ * b)) :
      L (finProdFinEquiv (i, finProdFinEquiv (j, k))) = pointBits bits (point i j) k := by
    simp only [hL, lineBits, blocksEquiv_symm_apply, Equiv.symm_apply_apply, hpoint]
  -- Stage three.
  have hkey (i : Fin t) (j : Fin s) :
      substitute (Sum.inl ∘ incidenceKey t p w ℓ b s copies (finProdFinEquiv (i, j))) W =
        Fin.append (indexBits (place (a i)).1) (pointBits bits (point i j)) := by
    funext k
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;>
      simp only [substitute, incidenceKey, Function.comp_apply, Sum.elim_inl, hW,
        Fin.append_left, Fin.append_right, Equiv.symm_apply_apply, hMapply, hLapply, metadata]
  have hslot (q : Fin (copies * 2 ^ (ℓ * b))) :
      substitute (Sum.inr ∘ slotKey q) W = slotKey q := rfl
  set S := (scatterCircuit t p w ℓ b s copies).eval interpretation W with hS
  have hscatter (i : Fin t) (j : Fin s) :
      BitString.block S (slotEquiv ((place (a i)).1, pointBits bits (point i j))) = z i := by
    apply block_eval_batchOrCircuit
    · exact ⟨finProdFinEquiv (i, j), by rw [hkey, hslot, slotKey_slotEquiv]⟩
    · intro y hy
      obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective y
      rw [hkey, hslot, slotKey_slotEquiv, Cslib.ForMathlib.Fin.append_inj] at hy
      obtain rfl : i' = i := by_contra fun hne =>
        disjoint_left.mp (hdisj i' i hne) (hmem i' j') (pointBits_injective bits hy.2 ▸ hmem i j)
      funext k
      simp only [substitute, Sum.elim_inl, Equiv.symm_apply_apply, hW, Fin.append_right, hz]
      rfl
  -- Stage four.
  set B := (bankCircuit members).eval interpretation S with hB
  have hbank (q : Fin (copies * 2 ^ (ℓ * b))) (r : Fin b) :
      B (finProdFinEquiv (q, r)) = slotResource bits C place f q r (BitString.block S q) := by
    rw [hB, bankCircuit, Circuit.eval_parallelFamily_apply, Circuit.eval_pi]
    exact congrFun (hmembers q r _) 0
  have h3 : (((bankCircuit members).comp (scatterCircuit t p w ℓ b s copies)).append
      (Circuit.id signature _)).eval interpretation W = Fin.append B W := by
    simp only [circuit_simps]; rfl
  -- Stage five.
  have hquery (i : Fin t) (j : Fin s) :
      substitute (Sum.inl ∘ Fin.append
        (Fin.natAdd _ ∘ incidenceKey t p w ℓ b s copies (finProdFinEquiv (i, j)))
        (fun k => Fin.natAdd (copies * 2 ^ (ℓ * b) * b) (Fin.natAdd (t * (s * (ℓ * b)))
          (Fin.castAdd (t * (p + w)) (finProdFinEquiv ((finProdFinEquiv.symm
            (finProdFinEquiv (i, j))).1, Fin.natAdd (ℓ * b) (Fin.natAdd (Nat.clog 2 copies) k)))))))
        (Fin.append B W) =
      Fin.append (Fin.append (indexBits (place (a i)).1) (pointBits bits (point i j)))
        (indexBits (place (a i)).2.2) := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun _ => ?_) k
    · simpa only [substitute, Function.comp_apply, Sum.elim_inl, Fin.append_left,
        Fin.append_right] using congrFun (hkey i j) k
    · simp only [substitute, Function.comp_apply, Sum.elim_inl, Fin.append_right, hW,
        Fin.append_left, Equiv.symm_apply_apply, hMapply, metadata]
  have hgather (i : Fin t) (j : Fin s) :
      BitString.block ((gatherCircuit t p w ℓ b s copies).eval interpretation (Fin.append B W))
        (finProdFinEquiv (i, j)) =
      fun _ => resource bits C place f (place (a i)).1 (point i j) (place (a i)).2.2 (z i) := by
    apply block_eval_batchOrCircuit
    · refine ⟨finProdFinEquiv (slotEquiv ((place (a i)).1, pointBits bits (point i j)),
        (place (a i)).2.2), ?_⟩
      rw [hquery]
      change Fin.append (slotKey (finProdFinEquiv.symm (finProdFinEquiv _)).1)
        (indexBits (finProdFinEquiv.symm (finProdFinEquiv _)).2) = _
      rw [Equiv.symm_apply_apply, slotKey_slotEquiv]
    · intro y hy
      obtain ⟨⟨q, r⟩, rfl⟩ := finProdFinEquiv.surjective y
      rw [hquery] at hy
      change Fin.append (slotKey (finProdFinEquiv.symm (finProdFinEquiv (q, r))).1)
        (indexBits (finProdFinEquiv.symm (finProdFinEquiv (q, r))).2) = _ at hy
      rw [Equiv.symm_apply_apply, Cslib.ForMathlib.Fin.append_inj, ← slotKey_slotEquiv] at hy
      obtain rfl := slotKey_injective hy.1
      obtain rfl := indexBits_injective hy.2
      funext _
      simp only [substitute, Sum.elim_inl, Fin.append_left, hbank, hscatter, slotResource,
        Equiv.symm_apply_apply, pointEquiv_coe_symm_pointBits]
  simp only [circuit_simps, recoveryCircuit, h1, h2, h3]
  have hsum := sum_resource bits scalar (C := C) (place := place) (f := f) (a i) (z i) (hdirs i)
  rw [Fin.append_castAdd_natAdd] at hsum
  rw [directProduct, ← hsum]
  exact Finset.sum_congr rfl fun j _ => congrFun (hgather i j) 0

end Circuit

end Cslib.Circuits.Boolean.MassProduction.Pipeline

/-! ### Composition bound -/

namespace Cslib.Circuits.Boolean.MassProduction

open Finset Pipeline

/-- The gates of scheduled recovery beyond the scheduler and the resource circuits, for `t`
requests with `p` prefix and `w` suffix bits, `copies` codes on `K ^ ℓ` with `K` of `2 ^ b`
elements and lines of `s` points: one shared lookup of `2 ^ p` metadata entries, a scatter and a
gather between the `t * s` incidences and the `copies * 2 ^ (ℓ * b)` slots, and `t` sums of `s`
bits. -/
def pipelineOverhead (t p w ℓ b s copies : ℕ) : ℕ :=
  48 * (t + 2 ^ p) * (Nat.clog 2 (t + 2 ^ p) + 1) ^ 2 *
      (p + (ℓ * b + (Nat.clog 2 copies + Nat.clog 2 b)) + 1) +
    48 * (copies * 2 ^ (ℓ * b) + t * s + 1) *
      (Nat.clog 2 (copies * 2 ^ (ℓ * b) + t * s) + 1) ^ 2 * (Nat.clog 2 copies + ℓ * b + w + 1) +
    48 * (t * s + copies * 2 ^ (ℓ * b) * b + 1) *
      (Nat.clog 2 (t * s + copies * 2 ^ (ℓ * b) * b) + 1) ^ 2 *
      (Nat.clog 2 copies + ℓ * b + Nat.clog 2 b + 1 + 1) +
    t * (4 * s + 1)

/-- **Composition bound for scheduled line recovery.** Let `place` put every prefix of `p` bits
at a copy, an information point and a bit position of `copies` copies of a line-parity code
`C` on `K ^ ℓ`, where `bits` identifies `K` additively with the bit strings of length `b` and
`scalar` numbers its nonzero elements. Given a scheduler circuit `sched` for `t` requests and a
bound `L` on the circuit size of every function of `w` bits, `t` independent copies of any `f` on
`p + w` bits, each input block read as a prefix followed by a suffix, have circuit size at most
the size of `sched`, plus `L` for each of the `copies * |K| ^ ℓ * b` resources, plus
`pipelineOverhead t p w ℓ b s copies`. Requests may repeat, and `t` may be zero. Size counts
every gate, constants included; it does not bound the running time of a circuit constructor. -/
theorem complexity_directProduct_le_of_isScheduler
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s t p w copies L : ℕ}
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (C : LineCode K ℓ) (place : BitString p ↪ Fin copies × C.info × Fin b)
    (sched : Circuit Boolean.signature (t * (ℓ * b)) (t * (s * (ℓ * b))))
    (hsched : IsScheduler bits scalar sched)
    (hL : ∀ g : BooleanFunction w, complexity Boolean.interpretation (single g) ≤ L)
    (f : BooleanFunction (p + w)) :
    complexity Boolean.interpretation (directProduct f t) ≤
      sched.size + copies * Fintype.card K ^ ℓ * b * L + pipelineOverhead t p w ℓ b s copies := by
  choose members hmembers hsize using fun (q : Fin (copies * 2 ^ (ℓ * b))) (r : Fin b) =>
    complexity_le_iff.mp (hL (slotResource bits C place f q r))
  have hfun : directProduct f t =
      lineSums t s ∘ (recoveryCircuit bits C place sched members).eval interpretation :=
    funext fun x => (lineSums_eval_recoveryCircuit scalar hsched hmembers x).symm
  have hrecovery := complexity_le_of_computes (I := interpretation)
    (recoveryCircuit bits C place sched members) (fun _ => rfl)
  rw [size_recoveryCircuit] at hrecovery
  have hbank : ∑ q, ∑ r, (members q r).size ≤ copies * Fintype.card K ^ ℓ * b * L := by
    calc ∑ q, ∑ r, (members q r).size
        ≤ ∑ _q : Fin (copies * 2 ^ (ℓ * b)), ∑ _r : Fin b, L :=
          sum_le_sum fun q _ => sum_le_sum fun r _ => hsize q r
      _ = copies * Fintype.card K ^ ℓ * b * L := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, card_eq_two_pow bits,
            ← pow_mul, mul_comm b ℓ, mul_assoc]
  have hlookup := size_batchLookupCircuit_le (metadata bits C place) t
  simp only [metaWidth] at hlookup
  have hscatter : (scatterCircuit t p w ℓ b s copies).size ≤ _ := size_batchOrCircuit_le _ _ _
  have hgather : (gatherCircuit t p w ℓ b s copies).size ≤ _ := size_batchOrCircuit_le _ _ _
  rw [hfun]
  refine (complexity_comp_le _ _).trans ?_
  have hsums := complexity_lineSums_le (t := t) (s := s)
  unfold pipelineOverhead
  omega

/-- **Closed-form overhead.** If `s + 1 = 2 ^ b`, the field size, and `ℓ` is positive, the
overhead is at most `1444 N D ^ 4`, where `N = 2 ^ p + t (s + 1) + copies (s + 1) ^ ℓ` bounds the
numbers of table entries, incidences and slots, and `D = p + w + ℓ b + ⌊log₂ (t + copies)⌋ + 2`
bounds the key widths and sorting depths. -/
theorem pipelineOverhead_le {t p w ℓ b s copies : ℕ} (hs : s + 1 = 2 ^ b) (hℓ : 0 < ℓ) :
    pipelineOverhead t p w ℓ b s copies ≤
      1444 * (2 ^ p + t * (s + 1) + copies * (s + 1) ^ ℓ) *
        (p + w + ℓ * b + Nat.log 2 (t + copies) + 2) ^ 4 := by
  set N := 2 ^ p + t * (s + 1) + copies * (s + 1) ^ ℓ with hN
  set lam := Nat.log 2 (t + copies) with hlam
  set D := p + w + ℓ * b + lam + 2 with hD
  -- Widths of indices and logarithms.
  have hlog : t + copies < 2 ^ (lam + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hcopies : Nat.clog 2 copies ≤ lam + 1 := Nat.clog_le_of_le_pow (by omega)
  have hb : b ≤ ℓ * b := Nat.le_mul_of_pos_left b hℓ
  have hbits : Nat.clog 2 b ≤ ℓ * b :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le).trans hb
  have hslots : 2 ^ (ℓ * b) = (s + 1) ^ ℓ := by rw [hs, ← pow_mul, mul_comm]
  have hss : s < 2 ^ (ℓ * b) := (show s < 2 ^ b by omega).trans_le
    (Nat.pow_le_pow_right (by decide) hb)
  have hp : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1 : Nat.clog 2 (t + 2 ^ p) ≤ D := by
    refine (Nat.clog_le_of_le_pow (y := lam + 1 + p) ?_).trans (by omega)
    rw [pow_add]
    have ht := Nat.mul_le_mul_right (2 ^ p) (show t + 1 ≤ 2 ^ (lam + 1) by omega)
    nlinarith only [ht, Nat.mul_le_mul_left t hp]
  have hTC : copies * 2 ^ (ℓ * b) + t * s ≤ 2 ^ (lam + 1 + ℓ * b) := by
    calc copies * 2 ^ (ℓ * b) + t * s ≤ (t + copies) * 2 ^ (ℓ * b) := by
          nlinarith only [Nat.mul_le_mul_left t hss.le]
      _ ≤ 2 ^ (lam + 1) * 2 ^ (ℓ * b) := Nat.mul_le_mul_right _ hlog.le
      _ = 2 ^ (lam + 1 + ℓ * b) := (pow_add _ _ _).symm
  have h2 : Nat.clog 2 (copies * 2 ^ (ℓ * b) + t * s) ≤ D :=
    (Nat.clog_le_of_le_pow hTC).trans (by omega)
  have h3 : Nat.clog 2 (t * s + copies * 2 ^ (ℓ * b) * b) ≤ 2 * D := by
    refine (Nat.clog_le_of_le_pow (y := lam + 1 + ℓ * b + b) ?_).trans (by omega)
    have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    calc t * s + copies * 2 ^ (ℓ * b) * b
        ≤ (copies * 2 ^ (ℓ * b) + t * s) * 2 ^ b := by
          nlinarith only [Nat.mul_le_mul_left (copies * 2 ^ (ℓ * b)) hb2,
            Nat.le_mul_of_pos_right (t * s) (show 0 < 2 ^ b by positivity)]
      _ ≤ 2 ^ (lam + 1 + ℓ * b) * 2 ^ b := Nat.mul_le_mul_right _ hTC
      _ = 2 ^ (lam + 1 + ℓ * b + b) := (pow_add _ _ _).symm
  -- Record counts.
  have n1 : t + 2 ^ p ≤ N := by grind
  have n2 : copies * 2 ^ (ℓ * b) + t * s + 1 ≤ N := by
    rw [hslots]
    dsimp only [N]
    nlinarith only [hp]
  have hD2 : 2 ≤ D := by omega
  have n3 : t * s + copies * 2 ^ (ℓ * b) * b + 1 ≤ N * D := by
    nlinarith only [Nat.mul_le_mul_right D n2,
      Nat.mul_le_mul_left (copies * 2 ^ (ℓ * b)) (show b ≤ D by omega),
      Nat.mul_le_mul_left (t * s + 1) (show 1 ≤ D by omega)]
  have n4 : t * (4 * s + 1) ≤ 4 * N := by
    dsimp only [N]
    nlinarith only [Nat.zero_le t, hp, Nat.zero_le (copies * (s + 1) ^ ℓ)]
  -- Bound the four stages together, then absorb the cubic and constant terms.
  unfold pipelineOverhead
  calc
    _ ≤ 48 * N * (2 * D) ^ 2 * (2 * D) + 48 * N * (2 * D) ^ 2 * D +
        48 * (N * D) * (3 * D) ^ 2 * (2 * D) + 4 * N := by gcongr <;> omega
    _ = 576 * N * D ^ 3 + 864 * N * D ^ 4 + 4 * N := by ring
    _ ≤ 1444 * N * D ^ 4 := by
      nlinarith only [Nat.mul_le_mul_left N
        (Nat.pow_le_pow_right (show 1 ≤ D by omega) (show 3 ≤ 4 by decide)),
        Nat.le_mul_of_pos_right N (show 0 < D ^ 4 by positivity)]

/-- **Explicit composition bound.** Under the hypotheses of
`complexity_directProduct_le_of_isScheduler`, `t` independent copies of `f` have circuit size at
most the size of the scheduler, plus `L` for each of the `copies * |K| ^ ℓ * b` resources, plus
`1444 N D ^ 4`, where `N = 2 ^ p + t |K| + copies |K| ^ ℓ` and
`D = p + w + ℓ b + ⌊log₂ (t + copies)⌋ + 2`. No positivity is assumed: without requests the
bound is trivial, and a scheduler for at least one request forces `ℓ > 0`. Size counts every
gate, constants included; it does not bound the running time of a circuit constructor. -/
theorem complexity_directProduct_le_explicit_of_isScheduler
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s t p w copies L : ℕ}
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (C : LineCode K ℓ) (place : BitString p ↪ Fin copies × C.info × Fin b)
    (sched : Circuit Boolean.signature (t * (ℓ * b)) (t * (s * (ℓ * b))))
    (hsched : IsScheduler bits scalar sched)
    (hL : ∀ g : BooleanFunction w, complexity Boolean.interpretation (single g) ≤ L)
    (f : BooleanFunction (p + w)) :
    complexity Boolean.interpretation (directProduct f t) ≤
      sched.size + copies * Fintype.card K ^ ℓ * b * L +
        1444 * (2 ^ p + t * Fintype.card K + copies * Fintype.card K ^ ℓ) *
          (p + w + ℓ * b + Nat.log 2 (t + copies) + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact (complexity_le_of_computes
      (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin (0 * (p + w))))
      fun _ => funext fun i => i.elim0).trans (Nat.zero_le _)
  have hℓ : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · obtain ⟨dirs, hdirs, -⟩ := hsched fun _ => 0
      exact absurd (funext fun i => i.elim0) (hdirs ⟨0, ht⟩)
    · exact hℓ
  refine (complexity_directProduct_le_of_isScheduler bits scalar C place sched hsched hL f).trans ?_
  rw [← succ_eq_card scalar]
  exact Nat.add_le_add_left (pipelineOverhead_le (succ_eq_two_pow bits scalar) hℓ) _

end Cslib.Circuits.Boolean.MassProduction
