/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Quantum states embedded in larger input registers

`Cslib.Quantum.embedState` places a state on selected qubits of a larger register and fixes the
remaining qubits to a basis string. It is a linear isometry: superpositions and norms are preserved.
On a basis state it writes the basis string on the selected qubits. Any state is the corresponding
linear combination of those embedded basis states.

Running a circuit on the selected qubits commutes with this embedding
(`Cslib.Quantum.Circuit.eval_mapWires_embedState`), leaving the other qubits fixed.
Classical reversible circuits can move the embedded state by acting on each basis string
(`Cslib.Quantum.Circuit.eval_ofCodes_embedState`). Codes that avoid its qubits commute with writing
bits there (`Cslib.Quantum.GateCode.classicalRun_glue`). For a contiguous block following a
classical input, writing a basis string agrees with initializing the concatenated input word
(`Cslib.Quantum.glue_blockEmb_inputState`).

## Main definitions

* `Cslib.Quantum.embedState`: a state on selected qubits with a fixed basis string elsewhere.
* `Cslib.Quantum.tensorInputState`: tensor-product state `|x⟩ ⊗ |ψ⟩` on `n + m` qubits (input
  register `0 .. n - 1` fixed to `x` and data register `n .. n + m - 1` in state `ψ`).
* `Cslib.Quantum.parallelSelectCodes`: parallel disjoint-block circuit multiplexer with a one-hot
  Toffoli selector.

## Main results

* `Cslib.Quantum.ofFn_inputState`: the input basis state is the input word padded with zeros.
* `Cslib.Quantum.embedState_ket`: embedding a basis state writes its bits on the selected qubits.
* `Cslib.Quantum.embedState_eq_sum`: the expansion in embedded basis states.
* `Cslib.Quantum.tensorInputState_eq_embedState`, `Cslib.Quantum.norm_tensorInputState`,
  `Cslib.Quantum.tensorInputState_smul`, `Cslib.Quantum.tensorInputState_add`,
  `Cslib.Quantum.tensorInputState_sum`: `tensorInputState` as an `embedState`, its isometry
  property, and linearity in the data register.
* `Cslib.Quantum.Circuit.eval_mapWires_embedState`: running a circuit on the selected qubits
  commutes with embedding its input state.
* `Cslib.Quantum.eval_place_embedState`: placing a gate on selected qubits commutes with
  embedding its input state.
* `Cslib.Quantum.Circuit.eval_ofCodes_embedState`: a classical circuit transports an embedded state
  according to its action on basis states.
* `Cslib.Quantum.GateCode.classicalRun_glue`: classical codes away from selected qubits commute
  with writing bits on them.
* `Cslib.Quantum.isClassical_map_relabel`, `Cslib.Quantum.classicalRun_map_relabel`,
  `Cslib.Quantum.isClassical_map_shift`, `Cslib.Quantum.classicalRun_map_shift`: relabelled and
  shifted classical gate codes stay classical and act on their embedded wires or shifted block.
* `Cslib.Quantum.measureProb_embedState_accepting`, `Cslib.Quantum.acceptProb_of_width_le`:
  embedding a state along a qubit-`0`-fixing wire map, or widening a register, preserves acceptance
  probability.
* `Cslib.Quantum.measureProb_embedState`, `Cslib.Quantum.measureProb_sum_embedState`: measuring an
  embedded state, and a superposition of states embedded over strings that differ off the selected
  qubits, which measures like a mixture.
* `Cslib.Quantum.measureProb_run_flatMap_mapWires_exists`: copies of a circuit on disjoint parts
  of a register, started alike, end with some part in an event as independent repetitions do.
* `Cslib.Quantum.measureProb_disjoint_oracle_step`: single-query deferred-measurement Bernoulli
  mixture identity for a circuit on a disjoint block followed by a CNOT and a disjoint remainder.
* `Cslib.Quantum.parallelSelectCodes_eq_range`, `Cslib.Quantum.length_parallelSelectCodes`,
  `Cslib.Quantum.wellFormed_parallelSelectCodes`, `Cslib.Quantum.measureProb_parallelSelectCodes`:
  range presentation, gate count, well-formedness, and acceptance probability of the parallel
  disjoint-block circuit multiplexer.
* `Cslib.Quantum.glue_blockEmb_inputState`: initializing a block after the input concatenates words.
-/

public section

namespace Cslib.Quantum

open Finset

variable {ι : Type*} {p N : ℕ}

/-! ### Classical codes and glued bits -/

namespace GateCode

variable [Fintype ι]

/-- Bit `c` of `glue e z x`, off the qubits `e`, is bit `c` of `x`. -/
theorem readBit_glue_of_forall_ne (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {c : ℕ}
    (hc : ∀ i, (e i : ℕ) ≠ c) : readBit (glue e z x) c = readBit x c := by
  by_cases hcN : c < N
  · rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN,
      glue_of_not _ _ _ fun i h => hc i (congrArg Fin.val h)]
  · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]

/-- **Classical codes that neither write nor read the qubits `e` commute with writing bits on
them.** -/
theorem classicalRun_glue {gs : List GateCode} (e : ι ↪ Fin N)
    (ht : ∀ g ∈ gs, ∀ i, (e i : ℕ) ≠ target g) (hc : ∀ g ∈ gs, ∀ i, (e i : ℕ) ∉ controls g)
    (z : ι → Bool) (x : Fin N → Bool) :
    classicalRun gs (glue e z x) = glue e z (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons,
      ← ih (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    have hall : (controls g).all (readBit (glue e z x)) = (controls g).all (readBit x) := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.all_eq_true]
      refine forall₂_congr fun c hc' => ?_
      rw [readBit_glue_of_forall_ne e z x fun i h =>
        hc g (List.mem_cons_self ..) i (h ▸ hc')]
    refine funext_readBit fun c => ?_
    rw [readBit_classicalStep, hall]
    by_cases hce : ∃ i, (e i : ℕ) = c
    · obtain ⟨i, rfl⟩ := hce
      rw [readBit_fin, readBit_fin, glue_apply_emb, glue_apply_emb]
      simp [ht g (List.mem_cons_self ..) i]
    · push Not at hce
      rw [readBit_glue_of_forall_ne e z x hce, readBit_glue_of_forall_ne e z _ hce,
        readBit_classicalStep]

end GateCode

/-! ### States on part of a register -/

/-- The state `ψ` on the qubits `e` of an `N`-qubit register whose other qubits hold `x`. -/
@[expose]
noncomputable def embedState (e : Fin p ↪ Fin N) (x : Fin N → Bool) : Qubits p →ₗᵢ[ℂ] Qubits N where
  toFun ψ := WithLp.toLp 2 fun y => if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0
  map_add' ψ φ := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    have h : ‖(WithLp.toLp 2 fun y => if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0 :
        Qubits N)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [apply_ite (‖·‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sum_agreeOff_comp e x fun z => ‖ψ.ofLp z‖ ^ 2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem embedState_apply (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p)
    (y : Fin N → Bool) :
    (embedState e x ψ).ofLp y = if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0 :=
  rfl

/-- On a basis state, the embedding writes the basis string on the qubits `e`. -/
@[simp] theorem embedState_ket (e : Fin p ↪ Fin N) (x : Fin N → Bool) (z : Fin p → Bool) :
    embedState e x (ket z) = ket (glue e z x) := by
  ext y
  rw [embedState_apply, ket_apply, ket_apply]
  by_cases hy : AgreeOff e y x
  · simp only [hy, ↓reduceIte]
    exact if_congr ⟨fun h => h ▸ (glue_comp_of_agreeOff hy).symm,
      fun h => h.symm ▸ glue_comp e z x⟩ rfl rfl
  · simp only [hy, ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun h : y = glue e z x => (hy (h ▸ agreeOff_glue e z x)).elim).symm

theorem embedState_eq_sum (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p) :
    embedState e x ψ = ∑ z, ψ.ofLp z • ket (glue e z x) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, embedState_ket]

/-- Summing against an embedded state collapses the `N`-qubit sum to the `p`-qubit register via
`glue e · x`. -/
theorem sum_mul_embedState (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p)
    (f : (Fin N → Bool) → ℂ) :
    ∑ z : Fin N → Bool, f z * (embedState e x ψ).ofLp z =
      ∑ z : Fin p → Bool, f (glue e z x) * ψ.ofLp z := by
  calc ∑ z : Fin N → Bool, f z * (embedState e x ψ).ofLp z
      = ∑ z : Fin N → Bool,
          if AgreeOff e z x then f (glue e (z ∘ e) x) * ψ.ofLp (z ∘ e) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [embedState_apply]
        split_ifs with hz
        · rw [glue_comp_of_agreeOff hz]
        · exact mul_zero _
    _ = ∑ z : Fin p → Bool, f (glue e z x) * ψ.ofLp z :=
        sum_agreeOff_comp e x fun z => f (glue e z x) * ψ.ofLp z

/-- Running a circuit on selected qubits commutes with embedding its input state; the other
qubits retain their fixed basis string. -/
theorem Circuit.eval_mapWires_embedState (C : Circuit p) (e : Fin p ↪ Fin N)
    (x : Fin N → Bool) (ψ : Qubits p) :
    (Circuit.mapWires e C).eval (embedState e x ψ) = embedState e x (C.eval ψ) := by
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, embedState_ket]
  refine Finset.sum_congr rfl fun z _ => congrArg (ψ.ofLp z • ·) ?_
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, embedState_apply,
    Circuit.eval_ket_apply, glue_comp]
  exact if_congr ⟨(·.trans (agreeOff_glue e z x)), (·.trans (agreeOff_glue e z x).symm)⟩ rfl rfl

/-- Placing a gate `G : Gate n` on wires `e : Fin n ↪ Fin W` commutes with `embedState e s`. -/
theorem eval_place_embedState {n W : ℕ} (e : Fin n ↪ Fin W) (G : Gate n)
    (s : Fin W → Bool) (ψ : Qubits n) :
    unitaryEquiv (place e G) (embedState e s ψ) = embedState e s (unitaryEquiv G ψ) := by
  have h := Circuit.eval_mapWires_embedState [⟨n, G, Function.Embedding.refl _⟩] e s ψ
  have hG : place (Function.Embedding.refl (Fin n)) G = G := Subtype.ext <| by
    ext y x
    rw [place_apply, ite_eq_left (fun j hj => (hj ⟨j, rfl⟩).elim)]
    rfl
  simpa only [Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
    Function.Embedding.refl_trans, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
    PlacedGate.matrix, hG] using h

/-- A classical circuit mapping `|glue e z x⟩` to `|glue e' z x'⟩` for every `z` maps the state
`ψ` on the qubits `e` to `ψ` on the qubits `e'`. -/
theorem Circuit.eval_ofCodes_embedState {gs : List GateCode} (h : GateCode.IsClassical N gs)
    (e e' : Fin p ↪ Fin N) (x x' : Fin N → Bool)
    (hrun : ∀ z, GateCode.classicalRun gs (glue e z x) = glue e' z x') (ψ : Qubits p) :
    Circuit.eval (Circuit.ofCodes N gs) (embedState e x ψ) = embedState e' x' ψ := by
  rw [embedState_eq_sum, embedState_eq_sum, map_sum]
  simp only [map_smul, Circuit.eval_ofCodes_ket h, hrun]

/-- The first `n` qubits of a register hold `x` and the next `p` hold `z`: writing `z` on the block
after the input is the input state of `x ++ z`. -/
theorem glue_blockEmb_inputState {n m : ℕ} (h : n + p ≤ m) (x : List Bool) (hx : x.length = n)
    (z : Fin p → Bool) :
    glue (blockEmb n h) z (inputState m x) = inputState m (x ++ List.ofFn z) := by
  funext q
  by_cases hq : ∃ i, blockEmb n h i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb, inputState, blockEmb_apply_val, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp [hx]
  · push Not at hq
    rw [glue_of_not _ _ _ hq, inputState, inputState, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    by_cases hqn : (q : ℕ) < n
    · rw [List.getElem?_append_left (by omega)]
    · have : n + p ≤ q := by
        by_contra hlt
        exact hq ⟨q - n, by omega⟩ (Fin.ext (by simp; omega))
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

variable {m : ℕ}

/-- The input basis state as a bit string: the input word padded with zeros. -/
theorem ofFn_inputState {x : List Bool} (hx : x.length ≤ m) :
    List.ofFn (inputState m x) = x ++ List.replicate (m - x.length) false := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, inputState, List.getElem_append, List.getElem_replicate]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-! ### Relabelled and shifted classical runs and deferred-measurement decoherence -/

/-- Relabelling a well-formed classical gate list along an embedding `e` yields a well-formed
classical gate list on the target register. -/
theorem isClassical_map_relabel {W' W : ℕ} (e : Fin W' ↪ Fin W) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin W', ρ i = (e i : ℕ)) {gs : List GateCode}
    (hgs : GateCode.IsClassical W' gs) :
    GateCode.IsClassical W (gs.map (GateCode.relabel ρ)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h₁, h₂⟩ := hgs g₀ hg₀
  refine ⟨h₁, h₂.relabel (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_)⟩
  · have hq' := h₂.lt_of_mem_qubits hq
    rw [hρ ⟨q, hq'⟩]
    exact (e ⟨q, hq'⟩).isLt
  · have h₁' := h₂.lt_of_mem_qubits hq₁
    have h₂' := h₂.lt_of_mem_qubits hq₂
    rw [hρ ⟨q₁, h₁'⟩, hρ ⟨q₂, h₂'⟩] at heq
    exact congrArg Fin.val (e.injective (Fin.ext heq))

/-- Shifting a well-formed classical gate list by `o` yields a well-formed classical gate list on
any register of width at least `o + W'`. -/
theorem isClassical_map_shift {W' W o : ℕ} {gs : List GateCode} (h : o + W' ≤ W)
    (hgs : GateCode.IsClassical W' gs) : GateCode.IsClassical W (gs.map (GateCode.shift o)) :=
  isClassical_map_relabel (blockEmb o h) (· + o) (fun _ => rfl) hgs

/-- **Relabelled classical gate codes act on the embedded wires `e` and leave outside wires
unchanged.** -/
theorem classicalRun_map_relabel {W' W : ℕ} (e : Fin W' ↪ Fin W) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin W', ρ i = (e i : ℕ)) {gs : List GateCode}
    (hgs : GateCode.IsClassical W' gs) (Y : Fin W → Bool) :
    GateCode.classicalRun (gs.map (GateCode.relabel ρ)) Y =
      glue e (GateCode.classicalRun gs (Y ∘ e)) Y := by
  have hcl : GateCode.IsClassical W (gs.map (GateCode.relabel ρ)) :=
    isClassical_map_relabel e ρ hρ hgs
  have hket : ket (GateCode.classicalRun (gs.map (GateCode.relabel ρ)) Y) =
      ket (glue e (GateCode.classicalRun gs (Y ∘ e)) Y) := by
    rw [← Circuit.eval_ofCodes_ket hcl,
      Circuit.ofCodes_map_relabel e ρ hρ (fun g hg => (hgs g hg).2)]
    conv_lhs => rw [← glue_self e Y]
    rw [← embedState_ket, Circuit.eval_mapWires_embedState, Circuit.eval_ofCodes_ket hgs,
      embedState_ket]
  by_contra hne
  have h0 := congrArg (fun ψ : Qubits W =>
    ψ.ofLp (GateCode.classicalRun (gs.map (GateCode.relabel ρ)) Y)) hket
  simp only [ket_apply, ↓reduceIte, hne, one_ne_zero] at h0

/-- **Shifted classical gate codes act on the shifted block `o .. o + W' - 1` and leave outside
wires unchanged.** -/
theorem classicalRun_map_shift {W' W o : ℕ} (h : o + W' ≤ W) {gs : List GateCode}
    (hgs : GateCode.IsClassical W' gs) (Y : Fin W → Bool) :
    GateCode.classicalRun (gs.map (GateCode.shift o)) Y =
      glue (blockEmb o h) (GateCode.classicalRun gs (Y ∘ blockEmb o h)) Y :=
  classicalRun_map_relabel (blockEmb o h) (· + o) (fun _ => rfl) hgs Y

/-- Complement embedding of `blockEmb o ho : Fin m ↪ Fin N` onto the remaining `N - m` qubits. -/
private def blockComplEmb (o : ℕ) (ho : o + m ≤ N) : Fin (N - m) ↪ Fin N :=
  ⟨fun j => if h : j.val < o then ⟨j.val, by omega⟩ else ⟨j.val + m, by omega⟩,
    fun a b h => Fin.ext <| by
      have hv := congrArg Fin.val h
      dsimp only at hv
      by_cases ha : a.val < o <;> by_cases hb : b.val < o <;>
        simp only [ha, hb, ↓reduceDIte] at hv <;> omega⟩

private theorem mem_range_blockComplEmb {o : ℕ} (ho : o + m ≤ N) (q : Fin N) :
    (∃ j, blockComplEmb o ho j = q) ↔ q.val < o ∨ o + m ≤ q.val := by
  have hval (j : Fin (N - m)) :
      (blockComplEmb o ho j).val = if j.val < o then j.val else j.val + m := by
    change (if h : j.val < o then (⟨j.val, by omega⟩ : Fin N) else ⟨j.val + m, by omega⟩).val = _
    split_ifs <;> rfl
  refine ⟨fun ⟨j, hj⟩ => by
      have hv := (congrArg Fin.val hj).symm.trans (hval j)
      split_ifs at hv <;> omega, ?_⟩
  rintro (hq | hq)
  · exact ⟨⟨q.val, by omega⟩, Fin.ext (by rw [hval, ite_eq_left hq])⟩
  · exact ⟨⟨q.val - m, by omega⟩,
      Fin.ext (by rw [hval, ite_eq_right (by dsimp; omega)]; dsimp; omega)⟩

private theorem agreeOff_blockComplEmb {o : ℕ} (ho : o + m ≤ N) (Y Z : Fin N → Bool) :
    AgreeOff (blockComplEmb o ho) Y Z ↔ Y ∘ blockEmb o ho = Z ∘ blockEmb o ho := by
  refine ⟨fun h => funext fun i => h (blockEmb o ho i) fun j hj => ?_, fun h q hq => ?_⟩
  · have := (mem_range_blockComplEmb ho (blockEmb o ho i)).mp ⟨j, hj⟩
    simp at this
    omega
  · have hnot : ¬(q.val < o ∨ o + m ≤ q.val) := fun h' =>
      let ⟨j, hj⟩ := (mem_range_blockComplEmb ho q).mpr h'
      hq j hj
    exact (show q = blockEmb o ho ⟨q.val - o, by omega⟩ from Fin.ext (by simp; omega)) ▸
      congrFun h ⟨q.val - o, by omega⟩

/-- A circuit whose gates only touch wires in the range of `e` factors through
`Circuit.mapWires`. -/
private theorem exists_mapWires_of_mem_range (e : Fin p ↪ Fin N) {C : Circuit N}
    (hC : ∀ pg ∈ C, ∀ k, ∃ j, e j = pg.wires k) :
    ∃ C' : Circuit p, Circuit.mapWires e C' = C := by
  induction C with
  | nil => exact ⟨[], rfl⟩
  | cons pg C ih =>
    obtain ⟨C', rfl⟩ := ih fun g hg => hC g (List.mem_cons_of_mem _ hg)
    rcases pg with ⟨arity, gate, wires⟩
    have hpg := hC ⟨arity, gate, wires⟩ List.mem_cons_self
    let w : Fin arity ↪ Fin p := ⟨fun k => (hpg k).choose, fun k₁ k₂ h =>
      wires.injective ((hpg k₁).choose_spec.symm.trans
        ((congrArg e h).trans (hpg k₂).choose_spec))⟩
    refine ⟨⟨arity, gate, w⟩ :: C', congrArg (· :: _) ?_⟩
    simp only [PlacedGate.mapWires]
    congr 1
    exact Function.Embedding.ext fun k => (hpg k).choose_spec

/-- Embedding a state along an embedding that fixes qubit `0` preserves acceptance probability. -/
theorem measureProb_embedState_accepting (hp : 0 < p) (hN : 0 < N)
    (e : Fin p ↪ Fin N) (he0 : e ⟨0, hp⟩ = ⟨0, hN⟩) (x : Fin N → Bool) (ψ : Qubits p) :
    measureProb (embedState e x ψ) (accepting N) = measureProb ψ (accepting p) := by
  have hacc (y : Fin N → Bool) : y ∈ accepting N ↔ y ∘ e ∈ accepting p := by
    rw [mem_accepting hN, mem_accepting hp, Function.comp_apply, he0]
  have hsum {w : ℕ} (f : (Fin w → Bool) → ℝ) :
      ∑ y ∈ accepting w, f y = ∑ y : Fin w → Bool, if y ∈ accepting w then f y else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [measureProb, measureProb, hsum, hsum]
  refine (sum_congr rfl fun y _ => ?_).trans (sum_agreeOff_comp e x _)
  rw [embedState_apply, if_congr (hacc y) rfl rfl]
  split_ifs <;> simp

/-- **Measuring an embedded state**: the outcomes `S` have the probability of the outcomes on the
selected qubits that, completed by `x` on the other qubits, lie in `S`. -/
theorem measureProb_embedState (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p)
    (S : Finset (Fin N → Bool)) :
    measureProb (embedState e x ψ) S = measureProb ψ (univ.filter fun z => glue e z x ∈ S) := by
  rw [measureProb, measureProb, sum_filter, ← sum_agreeOff_comp e x,
    ← sum_subset (subset_univ S) fun y _ hy => ?_]
  · refine sum_congr rfl fun y hy => ?_
    rw [embedState_apply]
    split_ifs with h h'
    · rfl
    · exact absurd ((glue_comp_of_agreeOff h).symm ▸ hy) h'
    · simp
  · split_ifs with h h'
    · exact absurd ((glue_comp_of_agreeOff h) ▸ h') hy
    · rfl
    · rfl

/-- **Embeddings over different fixed strings measure like a mixture.** If the strings `x k`
pairwise differ off the qubits `e`, the states `embedState e (x k) (ψ k)` have disjoint supports,
and the outcomes `S` of their superposition with amplitudes `c k` have the sum of their
probabilities weighted by `‖c k‖ ^ 2`. -/
theorem measureProb_sum_embedState {κ : Type*} [Fintype κ] (e : Fin p ↪ Fin N)
    (x : κ → Fin N → Bool) (hx : ∀ k k', AgreeOff e (x k) (x k') → k = k') (c : κ → ℂ)
    (ψ : κ → Qubits p) (S : Finset (Fin N → Bool)) :
    measureProb (∑ k, c k • embedState e (x k) (ψ k)) S =
      ∑ k, ‖c k‖ ^ 2 * measureProb (embedState e (x k) (ψ k)) S := by
  simp only [measureProb, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    embedState_apply]
  by_cases h : ∃ k, AgreeOff e y (x k)
  · obtain ⟨k, hk⟩ := h
    have hne (k' : κ) (hk' : k' ≠ k) : ¬ AgreeOff e y (x k') := fun h' =>
      hk' (hx k' k fun j hj => (h' j hj).symm.trans (hk j hj))
    rw [sum_eq_single k (fun k' _ hk' => by rw [ite_eq_right (hne k' hk'), mul_zero]) (by simp),
      sum_eq_single k (fun k' _ hk' => by simp [hne k' hk']) (by simp), ite_eq_left hk, norm_mul,
      mul_pow]
  · push Not at h
    simp [h]

/-- **Independent repetitions.** Copies of a circuit `C` on pairwise disjoint parts `e j` of a
register, each part starting on `z`, end with some part's outcome in `S` with probability
`1 - (1 - p) ^ k`, where `p` is the probability that one run of `C` on `z` ends in `S`. -/
theorem measureProb_run_flatMap_mapWires_exists {k : ℕ} (C : Circuit m)
    (e : Fin k → Fin m ↪ Fin N) (he : ∀ j j', j ≠ j' → ∀ i i', e j i ≠ e j' i')
    (X : Fin N → Bool) (z : Fin m → Bool) (hX : ∀ j, X ∘ e j = z) (S : Finset (Fin m → Bool)) :
    measureProb (Circuit.run ((List.finRange k).flatMap fun j => (C.mapWires (e j))) X)
        (univ.filter fun Y => ∃ j, Y ∘ e j ∈ S) =
      1 - (1 - measureProb (Circuit.run C z) S) ^ k := by
  classical
  set ψ := Circuit.run ((List.finRange k).flatMap fun j => (C.mapWires (e j))) X
  set a := (Circuit.run C z).ofLp
  -- the copies together sit on the pairs `(j, i)`
  let E : Fin k × Fin m ↪ Fin N := ⟨fun q => e q.1 q.2, fun q q' h => by
    have h : e q.1 q.2 = e q'.1 q'.2 := h
    by_cases hq : q.1 = q'.1
    · rw [hq] at h
      exact Prod.ext hq ((e q'.1).injective h)
    · exact absurd h (he _ _ hq _ _)⟩
  have hamp (Y : Fin N → Bool) :
      ‖ψ.ofLp Y‖ ^ 2 = if AgreeOff E Y X then ∏ j, ‖a (Y ∘ e j)‖ ^ 2 else 0 := by
    rw [show ψ.ofLp Y = _ from Circuit.eval_ket_apply _ _ _,
      Circuit.matrix_flatMap_mapWires_indexed _ e (fun _ => C)
        ((List.nodup_finRange k).imp fun hne => he _ _ hne)]
    by_cases hA : AgreeOff E Y X
    · rw [ite_eq_left (fun q hq => hA q fun ⟨j, i⟩ => hq j (List.mem_finRange j) i),
        ite_eq_left hA, ← Fin.prod_univ_def, norm_prod, ← prod_pow]
      refine prod_congr rfl fun j _ => ?_
      rw [hX j]
      exact congrArg (‖·‖ ^ 2) (Circuit.eval_ket_apply _ _ _).symm
    · rw [ite_eq_right (fun h => hA fun q hq => h q fun j _ i => hq (j, i)), ite_eq_right hA]
      simp
  -- no copy ends in `S`
  have hnone : measureProb ψ (univ.filter fun Y => ∀ j, Y ∘ e j ∉ S) =
      (1 - measureProb (Circuit.run C z) S) ^ k := by
    have hone : 1 - measureProb (Circuit.run C z) S = ∑ u ∈ univ.filter (· ∉ S), ‖a u‖ ^ 2 := by
      rw [← one_pow 2, ← Circuit.norm_run C z, ← measureProb_univ, measureProb, measureProb,
        ← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter,
        add_sub_cancel_left]
    rw [hone, ← Fin.prod_const, sum_filter, Fintype.prod_sum, measureProb, sum_filter]
    refine Eq.trans ?_ ((sum_agreeOff_comp E X fun u => ∏ j,
      if (fun i => u (j, i)) ∉ S then ‖a fun i => u (j, i)‖ ^ 2 else 0).trans
      (Fintype.sum_equiv (Equiv.curry (Fin k) (Fin m) Bool) _ _ fun u => rfl))
    refine sum_congr rfl fun Y _ => ?_
    rw [hamp]
    by_cases hA : AgreeOff E Y X
    · rw [prod_ite_zero]
      simp only [hA, ite_true, mem_univ, true_implies]
      rfl
    · simp [hA]
  have htot := measureProb_univ ψ
  rw [Circuit.norm_run, one_pow] at htot
  rw [← hnone, ← htot, measureProb, measureProb, measureProb,
    ← sum_filter_add_sum_filter_not univ fun Y => ∃ j, Y ∘ e j ∈ S]
  simp only [not_exists, add_sub_cancel_right]

/-- Widening a register preserves the acceptance probability of a well-formed gate-code circuit. -/
theorem acceptProb_of_width_le {w₁ w₂ : ℕ} (h1 : 0 < w₁) (hle : w₁ ≤ w₂)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₁) (u : List Bool) :
    acceptProb w₂ gs u = acceptProb w₁ gs u := by
  have h0 : 0 + w₁ ≤ w₂ := by omega
  have hmap : Circuit.ofCodes w₂ gs =
      Circuit.mapWires (blockEmb 0 h0) (Circuit.ofCodes w₁ gs) := by
    have h := Circuit.ofCodes_map_shift h0 hgs
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  rw [acceptProb, acceptProb, Circuit.run, Circuit.run, hmap]
  conv_lhs => rw [← glue_self (blockEmb 0 h0) (inputState w₂ u)]
  rw [← embedState_ket, Circuit.eval_mapWires_embedState]
  exact measureProb_embedState_accepting h1 (by omega) (blockEmb 0 h0) rfl _ _

/-- Bernoulli mixture identity for a circuit `rest` disjoint from `o .. o + m - 1` (`0 < o`)
acting after a unit local state `φ` entangled with branch basis strings `XT`, `XF`. -/
private theorem measureProb_disjoint_bernoulli {o : ℕ} (hm : 0 < m) (ho0 : 0 < o)
    (ho : o + m ≤ N) {rest : List GateCode}
    (hrest_disj : ∀ g ∈ rest, ∀ q ∈ g.qubits, q < o ∨ o + m ≤ q)
    (XT XF : Fin N → Bool) (φ : Qubits m) (hφ : ‖φ‖ = 1) :
    measureProb (Circuit.eval (Circuit.ofCodes N rest)
        (∑ u : Fin m → Bool, φ.ofLp u •
          ket (glue (blockEmb o ho) u (if u ⟨0, hm⟩ then XT else XF)))) (accepting N) =
      measureProb φ (accepting m) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket XT)) (accepting N) +
      (1 - measureProb φ (accepting m)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket XF)) (accepting N) := by
  set e := blockEmb o ho
  set e' := blockComplEmb o ho
  obtain ⟨C', hC'⟩ :=
    exists_mapWires_of_mem_range e' (C := Circuit.ofCodes N rest) fun pg hpg k => by
      obtain ⟨g, hg, hto⟩ := List.mem_filterMap.mp hpg
      exact (mem_range_blockComplEmb ho _).mpr
        (hrest_disj g hg _ (GateCode.mem_qubits_toPlacedGate? hto k))
  have heval (Z : Fin N → Bool) :
      Circuit.eval (Circuit.ofCodes N rest) (ket Z) = embedState e' Z (C'.eval (ket (Z ∘ e'))) := by
    rw [← hC']
    conv_lhs => rw [← glue_self e' Z, ← embedState_ket]
    exact Circuit.eval_mapWires_embedState C' e' Z (ket (Z ∘ e'))
  set ψ : Bool → Qubits (N - m) := fun b => C'.eval (ket ((if b then XT else XF) ∘ e'))
  have hcomp (u : Fin m → Bool) :
      glue e u (if u ⟨0, hm⟩ then XT else XF) ∘ e' = (if u ⟨0, hm⟩ then XT else XF) ∘ e' :=
    funext fun j => glue_of_not e _ _ fun i h => by
      have := (mem_range_blockComplEmb ho (e i)).mp ⟨j, h.symm⟩
      simp [e] at this
      omega
  have hpt (Y : Fin N → Bool) :
      ‖(Circuit.eval (Circuit.ofCodes N rest)
          (∑ u : Fin m → Bool,
            φ.ofLp u • ket (glue e u (if u ⟨0, hm⟩ then XT else XF)))).ofLp Y‖ ^ 2 =
        ∑ u : Fin m → Bool, ‖φ.ofLp u‖ ^ 2 *
          ‖(embedState e' (glue e u XT) (ψ (u ⟨0, hm⟩))).ofLp Y‖ ^ 2 := by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, heval, hcomp,
      embedState_apply, e, e', ψ, agreeOff_blockComplEmb, glue_comp, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ↓reduceIte, norm_mul, mul_pow, apply_ite (‖·‖ ^ 2), norm_zero,
      zero_pow two_ne_zero]
  have hmp := measureProb_embedState_accepting (by omega) (by omega) e'
    (show e' ⟨0, by omega⟩ = ⟨0, by omega⟩ from dite_eq_left ho0)
  rw [measureProb, sum_congr rfl fun Y _ => hpt Y, sum_comm]
  simp_rw [← mul_sum]
  change ∑ u : Fin m → Bool, ‖φ.ofLp u‖ ^ 2 *
      measureProb (embedState e' (glue e u XT) (ψ (u ⟨0, hm⟩))) (accepting N) = _
  simp_rw [hmp]
  have hpart (b : Bool) (S : Finset (Fin m → Bool)) (hS : ∀ u ∈ S, u ⟨0, hm⟩ = b) :
      ∑ u ∈ S, ‖φ.ofLp u‖ ^ 2 * measureProb (ψ (u ⟨0, hm⟩)) (accepting (N - m)) =
        measureProb φ S * measureProb (ψ b) (accepting (N - m)) := by
    rw [measureProb, sum_mul]
    exact sum_congr rfl fun u hu => by rw [hS u hu]
  rw [← sum_add_sum_compl (accepting m),
    hpart true _ fun u hu => (mem_accepting hm).mp hu,
    hpart false _ fun u hu => Bool.eq_false_iff.mpr (mt (mem_accepting hm).mpr (mem_compl.mp hu)),
    measureProb_compl, hφ, one_pow, heval XT, heval XF, hmp, hmp]
  rfl

/-- **Single-query deferred-measurement decoherence identity**: running a well-formed circuit `gs`
on a disjoint block `o .. o + m - 1`, copying its answer qubit `o` into a fresh `|0⟩` wire `dst`
via CNOT, and running a subsequent circuit `rest` that never touches `o .. o + m - 1` yields the
exact Bernoulli mixture `p * P(rest | dst = true) + (1 - p) * P(rest | dst = false)`. -/
theorem measureProb_disjoint_oracle_step {o dst : ℕ} {gs rest : List GateCode}
    (hm : 0 < m) (ho0 : 0 < o) (ho : o + m ≤ N) (hdst : dst < N)
    (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hrest_disj : ∀ g ∈ rest, ∀ q ∈ g.qubits, q < o ∨ o + m ≤ q)
    (X : Fin N → Bool) (hXdst : X ⟨dst, hdst⟩ = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (gs.map (GateCode.shift o) ++ ⟨false, dst, [o]⟩ :: rest)) (ket X)) (accepting N) =
      measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest)
          (ket (Function.update X ⟨dst, hdst⟩ true))) (accepting N) +
      (1 - measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
  rw [show gs.map (GateCode.shift o) ++ ⟨false, dst, [o]⟩ :: rest =
      gs.map (GateCode.shift o) ++ [⟨false, dst, [o]⟩] ++ rest by simp,
    Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.ofCodes_map_shift ho hgs]
  set φ_out : Qubits m := Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)
  have hX : ket X = embedState (blockEmb o ho) X (ket (X ∘ blockEmb o ho)) := by
    rw [embedState_ket, glue_self]
  rw [show Circuit.eval ((Circuit.ofCodes m gs).mapWires (blockEmb o ho)) (ket X) =
      embedState (blockEmb o ho) X φ_out from
    hX ▸ Circuit.eval_mapWires_embedState (Circuit.ofCodes m gs) (blockEmb o ho) X _]
  by_cases hdst_in : o ≤ dst ∧ dst < o + m
  · have hcnot_map : Circuit.ofCodes N [⟨false, dst, [o]⟩] =
        (Circuit.ofCodes m [⟨false, dst - o, [0]⟩]).mapWires (blockEmb o ho) := by
      by_cases hEq : dst = o
      · subst hEq
        simp [Circuit.ofCodes, GateCode.toPlacedGate?, Circuit.mapWires]
      · have hsh : GateCode.shift o ⟨false, dst - o, [0]⟩ = ⟨false, dst, [o]⟩ := by
          simp [GateCode.shift, GateCode.relabel, Nat.sub_add_cancel hdst_in.1]
        simpa [hsh] using Circuit.ofCodes_map_shift ho (gs := [⟨false, dst - o, [0]⟩])
          (by simpa using GateCode.wellFormed_cnot (by omega) hm (by omega))
    have hconst (φ : Qubits m) (hφ : ‖φ‖ = 1) :
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (embedState (blockEmb o ho) X φ))
          (accepting N) =
          measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
      simpa only [ite_self, ← embedState_eq_sum, ← add_mul, add_sub_cancel, one_mul] using
        measureProb_disjoint_bernoulli hm ho0 ho hrest_disj X X φ hφ
    have hR : ket (Function.update X ⟨dst, hdst⟩ true) =
        embedState (blockEmb o ho) X
          (ket (Function.update X ⟨dst, hdst⟩ true ∘ blockEmb o ho)) := by
      rw [embedState_ket, glue_comp_of_agreeOff fun j hj => Function.update_of_ne (fun h =>
        hj ⟨dst - o, by omega⟩ (Fin.ext (by simp [h, Nat.sub_add_cancel hdst_in.1]))) _ _]
    rw [hcnot_map, Circuit.eval_mapWires_embedState,
      hconst _ (by rw [LinearIsometryEquiv.norm_map, Circuit.norm_run]),
      hR, hconst _ (norm_ket _), ← add_mul, add_sub_cancel, one_mul]
  · have hne_dst (i : Fin m) (h : blockEmb o ho i = ⟨dst, hdst⟩) : False := by
      have := congrArg Fin.val h
      simp at this
      omega
    have hcnot_cl : GateCode.IsClassical N [⟨false, dst, [o]⟩] :=
      List.forall_mem_singleton.mpr ⟨rfl, GateCode.wellFormed_cnot hdst (by omega) (by omega)⟩
    have hcnot_u (u : Fin m → Bool) :
        Circuit.eval (Circuit.ofCodes N [⟨false, dst, [o]⟩]) (ket (glue (blockEmb o ho) u X)) =
          ket (glue (blockEmb o ho) u
            (if u ⟨0, hm⟩ then Function.update X ⟨dst, hdst⟩ true else X)) := by
      rw [Circuit.eval_ofCodes_ket hcnot_cl]
      congr 1
      have hread_o : readBit (glue (blockEmb o ho) u X) o = u ⟨0, hm⟩ := by
        rw [readBit_of_lt _ (by omega), show (⟨o, by omega⟩ : Fin N) = blockEmb o ho ⟨0, hm⟩ from
          Fin.ext (by simp), glue_apply_emb]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      simp only [GateCode.classicalStep, hdst,
        ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, hread_o,
        glue_of_not _ _ _ hne_dst, hXdst, Bool.false_xor, glue_update_of_not _ _ _ hne_dst]
      cases u ⟨0, hm⟩
      · rw [ite_eq_right Bool.false_ne_true, Function.update_eq_self_iff.mpr hXdst.symm]
      · rfl
    rw [embedState_eq_sum, map_sum]
    simp only [map_smul, hcnot_u]
    exact measureProb_disjoint_bernoulli hm ho0 ho hrest_disj
      (Function.update X ⟨dst, hdst⟩ true) X φ_out (Circuit.norm_run _ _)

/-- Running `swapCodes a` moves bit `a` into qubit `0`, so the resulting basis state is accepting
iff bit `a` of `X` was `true`. -/
theorem mem_accepting_classicalRun_swapCodes {N a : ℕ} (ha0 : 0 < a) (ha : a < N)
    (X : Fin N → Bool) :
    GateCode.classicalRun (GateCode.swapCodes a) X ∈ accepting N ↔ readBit X a = true := by
  rw [mem_accepting (by omega),
    ← readBit_fin (GateCode.classicalRun (GateCode.swapCodes a) X) ⟨0, by omega⟩,
    GateCode.readBit_classicalRun_swapCodes ha0 ha]

/-- Gate codes for the parallel disjoint-block circuit multiplexer: runs `gs 0, …, gs (n - 1)` on
contiguous blocks `blk0 + ℓ * W .. blk0 + (ℓ + 1) * W - 1`, XORs the selected block's answer qubit
into `outW` controlled by `flag ℓ`, and swaps `outW` into qubit `0`. -/
def parallelSelectCodes (n W blk0 outW : ℕ) (flag : ℕ → ℕ) (gs : Fin n → List GateCode) :
    List GateCode :=
  ((List.finRange n).flatMap fun ℓ => (gs ℓ).map (GateCode.shift (blk0 + ℓ.val * W))) ++
    (((List.range n).map fun ℓ => ⟨false, outW, [flag ℓ, blk0 + ℓ * W]⟩) ++
      GateCode.swapCodes outW)

/-- Range-indexed presentation of `parallelSelectCodes` when the block circuits depend only on the
underlying natural index `ℓ`. -/
theorem parallelSelectCodes_eq_range (n W blk0 outW : ℕ) (flag : ℕ → ℕ)
    (gs : ℕ → List GateCode) :
    parallelSelectCodes n W blk0 outW flag (fun ℓ => gs ℓ.val) =
      ((List.range n).flatMap fun ℓ => (gs ℓ).map (GateCode.shift (blk0 + ℓ * W))) ++
        (((List.range n).map fun ℓ => ⟨false, outW, [flag ℓ, blk0 + ℓ * W]⟩) ++
          GateCode.swapCodes outW) := by
  have hrange : (List.finRange n).map Fin.val = List.range n := by
    simp
  rw [parallelSelectCodes, ← hrange, List.flatMap_map]

/-- Exact gate count of `parallelSelectCodes`. -/
theorem length_parallelSelectCodes (n W blk0 outW : ℕ) (flag : ℕ → ℕ)
    (gs : Fin n → List GateCode) :
    (parallelSelectCodes n W blk0 outW flag gs).length =
      (∑ ℓ : Fin n, (gs ℓ).length) + n + 3 := by
  simp [parallelSelectCodes, List.length_flatMap, Fin.sum_univ_def, GateCode.swapCodes,
    GateCode.length_swapWireCodes, Nat.add_assoc]

private theorem isClassical_parallelSelectTail {n W blk0 outW N : ℕ} (hW : 0 < W)
    (hout_blk : outW < blk0) (hN : blk0 + n * W ≤ N)
    {flag : ℕ → ℕ} (hflag_blk : ∀ ℓ < n, flag ℓ < blk0) (hflag_ne : ∀ ℓ < n, flag ℓ ≠ outW) :
    GateCode.IsClassical N ((List.range n).map fun ℓ => ⟨false, outW, [flag ℓ, blk0 + ℓ * W]⟩) := by
  intro g hg
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hg
  have hℓn := List.mem_range.mp hℓ
  have : ℓ * W + W ≤ n * W := Nat.succ_mul ℓ W ▸ Nat.mul_le_mul_right W hℓn
  have := hflag_blk ℓ hℓn
  exact ⟨rfl, GateCode.wellFormed_toffoli (by omega) (by omega) (by omega)
    (hflag_ne ℓ hℓn).symm (by omega) (by omega)⟩

/-- `parallelSelectCodes` is well-formed on `N` qubits whenever each block circuit `gs ℓ` is
well-formed on `W` qubits and the flags, `outW`, and `n` contiguous `W`-qubit blocks are disjoint
below `N`. -/
theorem wellFormed_parallelSelectCodes {n W blk0 outW N : ℕ} (hW : 0 < W) (hout0 : 0 < outW)
    (hout_blk : outW < blk0) (hN : blk0 + n * W ≤ N)
    {flag : ℕ → ℕ} (hflag_blk : ∀ ℓ < n, flag ℓ < blk0) (hflag_ne : ∀ ℓ < n, flag ℓ ≠ outW)
    {gs : Fin n → List GateCode} (hgs : ∀ ℓ, ∀ g ∈ gs ℓ, g.WellFormed W) :
    ∀ g ∈ parallelSelectCodes n W blk0 outW flag gs, g.WellFormed N := fun g hg => by
  simp only [parallelSelectCodes, List.mem_append] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨ℓ, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have : ℓ.val * W + W ≤ n * W := Nat.succ_mul ℓ.val W ▸ Nat.mul_le_mul_right W ℓ.isLt
    exact (hgs ℓ g₀ hg₀).shift (by omega)
  · exact (isClassical_parallelSelectTail hW hout_blk hN hflag_blk hflag_ne g hg).2
  · exact (GateCode.isClassical_swapCodes hout0 (by omega) g hg).2

/-- **Parallel disjoint-block circuit multiplexer**: running `parallelSelectCodes` accepts with
probability `0` when `sel = none` and with the acceptance probability of block `ℓ₀` when
`sel = some ℓ₀`. -/
theorem measureProb_parallelSelectCodes {n W blk0 outW N : ℕ} (hW : 0 < W) (hout0 : 0 < outW)
    (hout_blk : outW < blk0) (hN : blk0 + n * W ≤ N)
    {flag : ℕ → ℕ} (hflag_blk : ∀ ℓ < n, flag ℓ < blk0) (hflag_ne : ∀ ℓ < n, flag ℓ ≠ outW)
    {gs : Fin n → List GateCode} (hgs : ∀ ℓ, ∀ g ∈ gs ℓ, g.WellFormed W)
    (X : Fin N → Bool) (hXout : readBit X outW = false)
    (sel : Option (Fin n))
    (hXflag : ∀ ℓ < n, readBit X (flag ℓ) = decide (sel.map Fin.val = some ℓ)) :
    measureProb (Circuit.eval (Circuit.ofCodes N (parallelSelectCodes n W blk0 outW flag gs))
        (ket X)) (accepting N) =
      sel.elim 0 fun ℓ₀ =>
        measureProb (Circuit.run (Circuit.ofCodes W (gs ℓ₀))
          (X ∘ blockEmb (blk0 + ℓ₀.val * W) (by
            have : (ℓ₀.val + 1) * W ≤ n * W := Nat.mul_le_mul_right W ℓ₀.isLt
            rw [Nat.succ_mul] at this
            omega))) (accepting W) := by
  have hoff_end (ℓ : Fin n) : blk0 + ℓ.val * W + W ≤ N := by
    have : ℓ.val * W + W ≤ n * W := Nat.succ_mul ℓ.val W ▸ Nat.mul_le_mul_right W ℓ.isLt
    omega
  let blkEmb (ℓ : Fin n) : Fin W ↪ Fin N := blockEmb (blk0 + ℓ.val * W) (hoff_end ℓ)
  have hblk_inj {ℓ₁ ℓ₂ : Fin n} {i₁ i₂ : Fin W} (h : blkEmb ℓ₁ i₁ = blkEmb ℓ₂ i₂) :
      ℓ₁ = ℓ₂ ∧ i₁ = i₂ := by
    have hv : i₁.val + (blk0 + ℓ₁.val * W) = i₂.val + (blk0 + ℓ₂.val * W) := congrArg Fin.val h
    have ⟨h1, h2⟩ := Nat.mul_add_inj_right i₁.isLt i₂.isLt
      (show ℓ₁.val * W + i₁.val = ℓ₂.val * W + i₂.val by omega)
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  let blks : Fin n × Fin W ↪ Fin N :=
    ⟨fun p => blkEmb p.1 p.2, fun _ _ h => let ⟨h1, h2⟩ := hblk_inj h; Prod.ext h1 h2⟩
  set parCodes : List GateCode :=
    (List.finRange n).flatMap fun ℓ => (gs ℓ).map (GateCode.shift (blk0 + ℓ.val * W))
  set selT : List GateCode := (List.range n).map fun ℓ => ⟨false, outW, [flag ℓ, blk0 + ℓ * W]⟩
  have hselT_cl : GateCode.IsClassical N selT :=
    isClassical_parallelSelectTail hW hout_blk hN hflag_blk hflag_ne
  let φ : Fin n → Qubits W := fun ℓ => Circuit.run (Circuit.ofCodes W (gs ℓ)) (X ∘ blkEmb ℓ)
  have hnorm (Y : Fin N → Bool) :
      ‖(Circuit.eval (Circuit.ofCodes N parCodes) (ket X)).ofLp Y‖ ^ 2 =
        if AgreeOff blks Y X then ∏ ℓ : Fin n, ‖(φ ℓ).ofLp (Y ∘ blkEmb ℓ)‖ ^ 2 else 0 := by
    rw [Circuit.eval_ket_apply, (Circuit.ofCodes_flatMap ..).trans
      (List.flatMap_congr fun ℓ _ => Circuit.ofCodes_map_shift (hoff_end ℓ) (hgs ℓ)),
      Circuit.matrix_flatMap_mapWires_indexed _ blkEmb _
        ((List.nodup_finRange n).imp fun hne _ _ h => hne (hblk_inj h).1)]
    by_cases hA : AgreeOff blks Y X
    · rw [ite_eq_left (fun q hq => hA q fun ⟨ℓ, i⟩ => hq ℓ (List.mem_finRange ℓ) i),
        ite_eq_left hA, ← Fin.prod_univ_def, norm_prod, ← prod_pow]
      exact prod_congr rfl fun ℓ _ => congrArg (‖·‖ ^ 2) (Circuit.eval_ket_apply _ _ _).symm
    · rw [ite_eq_right (fun h => hA fun q hq => h q fun ℓ _ i => hq (ℓ, i)), ite_eq_right hA]
      simp
  have hsel_acc (Y : Fin N → Bool) (hY : AgreeOff blks Y X) :
      GateCode.classicalRun (selT ++ GateCode.swapCodes outW) Y ∈ accepting N ↔
        sel.elim False fun ℓ₀ => (Y ∘ blkEmb ℓ₀) ∈ accepting W := by
    have hYpre (p : ℕ) (hp : p < blk0) : readBit Y p = readBit X p := by
      rw [readBit_of_lt Y (by omega), readBit_of_lt X (by omega)]
      exact hY ⟨p, by omega⟩ fun ⟨ℓ, i⟩ h => by
        have hv : i.val + (blk0 + ℓ.val * W) = p := congrArg Fin.val h
        omega
    rw [GateCode.classicalRun_append, mem_accepting_classicalRun_swapCodes hout0 (by omega),
      GateCode.readBit_classicalRun_of_forall_notMem hselT_cl (fun _ hg _ hg' => by
        rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hg' with ⟨ℓ', hℓ', rfl⟩
        have hfne := hflag_ne ℓ' (List.mem_range.mp hℓ')
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega),
      List.foldl_map, hYpre outW hout_blk, hXout,
      List.foldl_ext _ (fun b ℓ => b ^^ (readBit X (flag ℓ) && readBit Y (blk0 + ℓ * W))) _
        fun b ℓ hℓ => by simp [hYpre (flag ℓ) (hflag_blk ℓ (List.mem_range.mp hℓ))]]
    cases sel with
    | none =>
      rw [GateCode.foldl_xor_range n n _ false fun ℓ hℓ _ => by simp [hXflag ℓ hℓ]]
      simp
    | some ℓ₀ =>
      have hend := hoff_end ℓ₀
      rw [GateCode.foldl_xor_range n ℓ₀.val _ false fun ℓ hℓ hne => by
        simp [hXflag ℓ hℓ, Ne.symm hne], Option.elim_some, mem_accepting hW]
      simpa [ℓ₀.isLt, hXflag ℓ₀.val ℓ₀.isLt,
        readBit_of_lt Y (show blk0 + ℓ₀.val * W < N by omega)] using
        congrArg Y (Fin.ext (by simp [blkEmb]))
  rw [show parallelSelectCodes n W blk0 outW flag gs = parCodes ++ (selT ++ GateCode.swapCodes outW)
      from rfl, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes
      (GateCode.IsClassical.append.mpr ⟨hselT_cl, GateCode.isClassical_swapCodes hout0 (by omega)⟩)]
  simp only [hnorm]
  cases sel with
  | none =>
    exact sum_eq_zero fun Y _ => by
      by_cases hY : AgreeOff blks Y X
      · simp [hsel_acc Y hY]
      · simp [hY]
  | some ℓ₀ =>
    let G (ℓ : Fin n) (v : Fin W → Bool) : ℝ :=
      if ℓ = ℓ₀ ∧ v ∉ accepting W then 0 else ‖(φ ℓ).ofLp v‖ ^ 2
    let H (z : Fin n × Fin W → Bool) : ℝ := ∏ ℓ : Fin n, G ℓ fun i => z (ℓ, i)
    trans ∑ Y : Fin N → Bool, if AgreeOff blks Y X then H (Y ∘ blks) else 0
    · refine sum_congr rfl fun Y _ => ?_
      by_cases hY : AgreeOff blks Y X
      · simp only [hY, ↓reduceIte, hsel_acc Y hY, Option.elim_some]
        change _ = ∏ ℓ : Fin n, G ℓ (Y ∘ blkEmb ℓ)
        by_cases hz : (Y ∘ blkEmb ℓ₀) ∈ accepting W
        · rw [ite_eq_left hz]
          exact prod_congr rfl fun ℓ _ => by by_cases h : ℓ = ℓ₀ <;> simp [G, h, hz]
        · rw [ite_eq_right hz, prod_eq_zero (mem_univ ℓ₀) (by simp [G, hz])]
      · simp [hY]
    rw [sum_agreeOff_comp blks X H,
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin W) Bool) H (fun z => ∏ ℓ : Fin n, G ℓ (z ℓ))
        (fun _ => rfl),
      ← Fintype.prod_sum G,
      prod_eq_single ℓ₀ (fun ℓ _ hne => by
        simpa [G, hne, measureProb, φ, Circuit.norm_run] using measureProb_univ (φ ℓ))
        (fun h => absurd (mem_univ ℓ₀) h)]
    simp only [G, true_and, ite_not, ← sum_filter, filter_mem_eq_inter, univ_inter,
      Option.elim_some, measureProb, φ, blkEmb]

/-- Tensor-product state `|x⟩ ⊗ |ψ⟩` on `n + m` qubits (input register `0 .. n - 1` in basis
state `|x⟩`, data register `n .. n + m - 1` in state `ψ`). -/
@[expose] noncomputable def tensorInputState {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m) :
    Qubits (n + m) :=
  WithLp.toLp 2 fun u =>
    if u ∘ blockEmb 0 (by omega) = x then
      ψ.ofLp (u ∘ blockEmb n le_rfl)
    else 0

/-- `tensorInputState x ψ` is `embedState` on the data block `n .. n + m - 1` with the input
register fixed to `x`. -/
theorem tensorInputState_eq_embedState {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m) :
    tensorInputState x ψ =
      embedState (blockEmb n le_rfl) (glue (blockEmb 0 (by omega)) x (fun _ => false)) ψ := by
  ext u
  rw [embedState_apply]
  dsimp only [tensorInputState]
  refine if_congr ⟨fun h q hq => ?_, fun h => funext fun i => ?_⟩ rfl rfl
  · have hqn : q.val < n := by
      by_contra hge
      exact hq ⟨q.val - n, by omega⟩ (Fin.ext (by simp only [blockEmb_apply_val]; omega))
    have hqe : q = blockEmb (m := n) 0 (by omega) ⟨q.val, hqn⟩ :=
      Fin.ext (by simp only [blockEmb_apply_val, add_zero])
    rw [hqe, glue_apply_emb]
    exact congrFun h ⟨q.val, hqn⟩
  · have hnot : ∀ j : Fin m, blockEmb n le_rfl j ≠ blockEmb (m := n) 0 (by omega) i :=
      fun j hj => by
        have hv := congrArg Fin.val hj
        simp only [blockEmb_apply_val, add_zero] at hv
        omega
    simpa only [Function.comp_apply, glue_apply_emb] using h (blockEmb 0 (by omega) i) hnot

/-- `tensorInputState x` is an isometry: `‖|x⟩ ⊗ |ψ⟩‖ = ‖ψ‖`. -/
theorem norm_tensorInputState {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m) :
    ‖tensorInputState x ψ‖ = ‖ψ‖ := by
  rw [tensorInputState_eq_embedState, LinearIsometry.norm_map]

/-- `tensorInputState x` is scalar-linear in the data state. -/
theorem tensorInputState_smul {n m : ℕ} (x : Fin n → Bool) (c : ℂ) (ψ : Qubits m) :
    tensorInputState x (c • ψ) = c • tensorInputState x ψ := by
  rw [tensorInputState_eq_embedState, map_smul, ← tensorInputState_eq_embedState]

/-- `tensorInputState x` is additive in the data state. -/
theorem tensorInputState_add {n m : ℕ} (x : Fin n → Bool) (ψ₁ ψ₂ : Qubits m) :
    tensorInputState x (ψ₁ + ψ₂) = tensorInputState x ψ₁ + tensorInputState x ψ₂ := by
  rw [tensorInputState_eq_embedState, map_add, ← tensorInputState_eq_embedState,
    ← tensorInputState_eq_embedState]

/-- `tensorInputState x` preserves finite sums in the data state. -/
theorem tensorInputState_sum {n m : ℕ} {κ : Type*} (s : Finset κ) (x : Fin n → Bool)
    (f : κ → Qubits m) :
    tensorInputState x (∑ k ∈ s, f k) = ∑ k ∈ s, tensorInputState x (f k) := by
  simp_rw [tensorInputState_eq_embedState, map_sum]

end Cslib.Quantum
