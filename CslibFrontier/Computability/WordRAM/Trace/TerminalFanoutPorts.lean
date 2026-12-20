/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
public import CslibFrontier.Computability.WordRAM.Trace.PairSweepSemantics
import Mathlib.Tactic.FinCases

/-!
# Terminal ports of the ordered fan-out sweep

Each original wire starts at its own third port. Serving a consumer links the current
third port to a fresh junction and leaves the junction's third port for the next consumer.
The residual upstream table therefore enumerates precisely the unmatched third ports.

## Main definitions

* `terminalFanoutPorts` selects a terminal port per wire. `packedTerminalFanoutPorts`
  places the same ports in the physical layout.

## Main results

* `unmatched_third_port_iff` identifies the surviving third ports of the raw sweep.
* `packed_unmatched_third_port_iff` characterizes the unmatched third ports after packing.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Jobs
open scoped Nat

private theorem upstream_injective_at (L : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.Injective (fun w : Fin L.wireCount => upstream L m w.val k) := by
  intro w v he
  dsimp only at he
  apply Fin.ext
  rcases upstream_last L m w.val k with ⟨ha, _⟩ | ⟨i, hi, hwi, ha, _⟩ <;>
    rcases upstream_last L m v.val k with ⟨hb, _⟩ | ⟨j, hj, hvj, hb, _⟩
  · omega
  · omega
  · omega
  · have hij : i = j := by omega
    subst j
    exact hwi.symm.trans hvj

private theorem unmatched_prefix (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (k v : ℕ) (hk : k ≤ L.count) (hv : v < L.wireCount + k) :
    (∀ i < k, upstream L m (m (L.useBase + 2 * i)) i ≠ 3 * v + 2) ↔
      ∃ w : Fin L.wireCount, upstream L m w.val k = 3 * v + 2 := by
  induction k generalizing v with
  | zero => exact ⟨fun _ => ⟨⟨v, by omega⟩, rfl⟩, fun _ _ hi => by omega⟩
  | succ k ih =>
    let w : Fin L.wireCount := ⟨m (L.useBase + 2 * k), h.wire k (by omega)⟩
    by_cases hnew : v = L.wireCount + k
    · subst v
      refine ⟨fun _ => ⟨w, by grind⟩, fun _ i hi he => ?_⟩
      have := h.wire i (by omega)
      grind
    · constructor
      · intro hopen
        obtain ⟨z, hz⟩ := (ih v (by omega) (by omega)).mp fun i hi => hopen i (by omega)
        have hdiff : m (L.useBase + 2 * k) ≠ z.val := fun he => hopen k (by omega) (he ▸ hz)
        exact ⟨z, by grind⟩
      · rintro ⟨z, hz⟩ i hi
        have hdiff : m (L.useBase + 2 * k) ≠ z.val := by grind
        have hp : upstream L m z.val k = 3 * v + 2 := by grind
        by_cases hlt : i < k
        · exact (ih v (by omega) (by omega)).mpr ⟨z, hp⟩ i hlt
        · have hei : i = k := by omega
          subst i
          intro he
          have hz' : w = z := upstream_injective_at L m k (he.trans hp.symm)
          exact hdiff (congrArg Fin.val hz')

/-- Read the distinct final upstream ports in their original wire order. -/
def terminalFanoutPorts (L : Layout) (m : ℕ → ℕ) :
    Fin L.wireCount ↪ Fin (3 * (L.wireCount + L.count)) where
  toFun w := ⟨upstream L m w.val L.count, upstream_lt L m w.val L.count w.isLt⟩
  inj' _ _ he := upstream_injective_at L m L.count (congrArg Fin.val he)

/-- The surviving port of each wire is the corresponding entry of the final upstream table. -/
@[local grind =]
theorem terminalFanoutPorts_val (L : Layout) (m : ℕ → ℕ) (w : Fin L.wireCount) :
    (terminalFanoutPorts L m w).val = upstream L m w.val L.count := by rfl

/-- A third port is unused by the physical pairs exactly when it survives in the terminal table. -/
theorem unmatched_third_port_iff (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (v : Fin (L.wireCount + L.count)) :
    (∀ p, (matchedPorts L m h p).val ≠ 3 * v.val + 2) ↔
      ∃ w : Fin L.wireCount, (terminalFanoutPorts L m w).val = 3 * v.val + 2 := by
  simp only [terminalFanoutPorts_val, ← unmatched_prefix L m h L.count v.val le_rfl v.isLt]
  refine ⟨fun hp i hi => by simpa using hp (⟨i, hi⟩, 0), fun hu ⟨i, j⟩ => ?_⟩
  have := h.inputPort i.val i.isLt
  have := hu i.val i.isLt
  fin_cases j <;> grind

/-- The terminal third port carries its original wire's bit. This uses only the
emitted pair equations and the junction truth tables, including for unused wires. -/
theorem terminalFanoutPorts_bit (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (w : Fin L.wireCount) :
    bits (terminalFanoutPorts L m w).val = bits (3 * w.val + 2) :=
  junctions_copy L m bits hp hj w.val L.count le_rfl

/-- The terminal table's unmatched ports in the native checker rectangle's numbering. -/
@[expose]
def packedTerminalFanoutPorts (L : Layout) (m : ℕ → ℕ) (program : Desc) (n : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    Fin L.wireCount ↪ Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24)) × Fin n :=
  (terminalFanoutPorts L m).trans ((rawCoordinates 3 (L.wireCount + L.count)).toEmbedding.trans
    (packedIncidenceSlot program n (L.wireCount + L.count) hn hh))

/-- The physical slots for dangling third ports are exactly the third-incidence slots
outside the actual pair tape's endpoint range. Each such slot has one original wire. -/
theorem packed_unmatched_third_port_iff (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (v : Fin (L.wireCount + L.count)) :
    packedIncidenceSlot program n _ hn hh (v, 2) ∉
      Set.range (matchedPackedPorts L m h program n hn hh) ↔
    ∃ w : Fin L.wireCount,
      packedTerminalFanoutPorts L m program n hn hh w =
        packedIncidenceSlot program n _ hn hh (v, 2) := by
  have hp : ((rawCoordinates 3 (L.wireCount + L.count)).symm (v, 2)).val = 3 * v.val + 2 := by
    have hval := rawCoordinates_val 3 (L.wireCount + L.count)
      ((rawCoordinates 3 (L.wireCount + L.count)).symm (v, 2))
    simpa only [Equiv.apply_symm_apply, Fin.val_two] using hval.symm
  have he (q : Fin (3 * (L.wireCount + L.count))) :
      packedIncidenceSlot program n (L.wireCount + L.count) hn hh
        (rawCoordinates 3 (L.wireCount + L.count) q) =
      packedIncidenceSlot program n (L.wireCount + L.count) hn hh (v, 2) ↔
        q.val = 3 * v.val + 2 := by
    rw [← hp, (packedIncidenceSlot ..).injective.eq_iff, ← Equiv.eq_symm_apply, Fin.ext_iff]
  simpa only [Set.mem_range, matchedPackedPorts, packedTerminalFanoutPorts,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, he, not_exists] using
    unmatched_third_port_iff L m h v

/-- Every terminal table entry occupies the third port of its last vertex. -/
theorem packedTerminalFanoutPorts_third (L : Layout) (m : ℕ → ℕ) (program : Desc)
    (n : ℕ) (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (w : Fin L.wireCount) :
    ∃ v : Fin (L.wireCount + L.count),
      packedTerminalFanoutPorts L m program n hn hh w =
        packedIncidenceSlot program n _ hn hh (v, 2) := by
  let q := rawCoordinates 3 (L.wireCount + L.count) (terminalFanoutPorts L m w)
  have hthird : q.2 = 2 := Fin.ext (by grind)
  exact ⟨q.1, congrArg (packedIncidenceSlot program n _ hn hh) (Prod.ext rfl hthird)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

end
