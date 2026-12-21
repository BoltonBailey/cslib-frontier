/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOrderedBundleTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcKeyCache
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcSort
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedBundleTable

/-!
# Constructing the ordered shrinking fibers directly from graph memory

Run the graph enumerator and native stable counting sort, compute the comparison
keys in the same heap, then scatter the original ordinals by their physical
ranks. The final memory contains the ordered thick wires followed by the CD
motifs of each bundle.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered

open WordRAM ShrinkVertexStep

/-- Registers used by the gather, score cache, and ordered scatter. -/
abbrev Registers (k : ℕ) := NativeKeySort.Registers 34 k + 34 + 21

/-- Only five arguments of the ordered scatter need initialization. -/
def scatterRegs (table cache len total output : ℕ) : Fin 21 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, table, cache, len, total, output, 0, 0, 0, 0, 0, 0]

/-- Public address and size arguments of the three passes, with the actual input graph memory. -/
def initial (k : ℕ) (T : Tables) (n j r base : ℕ) (mem : ℕ → ℕ) : Data (Registers k) :=
  let src := arcCount n j r
  let dst := bundleCount n j r
  let table := base + 2 * src + dst
  let cache := table + 2 * src
  let start := NativeArc.initial T j r 0 src base mem
  let gather := NativeKeySort.initial k src dst base start
  Data.banks (gather.banks (NativeArc.initial T j r 0 src cache mem).regs)
    (scatterRegs table cache (bundleStride j) src (cache + src))

/-- A fixed native program materializes the weighted order from four graph arrays alone.
The quadratic dependence on one bundle's bounded size contributes a single factor of
the stride to the total arc count. -/
theorem exists_builder : ∃ (k C : ℕ) (program : Code .exact (Registers k)),
    ∀ {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)
      (mem : ℕ → ℕ),
      let src := arcCount n j r
      let dst := bundleCount n j r
      let len := bundleStride j
      let output := base + 2 * src + dst + 2 * src + src
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      Fits w (2 ^ shrinkBits j r) → Fits w (output + src) →
      ∃ y, ExecWithin w program (initial k T n j r base mem) y
          (C * (src + dst + 1) + (59 * src + 2) + ((13 * len + 24) * src + 5)) ∧
        (∀ z < base, y.mem z = mem z) ∧
        ∀ (v : Fin dst) (h : Fin len), y.mem (output + (v.val * len + h.val)) =
          (step.orderedAt v h).val.val := by
  obtain ⟨k, C, sort, sorting⟩ := NativeArcSort.exists_builder
  refine ⟨k, C, (sort.followedBy NativeKeyCache.scan).followedBy code, ?_⟩
  intro n j r out w base A B T step mem src dst len output hm alloc graph span fit
  let table := base + 2 * src + dst
  let cache := table + 2 * src
  have endFit : Fits w (cache + src + src) := fit
  have before : base ≤ cache := by dsimp [cache, table]; omega
  have room := endFit.of_le (show cache ≤ _ by omega)
  have enough := endFit.of_le (show 2 * src ≤ _ by omega)
  obtain ⟨a, runA, atTable, _, frameA, _, lists⟩ := sorting T step mem hm alloc graph span room
  have old := graph.of_agree alloc (fun z hz => frameA z (.inl hz))
  have allocated := alloc.mono before
  let middle := NativeArc.initial T j r 0 src cache a.mem
  obtain ⟨b, runB, _, cached, frameB⟩ := NativeKeyCache.scan_exec step middle rfl
    (NativeArcRows.initial_layout T j r src cache a.mem) allocated old
      enough (endFit.of_le (by omega))
  let regs := (NativeArc.initial T j r 0 src cache mem).regs
  have stage : ExecWithin w NativeKeyCache.scan ⟨regs, a.mem⟩ b (59 * src + 2) := runB
  obtain ⟨combined, first, view⟩ := runA.followedBy stage rfl
  have same : combined.mem = b.mem := congrArg Data.mem view
  let args := scatterRegs table cache len src output
  let last : Data 21 := ⟨args, combined.mem⟩
  have total : dst * len = src := bundle_table_size n j r
  have bits := Nat.one_le_two_pow (n := j)
  have two : Fits w 2 := span.of_le ((show 2 ≤ shrinkBits j r by unfold shrinkBits; omega).trans
    Nat.lt_two_pow_self.le)
  have records (v : Fin dst) (h : Fin len) : last.mem (table + 2 * (v.val * len + h.val) + 1) =
      (sourceAt step.arcGroup step.card_arcGroup v h).val.val := by
    have bound : v.val * len + len ≤ src := by
      simpa only [← total, Nat.succ_mul] using Nat.mul_le_mul_right len v.isLt
    have lt : table + 2 * (v.val * len + h.val) + 1 < cache := by
      have hh : h.val < len := h.isLt
      dsimp only [cache]; omega
    apply (congrFun same _).trans ((frameB _ (.inl lt)).trans ?_)
    change a.mem (table + 2 * (v.val * len + h.val) + 1) = _
    rw [← (show a.regs NativeKeySort.output = table from atTable)]
    exact lists v h
  have key (u : Fin src) : last.mem (cache + u.val) = step.recordComparison (step.arcGroup u) u :=
    (congrFun same _).trans (cached u)
  have scatter := exec step (w := w) (table := table) (cache := cache) (base := output) last
  dsimp only at scatter
  change dst * len = src at total
  change Fits w (output + src) at endFit
  have lenEq : bundleCount n j r * bundleStride j = src := total
  rw [lenEq] at scatter
  obtain ⟨z, runC, values, keep⟩ := scatter rfl rfl rfl rfl rfl records key
    (by change cache ≤ cache + src; omega) (by exact le_rfl) endFit two
  obtain ⟨y, run, finalView⟩ := first.followedBy runC rfl
  have ym : y.mem = z.mem := congrArg Data.mem finalView
  refine ⟨y, run, ?_, fun v h => (congrFun ym _).trans (values v h)⟩
  intro k hk
  have oldCache : k < cache := hk.trans_le before
  have oldOut : k < output := oldCache.trans_le (Nat.le_add_right cache src)
  exact (congrFun ym _).trans ((keep k (.inl oldOut)).trans ((congrFun same k).trans
    ((frameB k (.inl oldCache)).trans (frameA k (.inl hk)))))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered
