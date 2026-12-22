/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDemandTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Validate a refresh payload directly against numbered graph memory

The shape pass and the demand pass construct all checker inputs from the same two graph tapes.
The final bit recognizes the precise domain of the refresh decoder on arbitrary private words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission

open WordRAM PortRefresh RotationMap ShrinkVertexStep NativeIndexedPayload PlacementTable
open BundlePlan BundlePlan.NativeRegionAdmission

variable {n p r B s degree C : ℕ} {K D : Type} {I : Type*} [Fintype D] {rate : ℚ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K} {G : RotationMap (Fin (2 ^ p)) D}
  {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}

/-- Three disjoint register banks share the same graph, payload, and scratch memory. -/
def code (p B : ℕ) (table : (RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) → ℕ) : Code .exact 114 :=
  Code.followedBy (Code.followedBy NativeShape.code NativeDemandTable.code)
    (NativeAdmissionLoop.code (2 ^ p) B table)

/-- Initialize the three register banks over the common input memory. -/
@[expose] def initial (T : NativeRegionScan.Arrays) (n p r B s degree C edges W raw copies old : ℕ)
    (rate : ℚ) (mem : ℕ → ℕ) : Data 114 :=
  Data.banks (Data.banks (NativeShape.initial T copies n p r B s mem)
    (NativeDemandTable.initial n p r T.width T.route old mem).regs)
    (NativeAdmissionLoop.initial (NativeRefreshDecoder.layout old raw copies W (2 ^ p) edges
      degree s C rate) (n * 2 ^ r) mem).regs

/-- End-to-end clock, including constructing the two-sided dense width table. -/
@[expose] def time (n p r B edges : ℕ) := NativeShape.time n p r +
  (27 * (2 * (n * 2 ^ p * 2 ^ (p + r))) + 2) +
  ((NativeTableAdmission.time (2 ^ p) edges B + 41) * (n * 2 ^ r) + 2)

/-- With the port parameters fixed, the admission scan has constant setup
cost and a fixed charge for each base and suffix pair. -/
theorem time_eq (n p r B edges : ℕ) :
    time n p r B edges =
      (85 * (2 ^ p * 2 ^ p) + NativeTableAdmission.time (2 ^ p) edges B + 54) *
        (n * 2 ^ r) + 10 := by
  simp only [time, NativeShape.time, pow_add]
  ring

/-- A positive number of copies of the reference budget covers any layout
with at most that many copies of its regions. -/
theorem time_le_mul {n r n' r' u : ℕ} (p B edges : ℕ) (hu : 0 < u)
    (regions : n * 2 ^ r ≤ u * (n' * 2 ^ r')) :
    time n p r B edges ≤ u * time n' p r' B edges := by
  rw [time_eq, time_eq, Nat.mul_add, Nat.mul_left_comm u]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ regions) (Nat.le_mul_of_pos_left _ hu)

/-- Verdict register in the last bank. -/
abbrev result : Fin 114 := Fin.natAdd 46 NativeAdmissionLoop.verdict

/-- The only input reads are the actual old width and route arrays and the candidate raw payload.
One public capacity bound suffices for all candidates and all graphs of bounded width. -/
theorem exec (idx : (plan L N).RawIndex S degree rate C I) (e : D ≃ Fin (Fintype.card D))
    (T : NativeRegionScan.Arrays) (old raw copies W : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (words : (Fin n × BitString r) → Fin (2 ^ p) × D → ℕ)
    (widthAt : ∀ a, mem (T.width + (arcNumber _ _ _ a).val) = N.width a)
    (routeAt : ∀ a, mem (T.route + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (L.route a)).val)
    (rawAt : ∀ (x : Fin n × BitString r) j,
      mem (raw + (regionNumber x.1 x.2).val * (2 ^ p * Fintype.card D) +
        (arcOrder e j).val) = words x j)
    (graph : NativeRegionScan.Layout T (n * 2 ^ p * 2 ^ (p + r)))
    (payload : raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D) ≤ T.maxima)
    (maxEnd : T.maxima + n * 2 ^ r ≤ copies) (copyEnd : copies + n * 2 ^ r ≤ old)
    (bound : ∀ a, N.width a ≤ W) (degreePos : 0 < degree) (den : s * B ≠ 0)
    (cap : NativeTableAdmission.Capacity w (2 ^ p) (Fintype.card D) degree B s C
      (WireEnergyGrid.copies W B s)
      (old + (n * 2 ^ r) * (2 * (2 ^ p * 2 ^ p)))
      (raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D)) W (Finset.univ.sup fun z => (S z).bound)
      rate) :
    ∃ y, ExecWithin w (code p B (fun z => (S z).bound)) (initial T n p r B s degree C
        (Fintype.card D) W raw copies old rate mem) y (time n p r B (Fintype.card D)) ∧
      y.regs result = ((SelectionDecoder.refresh idx).read words).isSome.toNat ∧
      ∀ z, z < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ z → y.mem z = mem z := by
  let regions := Equiv.ofBijective _ (regionNumber_bijective n r)
  let R := n * 2 ^ r
  let A := n * 2 ^ p * 2 ^ (p + r)
  let oc := 2 * (2 ^ p * 2 ^ p)
  let rc := 2 ^ p * Fintype.card D
  have oldFit : Fits w (old + R * oc) := cap.spanOld.of_le (Nat.le_add_right ..)
  have endFit : Fits w (old + 2 * A) := demandSize n p r ▸ oldFit
  have copyFit := oldFit.of_le (copyEnd.trans (Nat.le_add_right ..))
  have ref₁ : T.maxima ≤ copies := (Nat.le_add_right ..).trans maxEnd
  have ref₂ : copies ≤ old := (Nat.le_add_right ..).trans copyEnd
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => den (by simp [h]))
  have valueFit := cap.width.of_le ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_right ..))
  obtain ⟨a, shape, _, counts, ext₁⟩ :=
    NativeShape.exec T copies B s W mem widthAt routeAt graph maxEnd copyFit den bound valueFit
  have low₁ (z : ℕ) (hz : z < T.maxima) := ext₁ z (.inl hz) (.inl (hz.trans_le ref₁))
  have wAt (j : Arc n (2 ^ p) (p + r)) := (low₁ _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le
    graph.width)).trans (widthAt j)
  have rAt (j : Arc n (2 ^ p) (p + r)) := (low₁ _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le
    graph.route)).trans (routeAt j)
  obtain ⟨b, scatter, ties, ext₂⟩ := NativeDemandTable.exec L N T.width T.route old a.mem wAt rAt
    (graph.width.trans (ref₁.trans ref₂)) (graph.route.trans (ref₁.trans ref₂)) endFit
  obtain ⟨c, built, view⟩ := shape.followedBy scatter rfl
  have same : c.mem = b.mem := congrArg Data.mem view
  have oldAt (x j) : c.mem (old + (regions x).val * oc + (tieOrder (2 ^ p) j).val) =
      (plan L N).blockWidth x j := by
    rw [same, Nat.add_assoc]
    have h := ties x j
    change b.mem (old + (finProdFinEquiv (regions x, tieOrder (2 ^ p) j)).val) = _ at h
    simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using h
  have countAt (x : Fin n × BitString r) :
      c.mem (copies + (regions x).val) = NativeRefreshDecoder.copies (plan L N) x B s := by
    rw [same, ext₂ _ (.inl ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le copyEnd))]
    exact counts x.1 x.2
  have rawReads (x j) : c.mem (raw + (regions x).val * rc + (arcOrder e j).val) =
      words x j := by
    have hj : (arcOrder e j).val < rc := (arcOrder e j).isLt
    have hi : (regions x).val + 1 ≤ R := (regions x).isLt
    have stop := Nat.mul_le_mul_right rc hi
    rw [Nat.succ_mul] at stop
    have below : raw + (regions x).val * rc + (arcOrder e j).val < T.maxima := by
      change raw + R * rc ≤ T.maxima at payload
      omega
    rw [same, ext₂ _ (.inl (below.trans_le (ref₁.trans ref₂))), low₁ _ below]
    exact rawAt x j
  have space (x : Fin n × BitString r) := cap.mono
    (u := NativeRefreshDecoder.copies (plan L N) x B s)
    (Nat.add_le_add_right (Nat.div_le_div_right (NativeShape.regionMaximum_le W bound x.1 x.2)) 1)
    (Nat.add_le_add_left (Nat.mul_le_mul_right oc (regions x).isLt.le) old)
    (Nat.add_le_add_left (Nat.mul_le_mul_right rc (regions x).isLt.le) raw)
  obtain ⟨d, check, dm, ok⟩ := NativeRefreshDecoder.exec idx regions e (Nat.two_pow_pos _)
    degreePos hs words old raw copies W c.mem
    oldAt rawReads countAt
    ((plan L N).blockWidth_le (fun a j => bound ((input L).edges.symm (a, j))))
    (fun _ => copyFit) space
  obtain ⟨y, run, view⟩ := built.followedBy check rfl
  have memory : y.mem = d.mem := congrArg Data.mem view
  refine ⟨y, run, (congrArg (fun t => t.regs NativeAdmissionLoop.verdict) view).trans ok, ?_⟩
  intro z hz
  rw [memory, dm, same]
  rcases hz with lo | hi
  · rw [ext₂ _ (.inl (lo.trans_le (ref₁.trans ref₂))), low₁ _ lo]
  · rw [ext₂ _ (.inr hi), ext₁ _ (.inr (maxEnd.trans (ref₂.trans ((Nat.le_add_right ..).trans hi))))
      (.inr (copyEnd.trans ((Nat.le_add_right ..).trans hi)))]

/-- A particular successful refresh selection is equivalent to reading its indices
at the addresses used by the writer. Only the raw interval must survive admission. -/
theorem read_iff_indices (idx : (plan L N).RawIndex S degree rate C I)
    (e : D ≃ Fin (Fintype.card D)) (i : I)
    {raw : ℕ} {mem after : ℕ → ℕ} {words : (Fin n × BitString r) → Fin (2 ^ p) × D → ℕ}
    (rawAt : ∀ (x : Fin n × BitString r) j,
      mem (raw + (regionNumber x.1 x.2).val * (2 ^ p * Fintype.card D) +
        (arcOrder e j).val) = words x j)
    (frame : ∀ a, raw ≤ a → a < raw + n * 2 ^ r * (2 ^ p * Fintype.card D) →
      after a = mem a) :
    (SelectionDecoder.refresh idx).read words = some i ↔
      ∀ v g (port : Fin (2 ^ p)) (edge : D),
        after (raw + ((regionNumber v g).val * (2 ^ p * Fintype.card D) +
          (port.val * Fintype.card D + (e edge).val))) =
            ((idx.rows i (v, g)).val (port, edge)) := by
  have cell (v : Fin n) (g : BitString r) (port : Fin (2 ^ p)) (edge : D) :
      after (raw + ((regionNumber v g).val * (2 ^ p * Fintype.card D) +
        (port.val * Fintype.card D + (e edge).val))) = words (v, g) (port, edge) := by
    rw [frame _ (Nat.le_add_right ..) (Nat.add_lt_add_left (index_lt v g port (e edge)) raw)]
    simpa only [arcOrder, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, finProdFinEquiv_apply_val, Nat.mul_comm (Fintype.card D),
      Nat.add_comm (e edge).val, Nat.add_assoc] using rawAt (v, g) (port, edge)
  rw [(SelectionDecoder.refresh idx).correct i words]
  simp only [cell]
  constructor
  · exact fun h v g port edge => (congrFun (congrFun h (v, g)) (port, edge)).symm
  · exact fun h => funext fun x => funext fun j => (h x.1 x.2 j.1 j.2).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission
