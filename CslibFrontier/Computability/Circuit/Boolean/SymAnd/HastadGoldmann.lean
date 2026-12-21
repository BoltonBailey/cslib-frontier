/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Discriminator
import Mathlib.Tactic.Positivity

/-!
# Håstad–Goldmann NOF-to-circuit bridges and `NOF.gip` lower bounds

Generic `k`-party product-type Håstad–Goldmann [HastadGoldmann1991] bridges from number-on-forehead
(NOF) communication complexity and discrepancy to bounded-bottom-fan-in depth-two and depth-three
symmetric and majority circuits, together with their Babai–Nisan–Szegedy [BabaiNisanSzegedy1992]
instantiations on the `k`-party generalized inner product `NOF.gip`:

1. **Product-type circuit models (`SymAnyGateOn`, `MajOfAnyGateOn`, `MajOfSymAnyGateOn`):**
   Parameterized by an arbitrary `k`-party forehead type family `X : Fin k → Type u` (specializing
   to `SymAnyGate k m`, `MajOfAnyGate k m`, and `MajOfSymAnyGate k m` when `X _ = BitString m`).
   Every `MajOfAnyGateOn X` embeds into a `SymAnyGateOn X` of `gateCount =
   topWeightL1` (`MajOfAnyGateOn.toSymAnyGateOn`, defined noncomputably via `Fintype.equivFin`),
   so `MajOfSymAnyGateOn` subsumes
   `MAJ ∘ MAJ ∘ ANY_{k-1}`. Every canonical `SymAnd (Fin k × β)` of fan-in `< k` over any
   per-player bit encoding `enc : ∀ i, X i → (β → Bool)` embeds into `SymAnyGateOn X` of the same
   size (`exists_symAnyGateOn_of_symAnd`).

2. **Deterministic NOF protocol simulation (`ecomplexityFun_symAnyGateOn_le`):**
   Every `s`-gate `SymAnyGateOn X` compiles to a deterministic `k`-party NOF protocol of
   depth at most `(k - 1) * Nat.clog 2 (s + 1) + 1`. For `NOF.gip` (`k ≥ 1`), this yields
   `2 * m ≤ 4 ^ k * ((k - 1) * Nat.clog 2 (s + 1) + 1)` (`two_mul_le_four_pow_mul_symAny_gip`,
   `two_mul_le_four_pow_mul_symAnd_gip`).

3. **Cylinder-intersection correlation bounds and signed-top NOF discrepancy bridge:**
   For any distribution `ν : PMF (∀ i, X i)` and Boolean function `f : (∀ i, X i) → Bool`, every
   player-free gate has indicator correlation at most `NOF.discrepancy ν f`
   (`abs_sum_pmf_signVal_mul_viewGate_le`), and every `s`-gate `SymAnyGateOn X` partitions its
   accepting set into `(s + 1) ^ (k - 1)` disjoint cylinder intersections, bounding its correlation
   by `(s + 1) ^ (k - 1) * NOF.discrepancy ν f` (`abs_sum_pmf_signVal_mul_symAnyOn_le`). Pairing
   these bounds with the signed-top high-agreement discriminator lemma yields the generic
   discrepancy lower-bound bridge `1 ≤ (16 * W * M_fac + 8) * disc_unif(f)`
   (`one_le_mul_discrepancy_of_nof_corr_bound`), specializing directly to `MAJ ∘ ANY_{k-1}`
   (`one_le_mul_discrepancy_majOfAnyOn_approx`) and `MAJ ∘ SYM ∘ ANY_{k-1}`
   (`one_le_mul_discrepancy_majOfSymAnyOn_approx`) on any finite product domain.

4. **`NOF.gip` exponential lower bounds (`MAJ ∘ ANY_{k-1}`, `MAJ ∘ SYM ∘ ANY_{k-1}`):**
   Combining `one_le_mul_discrepancy_of_nof_corr_bound` with `NOF.discrepancy_gip_pow_le` yields
   `two_mul_le_four_pow_mul_majOfAny_gip_approx` and
   `two_mul_le_four_pow_mul_majOfSymAny_gip_approx`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnyGateOn`, `Cslib.Circuits.Boolean.SymAnyGate`:
  `SYM ∘ ANY_{k-1}` circuits on `∀ i : Fin k, X i` and `Fin k → BitString m`.
* `Cslib.Circuits.Boolean.MajOfAnyGateOn`, `Cslib.Circuits.Boolean.MajOfAnyGate`:
  `MAJ ∘ ANY_{k-1}` circuits with signed integer top weights.
* `Cslib.Circuits.Boolean.MajOfSymAnyGateOn`, `Cslib.Circuits.Boolean.MajOfSymAnyGate`:
  `MAJ ∘ SYM ∘ ANY_{k-1}` circuits with signed integer top weights over middle `SYM ∘ ANY_{k-1}`
  gates.
* `Cslib.Circuits.Boolean.MajOfAnyGateOn.toSymAnyGateOn`: noncomputable embedding of integer-weight
  `MAJ ∘ ANY_{k-1}` into `SYM ∘ ANY_{k-1}` of size `topWeightL1`.

## Main results

* `Cslib.Circuits.Boolean.exists_view_gate_of_card_lt_on`,
  `Cslib.Circuits.Boolean.exists_symAnyGateOn_of_symAnd`: pigeonhole compilation of fan-in `< k`
  gates and canonical `SymAnd` over bit-encoded `k`-party inputs into `SymAnyGateOn`.
* `Cslib.Circuits.Boolean.ecomplexityFun_symAnyGateOn_le`: `(k - 1) * ⌈log₂(s + 1)⌉ + 1`
  deterministic NOF protocol upper bound for `SymAnyGateOn`.
* `Cslib.Circuits.Boolean.abs_sum_pmf_signVal_mul_viewGate_le`,
  `Cslib.Circuits.Boolean.abs_sum_pmf_signVal_mul_symAnyOn_le`: distribution-general
  cylinder-intersection correlation bounds.
* `Cslib.Circuits.Boolean.one_le_mul_discrepancy_of_nof_corr_bound`,
  `Cslib.Circuits.Boolean.one_le_mul_discrepancy_majOfAnyOn_approx`,
  `Cslib.Circuits.Boolean.one_le_mul_discrepancy_majOfSymAnyOn_approx`: generic signed-top NOF
  discrepancy lower-bound bridges for arbitrary finite product domains.
* `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_symAny_gip`,
  `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_symAnd_gip`,
  `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_majOfAny_gip_approx`,
  `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_majOfAny_gip`,
  `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_majOfSymAny_gip_approx`,
  `Cslib.Circuits.Boolean.two_mul_le_four_pow_mul_majOfSymAny_gip`: Håstad–Goldmann exponential
  lower bounds on `NOF.gip`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [J. Håstad and M. Goldmann, *On the Power of Small-Depth Threshold Circuits*][HastadGoldmann1991]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 5][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString Cslib.Communication Cslib.Probability
open Cslib.Circuits.Boolean.WeightedThreshold

universe u v

/-! ### 1. Circuit models on arbitrary `k`-party forehead inputs -/

/-- A `SYM ∘ ANY_{k-1}` circuit on `k`-party inputs `∀ i : Fin k, X i`: `gateCount` arbitrary
Boolean bottom gates, each depending only on `NOF.view (owner r) x` (ignoring player `owner r`),
fed into a symmetric output gate `out : ℕ → Bool` applied to the number of true bottom gates. -/
structure SymAnyGateOn {k : ℕ} (X : Fin k → Type u) where
  /-- Number of bottom player-free gates. -/
  gateCount : ℕ
  /-- Player whose input block is ignored by each bottom gate. -/
  owner : Fin gateCount → Fin k
  /-- Bottom gate evaluation from the owning player's forehead view. -/
  gate : (r : Fin gateCount) → NOF.View X (owner r) → Bool
  /-- Symmetric output gate applied to the number of satisfied bottom gates. -/
  out : ℕ → Bool

/-- Number of satisfied bottom gates of a `SymAnyGateOn` on input `x`. -/
@[expose]
def SymAnyGateOn.count {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X)
    (x : ∀ i : Fin k, X i) : ℕ :=
  #(univ.filter fun r : Fin C.gateCount => C.gate r (NOF.view (C.owner r) x) = true)

/-- Output of a `SymAnyGateOn` on input `x`. -/
@[expose]
def SymAnyGateOn.eval {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X)
    (x : ∀ i : Fin k, X i) : Bool :=
  C.out (C.count x)

/-- Specialization of `SymAnyGateOn` to `k` players each holding a `BitString m`. -/
abbrev SymAnyGate (k m : ℕ) := SymAnyGateOn (fun _ : Fin k => BitString m)

/-- A `MAJ ∘ ANY_{k-1}` circuit on `∀ i : Fin k, X i`: a signed integer-weight top threshold gate
over arbitrary player-free bottom gates. -/
structure MajOfAnyGateOn {k : ℕ} (X : Fin k → Type u) where
  /-- Number of bottom player-free gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Player whose block is ignored by each bottom gate. -/
  owner : Fin gateCount → Fin k
  /-- Bottom gate evaluation from the owning player's forehead view. -/
  gate : (r : Fin gateCount) → NOF.View X (owner r) → Bool

/-- Output of a `MajOfAnyGateOn` on input `x`. -/
@[expose]
def MajOfAnyGateOn.eval {k : ℕ} {X : Fin k → Type u} (C : MajOfAnyGateOn X)
    (x : ∀ i : Fin k, X i) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun r => C.gate r (NOF.view (C.owner r) x)

/-- Signed `ℓ₁`-weight `∑ r, |c_r|` of the top threshold gate. -/
@[expose]
def MajOfAnyGateOn.topWeightL1 {k : ℕ} {X : Fin k → Type u} (C : MajOfAnyGateOn X) : ℕ :=
  ∑ r : Fin C.gateCount, (C.topWeight r).natAbs

/-- Specialization of `MajOfAnyGateOn` to `k` players each holding a `BitString m`. -/
abbrev MajOfAnyGate (k m : ℕ) := MajOfAnyGateOn (fun _ : Fin k => BitString m)

/-- Realize any signed integer-weight `MajOfAnyGateOn X` as a `SymAnyGateOn X` of `gateCount =
C.topWeightL1` by negating negative-weight bottom gates and replicating each gate `|c_r|` times. -/
noncomputable def MajOfAnyGateOn.toSymAnyGateOn {k : ℕ} {X : Fin k → Type u}
    (C : MajOfAnyGateOn X) : SymAnyGateOn X :=
  let e : ((r : Fin C.gateCount) × Fin (C.topWeight r).natAbs) ≃ Fin C.topWeightL1 :=
    (Fintype.equivFin _).trans
      (finCongr (by simp only [MajOfAnyGateOn.topWeightL1, Fintype.card_sigma, Fintype.card_fin]))
  let shift : ℤ := ∑ r : Fin C.gateCount,
    if C.topWeight r < 0 then ((C.topWeight r).natAbs : ℤ) else 0
  { gateCount := C.topWeightL1
    owner := fun idx => C.owner (e.symm idx).1
    gate := fun idx v =>
      let r := (e.symm idx).1
      if C.topWeight r < 0 then !(C.gate r v) else C.gate r v
    out := fun cnt => decide (C.topThreshold + shift ≤ (cnt : ℤ)) }

@[simp]
theorem MajOfAnyGateOn.gateCount_toSymAnyGateOn {k : ℕ} {X : Fin k → Type u}
    (C : MajOfAnyGateOn X) : C.toSymAnyGateOn.gateCount = C.topWeightL1 := by
  unfold toSymAnyGateOn
  rfl

/-- `MajOfAnyGateOn.toSymAnyGateOn` preserves evaluation on every input `x`. -/
theorem MajOfAnyGateOn.eval_toSymAnyGateOn {k : ℕ} {X : Fin k → Type u}
    (C : MajOfAnyGateOn X) (x : ∀ i : Fin k, X i) :
    C.toSymAnyGateOn.eval x = C.eval x := by
  let e : ((r : Fin C.gateCount) × Fin (C.topWeight r).natAbs) ≃ Fin C.topWeightL1 :=
    (Fintype.equivFin _).trans
      (finCongr (by simp only [MajOfAnyGateOn.topWeightL1, Fintype.card_sigma, Fintype.card_fin]))
  let g' (r : Fin C.gateCount) : Bool :=
    if C.topWeight r < 0 then !(C.gate r (NOF.view (C.owner r) x))
    else C.gate r (NOF.view (C.owner r) x)
  have hcount : C.toSymAnyGateOn.count x = ∑ r : Fin C.gateCount,
      (C.topWeight r).natAbs * (g' r).toNat := by
    rw [show C.toSymAnyGateOn.count x = ∑ idx : Fin C.topWeightL1, (g' (e.symm idx).1).toNat by
      change #(univ.filter fun idx : Fin C.topWeightL1 => g' (e.symm idx).1 = true) = _
      rw [Finset.card_filter]
      exact sum_congr rfl fun idx _ => by cases g' (e.symm idx).1 <;> rfl]
    simpa only [smul_eq_mul] using
      Cslib.sum_replicated (fun r => (C.topWeight r).natAbs) e (fun r => (g' r).toNat)
  rw [SymAnyGateOn.eval, hcount]
  simp only [toSymAnyGateOn, MajOfAnyGateOn.eval, intLtfEval, g',
    ← Cslib.sum_int_mul_toNat_add_negWeightShift C.topWeight
      (fun r => C.gate r (NOF.view (C.owner r) x))]
  exact decide_eq_decide.mpr (by omega)

/-- A depth-three `MAJ ∘ SYM ∘ ANY_{k-1}` circuit on `∀ i : Fin k, X i`: a signed integer-weight
top threshold gate over `SymAnyGateOn X` middle gates. -/
structure MajOfSymAnyGateOn {k : ℕ} (X : Fin k → Type u) where
  /-- Number of middle `SYM ∘ ANY_{k-1}` gates. -/
  midCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin midCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Middle `SYM ∘ ANY_{k-1}` gates. -/
  midGate : Fin midCount → SymAnyGateOn X

/-- Output of a `MajOfSymAnyGateOn` on input `x`. -/
@[expose]
def MajOfSymAnyGateOn.eval {k : ℕ} {X : Fin k → Type u} (C : MajOfSymAnyGateOn X)
    (x : ∀ i : Fin k, X i) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j => (C.midGate j).eval x

/-- Signed `ℓ₁`-weight `∑ j, |c_j|` of the top threshold gate. -/
@[expose]
def MajOfSymAnyGateOn.topWeightL1 {k : ℕ} {X : Fin k → Type u} (C : MajOfSymAnyGateOn X) : ℕ :=
  ∑ j : Fin C.midCount, (C.topWeight j).natAbs

/-- Maximum bottom gate count among the middle `SYM ∘ ANY_{k-1}` gates. -/
@[expose]
def MajOfSymAnyGateOn.maxMidGateCount {k : ℕ} {X : Fin k → Type u}
    (C : MajOfSymAnyGateOn X) : ℕ :=
  univ.sup fun j : Fin C.midCount => (C.midGate j).gateCount

/-- Specialization of `MajOfSymAnyGateOn` to `k` players each holding a `BitString m`. -/
abbrev MajOfSymAnyGate (k m : ℕ) := MajOfSymAnyGateOn (fun _ : Fin k => BitString m)

/-! ### 2. Pigeonhole bridge from fan-in `< k` gates and canonical `SymAnd` -/

/-- Any function on bit-encoded `k`-party inputs `Fin k × β → Bool` depending only on a coordinate
set `S` of size `< k` ignores at least one player `i : Fin k`, and thus factors through
`NOF.view i`. -/
theorem exists_view_gate_of_card_lt_on {k : ℕ} {X : Fin k → Type u} {β : Type v}
    (enc : ∀ i : Fin k, X i → (β → Bool)) (S : Finset (Fin k × β)) (hS : #S < k)
    (f : (Fin k × β → Bool) → Bool)
    (hdep : ∀ z₁ z₂ : Fin k × β → Bool, (∀ p ∈ S, z₁ p = z₂ p) → f z₁ = f z₂) :
    ∃ (i : Fin k) (g : NOF.View X i → Bool),
      ∀ x : ∀ j : Fin k, X j, f (fun p => enc p.1 (x p.1) p.2) = g (NOF.view i x) := by
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #(S.image Prod.fst) < #(univ : Finset (Fin k)) by
      simpa only [card_univ, Fintype.card_fin] using card_image_le.trans_lt hS)
  refine ⟨i, fun v => f fun p => if h : p.1 = i then false else enc p.1 (v ⟨p.1, h⟩) p.2,
    fun x => hdep _ _ fun p hp => by
      simp only [show p.1 ≠ i from fun heq => hi (mem_image.mpr ⟨p, hp, heq⟩), dite_false,
        NOF.view_apply]⟩

/-- Every canonical `SymAnd (Fin k × β)` circuit of fan-in `< k` over bit-encoded `k`-party inputs
`enc : ∀ i, X i → (β → Bool)` is equivalent to a `SymAnyGateOn X` with the same number of bottom
gates. -/
theorem exists_symAnyGateOn_of_symAnd {k : ℕ} {X : Fin k → Type u} {β : Type v}
    (enc : ∀ i : Fin k, X i → (β → Bool)) (C : SymAnd (Fin k × β)) (hfan : C.fanIn < k) :
    ∃ G : SymAnyGateOn X,
      G.gateCount = C.size ∧
        ∀ x : ∀ j : Fin k, X j, G.eval x = C.eval (fun p => enc p.1 (x p.1) p.2) := by
  classical
  let L : List (Finset (Fin k × β)) := C.gates.toList
  choose own gf hgf using fun r : Fin L.length =>
    exists_view_gate_of_card_lt_on enc L[r.val]
      ((C.card_le_fanIn (Multiset.mem_toList.mp (List.getElem_mem r.isLt))).trans_lt hfan)
      (fun z => decide (∀ p ∈ L[r.val], z p = true))
      fun _ _ hz => decide_eq_decide.mpr (forall₂_congr fun p hp => by rw [hz p hp])
  refine ⟨⟨L.length, own, gf, C.out⟩, Multiset.length_toList C.gates, fun x => ?_⟩
  simp only [SymAnyGateOn.eval, SymAnyGateOn.count, SymAnd.eval, SymAnd.count]
  congr 1
  simp_rw [← hgf _ x]
  conv_rhs =>
    rw [← Multiset.coe_toList C.gates, Multiset.coe_countP, ← List.ofFn_getElem
      (xs := C.gates.toList), List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  exact congrArg Finset.card (Finset.ext fun r => by simp [L])

/-! ### 3. Deterministic NOF protocol for `SYM ∘ ANY_{k-1}` on arbitrary product domains -/

/-- Count of satisfied gates owned by player `pl`, computed directly from `NOF.view pl x`. -/
private def playerGateCount {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X) (pl : Fin k)
    (v : NOF.View X pl) : ℕ :=
  #(univ.filter fun r : Fin C.gateCount =>
    if h : C.owner r = pl then C.gate r (h ▸ v) = true else False)

private theorem playerGateCount_le {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X) (pl : Fin k)
    (v : NOF.View X pl) : playerGateCount C pl v ≤ C.gateCount :=
  (card_filter_le _ _).trans (by simp)

private theorem playerGateCount_view {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X) (pl : Fin k)
    (x : ∀ i : Fin k, X i) :
    playerGateCount C pl (NOF.view pl x) =
      #(univ.filter fun r : Fin C.gateCount =>
        C.owner r = pl ∧ C.gate r (NOF.view (C.owner r) x) = true) := by
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  rcases eq_or_ne (C.owner r) pl with rfl | h
  · simp
  · simp [h]

private theorem sum_playerGateCount_eq_count {k : ℕ} {X : Fin k → Type u} (C : SymAnyGateOn X)
    (x : ∀ i : Fin k, X i) :
    (∑ pl : Fin k, playerGateCount C pl (NOF.view pl x)) = C.count x := by
  rw [SymAnyGateOn.count,
    Finset.card_eq_sum_card_fiberwise (f := C.owner) (t := univ) fun _ _ => mem_univ _]
  exact sum_congr rfl fun pl _ => by simp only [playerGateCount_view, filter_filter, and_comm]

/-- Players `t - 1, …, 0` write their owned gate counts in `b` bits each, then player `k - 1` adds
its own count and writes `C.out` of the total. -/
private def symAnyProtocolAux {k : ℕ} {X : Fin k → Type u} (hk : 1 ≤ k) (C : SymAnyGateOn X)
    (b : ℕ) : (t : ℕ) → t ≤ k - 1 → ℕ → NOF.Protocol X Bool
  | 0, _, acc =>
    let last : Fin k := ⟨k - 1, by omega⟩
    ViewProtocol.speak last (fun v => C.out (acc + playerGateCount C last v))
      (.output false) (.output true)
  | t + 1, ht, acc =>
    let pl : Fin k := ⟨t, by omega⟩
    ViewProtocol.sendBits pl b
      (fun v => (BitString.equivFin b).symm
        ⟨playerGateCount C pl v % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
      (fun bits => symAnyProtocolAux hk C b t (by omega) (acc + (BitString.equivFin b bits : ℕ)))

private theorem depth_symAnyProtocolAux_le {k : ℕ} {X : Fin k → Type u} (hk : 1 ≤ k)
    (C : SymAnyGateOn X) (b : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ k - 1) (acc : ℕ),
      (symAnyProtocolAux hk C b t ht acc).depth ≤ t * b + 1
  | 0, _, _ => by simp [symAnyProtocolAux]
  | t + 1, ht, acc =>
    (ViewProtocol.depth_sendBits_le fun _ =>
      depth_symAnyProtocolAux_le hk C b t (by omega) _).trans (by nlinarith)

private theorem run_symAnyProtocolAux {k : ℕ} {X : Fin k → Type u} (hk : 1 ≤ k)
    (C : SymAnyGateOn X) {b : ℕ} (hb : C.gateCount < 2 ^ b) :
    ∀ (t : ℕ) (ht : t ≤ k - 1) (acc : ℕ) (x : ∀ i : Fin k, X i),
      (symAnyProtocolAux hk C b t ht acc).run x =
        C.out (acc +
          (∑ pl : Fin k with pl.val < t, playerGateCount C pl (NOF.view pl x)) +
          playerGateCount C ⟨k - 1, by omega⟩ (NOF.view ⟨k - 1, by omega⟩ x))
  | 0, _, acc, x => by
    simp only [symAnyProtocolAux, ViewProtocol.run_speak, ViewProtocol.run_output,
      Nat.not_lt_zero, filter_false, sum_empty, add_zero]
    cases C.out _ <;> rfl
  | t + 1, ht, acc, x => by
    simp only [symAnyProtocolAux, ViewProtocol.run_sendBits, Equiv.apply_symm_apply,
      Fin.val_mk, Nat.mod_eq_of_lt ((playerGateCount_le C _ _).trans_lt hb)]
    rw [show ViewProtocol.run NOF.view (symAnyProtocolAux hk C b t (by omega) _) x = _ from
      run_symAnyProtocolAux hk C hb t (by omega) _ x]
    congr 1
    rw [show (univ.filter fun pl : Fin k => pl.val < t + 1) =
        insert ⟨t, by omega⟩ (univ.filter fun pl : Fin k => pl.val < t) from
      Finset.ext fun pl => by grind [Fin.ext_iff], sum_insert (by simp)]
    omega

/-- **Deterministic NOF protocol for `SYM ∘ ANY_{k-1}`** (Håstad–Goldmann 1991): for any `k : ℕ`
and arbitrary forehead types `X : Fin k → Type u`, every `s`-gate `SymAnyGateOn X` has `k`-party
deterministic NOF communication complexity at most `(k - 1) * Nat.clog 2 (s + 1) + 1`. -/
theorem ecomplexityFun_symAnyGateOn_le {k : ℕ} {X : Fin k → Type u}
    (C : SymAnyGateOn X) :
    NOF.Protocol.ecomplexityFun C.eval ≤
      ((k - 1) * Nat.clog 2 (C.gateCount + 1) + 1 : ℕ) := by
  rw [ViewProtocol.ecomplexityFun_le_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨.output (C.eval fun i => i.elim0), funext fun x => ?_,
      by simp only [ViewProtocol.depth, Nat.zero_le]⟩
    rw [ViewProtocol.run_output, show x = fun i => i.elim0 from funext fun i => i.elim0]
  set b := Nat.clog 2 (C.gateCount + 1)
  have hb : C.gateCount < 2 ^ b := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two _)
  refine ⟨symAnyProtocolAux hk C b (k - 1) le_rfl 0, funext fun x => ?_,
    depth_symAnyProtocolAux_le hk C b (k - 1) le_rfl 0⟩
  rw [show ViewProtocol.run NOF.view (symAnyProtocolAux hk C b (k - 1) le_rfl 0) x = _ from
      run_symAnyProtocolAux hk C hb (k - 1) le_rfl 0 x, zero_add,
    SymAnyGateOn.eval, ← sum_playerGateCount_eq_count C x,
    ← sum_erase_add _ _ (mem_univ ⟨k - 1, by omega⟩)]
  congr 3
  ext pl
  have := pl.isLt
  simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff]
  omega

/-! ### 4. Generic cylinder-intersection correlation bounds and signed-top NOF discrepancy bridge -/

/-- The total signed bias of any Boolean function `f` under any distribution `ν` is at most
`NOF.discrepancy ν f` (the trivial all-`true` cylinder intersection). -/
private theorem abs_sum_pmf_signVal_le_discrepancy {k : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]
    (ν : PMF (∀ i : Fin k, X i)) (f : (∀ i : Fin k, X i) → Bool) :
    |∑ x : ∀ i : Fin k, X i, (ν x).toReal * signVal (f x)| ≤ NOF.discrepancy ν f := by
  simpa only [ViewProtocol.viewCylinder_true, Set.mem_univ, filter_true] using
    ViewProtocol.abs_sum_le_discrepancy NOF.view ν f (fun _ _ => true)

/-- Any player-free Boolean gate `g (NOF.view i x)` has indicator equal to a single cylinder
intersection, so its signed correlation with any `f` under any distribution `ν` is bounded by
`NOF.discrepancy ν f`. -/
theorem abs_sum_pmf_signVal_mul_viewGate_le {k : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]
    (ν : PMF (∀ i : Fin k, X i)) (f : (∀ i : Fin k, X i) → Bool) (i : Fin k)
    (g : NOF.View X i → Bool) :
    |∑ x : ∀ j : Fin k, X j, (ν x).toReal * signVal (f x) * ((g (NOF.view i x)).toNat : ℝ)| ≤
      NOF.discrepancy ν f := by
  let φ : ∀ j : Fin k, NOF.View X j → Bool := fun j v => if h : j = i then g (h ▸ v) else true
  have hmem (x : ∀ j : Fin k, X j) :
      x ∈ NOF.cylinderIntersection φ ↔ g (NOF.view i x) = true := by
    simp only [ViewProtocol.mem_viewCylinder, φ]
    exact ⟨fun hx => by simpa using hx i, fun hg j => by
      rcases eq_or_ne j i with rfl | h
      · simpa using hg
      · simp [h]⟩
  simpa only [sum_filter, hmem,
    show ∀ (a : ℝ) (b : Bool), (if b = true then a else 0) = a * b.toNat from
      fun a b => by cases b <;> simp] using ViewProtocol.abs_sum_le_discrepancy NOF.view ν f φ

/-- Every `s`-gate `SymAnyGateOn X` partitions its accepting set into at most
`(s + 1) ^ (k - 1)` disjoint cylinder intersections, bounding its correlation with any `f` under
any distribution `ν` by `(s + 1) ^ (k - 1) * NOF.discrepancy ν f`. -/
theorem abs_sum_pmf_signVal_mul_symAnyOn_le {k : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]
    (ν : PMF (∀ i : Fin k, X i)) (f : (∀ i : Fin k, X i) → Bool)
    (C : SymAnyGateOn X) :
    |∑ x : ∀ j : Fin k, X j, (ν x).toReal * signVal (f x) * ((C.eval x).toNat : ℝ)| ≤
      ((C.gateCount + 1 : ℕ) : ℝ) ^ (k - 1) * NOF.discrepancy ν f := by
  cases k with
  | zero =>
    have hconst (x : ∀ j : Fin 0, X j) : C.eval x = C.eval (fun j => j.elim0) :=
      congrArg C.eval (funext fun j => j.elim0)
    cases hb : C.eval (fun j => j.elim0)
    · simp [hconst, hb, ViewProtocol.discrepancy_nonneg]
    · simpa [hconst, hb] using abs_sum_pmf_signVal_le_discrepancy ν f
  | succ k =>
    let φ (c : Fin k → Fin (C.gateCount + 1)) : ∀ j : Fin (k + 1), NOF.View X j → Bool :=
      Fin.lastCases (fun v => C.out (playerGateCount C (Fin.last k) v + ∑ t, (c t).val))
        fun t v => decide (playerGateCount C t.castSucc v = (c t).val)
    let tupleOf (x : ∀ j : Fin (k + 1), X j) : Fin k → Fin (C.gateCount + 1) :=
      fun t => ⟨playerGateCount C t.castSucc (NOF.view t.castSucc x),
        Nat.lt_succ_of_le (playerGateCount_le C _ _)⟩
    have hmem (c : Fin k → Fin (C.gateCount + 1)) (x : ∀ j : Fin (k + 1), X j) :
        x ∈ NOF.cylinderIntersection (φ c) ↔ tupleOf x = c ∧ C.eval x = true := by
      simp only [ViewProtocol.mem_viewCylinder, Fin.forall_fin_succ', φ, Fin.lastCases_last,
        Fin.lastCases_castSucc, decide_eq_true_eq, funext_iff, Fin.ext_iff, tupleOf]
      exact and_congr_right fun ht => by
        rw [SymAnyGateOn.eval, ← sum_playerGateCount_eq_count C x, Fin.sum_univ_castSucc,
          Nat.add_comm (∑ i, _)]
        simp [ht]
    rw [show (∑ x, (ν x).toReal * signVal (f x) * ((C.eval x).toNat : ℝ)) =
        ∑ c : Fin k → Fin (C.gateCount + 1),
          ∑ x with x ∈ NOF.cylinderIntersection (φ c), (ν x).toReal * signVal (f x) by
      simp_rw [sum_filter, hmem]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun x _ => by cases C.eval x <;> simp]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun c _ => ViewProtocol.abs_sum_le_discrepancy NOF.view ν f (φ c)).trans_eq
        (by simp [Nat.cast_pow])

/-- Convert a `{0, 1}`-indicator correlation bound with `f` under `ν` into a `±1` correlation bound
using `|bias_ν(f)| ≤ NOF.discrepancy ν f`. -/
private theorem abs_sum_pmf_signVal_mul_signVal_le {k : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]
    (ν : PMF (∀ i : Fin k, X i)) (f g : (∀ i : Fin k, X i) → Bool) :
    |∑ x : ∀ i : Fin k, X i, (ν x).toReal * signVal (f x) * signVal (g x)| ≤
      NOF.discrepancy ν f +
        2 * |∑ x : ∀ i : Fin k, X i, (ν x).toReal * signVal (f x) * ((g x).toNat : ℝ)| := by
  rw [show (∑ x, (ν x).toReal * signVal (f x) * signVal (g x)) =
      (∑ x, (ν x).toReal * signVal (f x)) -
        2 * ∑ x, (ν x).toReal * signVal (f x) * ((g x).toNat : ℝ) by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by
      cases g x <;> simp only [signVal_true, signVal_false, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero] <;> linarith]
  exact (abs_sub _ _).trans <| add_le_add (abs_sum_pmf_signVal_le_discrepancy ν f)
    (le_of_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))

/-- **Master generic signed-top NOF discrepancy bridge**: on any nonempty finite `k`-party product
domain `∀ i : Fin k, X i` under the uniform distribution, if a signed integer-weight top threshold
gate of `ℓ₁`-weight `W` over gates `h j` agrees with `f` on at least a `1 - 1 / (4 * (W + 1))`
fraction of inputs, and each `h j` has uniform `{0, 1}`-correlation with `f` at most
`M_fac * disc_unif(f) + err` (`M_fac ≥ 1`, `16 * W * err ≤ 1`), then
`1 ≤ (16 * W * M_fac + 8) * disc_unif(f)`. -/
theorem one_le_mul_discrepancy_of_nof_corr_bound {k S M_fac : ℕ} {X : Fin k → Type u}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (hM : 1 ≤ M_fac)
    (f : (∀ i : Fin k, X i) → Bool) (c : Fin S → ℤ) (θ : ℤ)
    (h : Fin S → (∀ i : Fin k, X i) → Bool) {err : ℝ}
    (hcorr : ∀ j : Fin S,
      |∑ x : ∀ i : Fin k, X i,
          (PMF.uniformOfFintype (∀ i : Fin k, X i) x).toReal *
            signVal (f x) * ((h j x).toNat : ℝ)| ≤
        (M_fac : ℝ) * NOF.discrepancy (PMF.uniformOfFintype (∀ i : Fin k, X i)) f + err)
    (herr_small : 16 * ((∑ j : Fin S, (c j).natAbs : ℕ) : ℝ) * err ≤ 1)
    (hE : #(univ.filter fun x : ∀ i : Fin k, X i =>
        intLtfEval c θ (fun j => h j x) ≠ f x) *
        (4 * ((∑ j : Fin S, (c j).natAbs) + 1)) ≤
      Fintype.card (∀ i : Fin k, X i)) :
    (1 : ℝ) ≤
      (16 * ((∑ j : Fin S, (c j).natAbs : ℕ) : ℝ) * (M_fac : ℝ) + 8) *
        NOF.discrepancy (PMF.uniformOfFintype (∀ i : Fin k, X i)) f := by
  set W : ℕ := ∑ j : Fin S, (c j).natAbs with hW
  set N : ℕ := Fintype.card (∀ i : Fin k, X i) with hN
  set ν := PMF.uniformOfFintype (∀ i : Fin k, X i)
  set D : ℝ := NOF.discrepancy ν f
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ∀ i : Fin k, X i)
  by_cases hD_big : (1 : ℝ) ≤ (8 * (W : ℝ) + 8) * D
  · exact hD_big.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [show (1 : ℝ) ≤ (M_fac : ℝ) from by exact_mod_cast hM])
      ViewProtocol.discrepancy_nonneg)
  push Not at hD_big
  have hunif (φ : (∀ i : Fin k, X i) → ℝ) :
      |∑ x, φ x| = (N : ℝ) * |∑ x, (ν x).toReal * φ x| := by
    simp only [ν, N, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hNpos), ← mul_assoc,
      mul_inv_cancel₀ hNpos.ne', one_mul]
  have hE_real : (#(univ.filter fun x => decide (θ ≤ ∑ j, c j * ((h j x).toNat : ℤ)) ≠ f x) : ℝ) *
      (4 * ((W : ℝ) + 1)) ≤ (N : ℝ) := by exact_mod_cast hE
  have hdisc := Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree c θ h f
  rw [← hN, ← hW, hunif (fun x => signVal (f x))] at hdisc
  have hrhs : (∑ j : Fin S, ((c j).natAbs : ℝ) * |∑ x, signVal (h j x) * signVal (f x)|) ≤
      (W : ℝ) * ((N : ℝ) * (D + 2 * ((M_fac : ℝ) * D + err))) :=
    (sum_le_sum (g := fun j =>
      ((c j).natAbs : ℝ) * ((N : ℝ) * (D + 2 * ((M_fac : ℝ) * D + err)))) fun j _ =>
      mul_le_mul_of_nonneg_left (by
        rw [hunif]
        simp_rw [mul_comm (signVal (h j _)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by linarith [abs_sum_pmf_signVal_mul_signVal_le ν f (h j), hcorr j]) hNpos.le)
        (Nat.cast_nonneg _)).trans_eq (by simp only [← Finset.sum_mul, ← Nat.cast_sum, W])
  refine le_of_mul_le_mul_left ?_ hNpos
  nlinarith [mul_le_mul_of_nonneg_left (abs_sum_pmf_signVal_le_discrepancy ν f : _ ≤ D)
      (by positivity : (0 : ℝ) ≤ (W : ℝ) + 1),
    mul_nonneg hNpos.le (ViewProtocol.discrepancy_nonneg : 0 ≤ D)]

/-- **High-agreement discrepancy lower bound for `MAJ ∘ ANY_{k-1}` on any finite product domain**:
any `MajOfAnyGateOn X` disagreeing with `f` on at most a `1 / (4 * (C.topWeightL1 + 1))` fraction
of inputs satisfies `1 ≤ (16 * C.topWeightL1 + 8) * disc_unif(f)`. -/
theorem one_le_mul_discrepancy_majOfAnyOn_approx {k : ℕ} {X : Fin k → Type u}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (f : (∀ i : Fin k, X i) → Bool)
    (C : MajOfAnyGateOn X)
    (hE : #(univ.filter fun x : ∀ i : Fin k, X i => C.eval x ≠ f x) *
        (4 * (C.topWeightL1 + 1)) ≤ Fintype.card (∀ i : Fin k, X i)) :
    (1 : ℝ) ≤ (16 * (C.topWeightL1 : ℝ) + 8) *
      NOF.discrepancy (PMF.uniformOfFintype (∀ i : Fin k, X i)) f := by
  simpa only [MajOfAnyGateOn.topWeightL1, Nat.cast_one, mul_one] using
    one_le_mul_discrepancy_of_nof_corr_bound (M_fac := 1) le_rfl f C.topWeight C.topThreshold
      (fun r x => C.gate r (NOF.view (C.owner r) x)) (err := 0)
      (fun r => by
        simpa only [Nat.cast_one, one_mul, add_zero] using
          abs_sum_pmf_signVal_mul_viewGate_le (PMF.uniformOfFintype _) f (C.owner r) (C.gate r))
      (by norm_num) hE

/-- **High-agreement discrepancy lower bound for `MAJ ∘ SYM ∘ ANY_{k-1}` on any finite product
domain**: any `MajOfSymAnyGateOn X` with middle gate counts at most `S_mid` disagreeing
with `f` on at most a `1 / (4 * (C.topWeightL1 + 1))` fraction of inputs satisfies
`1 ≤ (16 * C.topWeightL1 * (S_mid + 1) ^ (k - 1) + 8) * disc_unif(f)`. -/
theorem one_le_mul_discrepancy_majOfSymAnyOn_approx {k S_mid : ℕ} {X : Fin k → Type u}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (f : (∀ i : Fin k, X i) → Bool)
    (C : MajOfSymAnyGateOn X) (hS : ∀ j : Fin C.midCount, (C.midGate j).gateCount ≤ S_mid)
    (hE : #(univ.filter fun x : ∀ i : Fin k, X i => C.eval x ≠ f x) *
        (4 * (C.topWeightL1 + 1)) ≤ Fintype.card (∀ i : Fin k, X i)) :
    (1 : ℝ) ≤ (16 * (C.topWeightL1 : ℝ) * ((S_mid + 1 : ℕ) : ℝ) ^ (k - 1) + 8) *
      NOF.discrepancy (PMF.uniformOfFintype (∀ i : Fin k, X i)) f := by
  simpa only [MajOfSymAnyGateOn.topWeightL1, Nat.cast_pow] using
    one_le_mul_discrepancy_of_nof_corr_bound (M_fac := (S_mid + 1) ^ (k - 1))
      (Nat.one_le_pow _ _ (Nat.succ_pos S_mid)) f C.topWeight C.topThreshold
      (fun j x => (C.midGate j).eval x) (err := 0)
      (fun j => (abs_sum_pmf_signVal_mul_symAnyOn_le _ f (C.midGate j)).trans <|
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right (hS j) 1)) _)
          ViewProtocol.discrepancy_nonneg).trans_eq (by rw [add_zero, Nat.cast_pow]))
      (by norm_num) hE

/-! ### 5. Håstad–Goldmann lower bounds on `NOF.gip` (`4 ^ k` exponent) -/

/-- **Håstad–Goldmann (1991) lower bound for `SYM ∘ ANY_{k-1}` on `NOF.gip`**: every `s`-gate
`SymAnyGate k m` (`k ≥ 1`) computing `NOF.gip` satisfies
`2 * m ≤ 4 ^ k * ((k - 1) * Nat.clog 2 (s + 1) + 1)`. -/
theorem two_mul_le_four_pow_mul_symAny_gip {k m : ℕ} (hk : 1 ≤ k) (C : SymAnyGate k m)
    (h : ∀ x : Fin k → BitString m, C.eval x = NOF.gip x) :
    2 * m ≤ 4 ^ k * ((k - 1) * Nat.clog 2 (C.gateCount + 1) + 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Fintype.card_fin] using NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le
    (show NOF.Protocol.ecomplexityFun (NOF.gip : (Fin k → BitString m) → Bool) ≤
      ((k - 1) * Nat.clog 2 (C.gateCount + 1) + 1 : ℕ) from
      funext h ▸ ecomplexityFun_symAnyGateOn_le C)

/-- **Håstad–Goldmann (1991) lower bound for canonical `SymAnd` of fan-in `< k` on `NOF.gip`**:
every `SymAnd (Fin k × Fin m)` of fan-in `< k` computing `NOF.gip` satisfies
`2 * m ≤ 4 ^ k * ((k - 1) * Nat.clog 2 (C.size + 1) + 1)`. -/
theorem two_mul_le_four_pow_mul_symAnd_gip {k m : ℕ} (C : SymAnd (Fin k × Fin m))
    (hfan : C.fanIn < k)
    (h : ∀ x : Fin k → BitString m, C.eval (Function.uncurry x) = NOF.gip x) :
    2 * m ≤ 4 ^ k * ((k - 1) * Nat.clog 2 (C.size + 1) + 1) := by
  obtain ⟨G, hsz, heval⟩ :=
    exists_symAnyGateOn_of_symAnd (X := fun _ : Fin k => BitString m) (fun _ b => b) C hfan
  exact hsz ▸ two_mul_le_four_pow_mul_symAny_gip (by omega) G fun x => (heval x).trans (h x)

/-- Convert a `1 ≤ R * disc_unif(GIP)` lower bound into `2 * m ≤ 4 ^ k * Nat.clog 2 R`. -/
private theorem two_mul_le_four_pow_mul_gip_of_discrepancy_lb {k m R : ℕ} (hk : 1 ≤ k)
    (hD : (1 : ℝ) ≤
      (R : ℝ) * NOF.discrepancy (PMF.uniformOfFintype (Fin k → BitString m)) NOF.gip) :
    2 * m ≤ 4 ^ k * Nat.clog 2 R := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact NOF.two_mul_le_four_pow_mul_of_cube_discrepancy (by omega)
    (hD.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_pow_clog one_lt_two R) ViewProtocol.discrepancy_nonneg))
    (by simpa only [Fintype.card_fin] using NOF.discrepancy_gip_pow_le (ι := Fin k) m)

/-- **High-agreement Håstad–Goldmann lower bound for `MAJ ∘ ANY_{k-1}` on `NOF.gip`**:
any `MajOfAnyGate k m` (`k ≥ 1`) with top `ℓ₁`-weight `W_top` disagreeing with `NOF.gip` on at
most a `1 / (4 * (W_top + 1))` fraction of inputs satisfies
`2 * m ≤ 4 ^ k * Nat.clog 2 (16 * W_top + 8)`. -/
theorem two_mul_le_four_pow_mul_majOfAny_gip_approx {k m : ℕ} (hk : 1 ≤ k)
    (C : MajOfAnyGate k m)
    (hE : #(univ.filter fun x : Fin k → BitString m => C.eval x ≠ NOF.gip x) *
        (4 * (C.topWeightL1 + 1)) ≤ Fintype.card (Fin k → BitString m)) :
    2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 + 8) :=
  two_mul_le_four_pow_mul_gip_of_discrepancy_lb hk (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      one_le_mul_discrepancy_majOfAnyOn_approx NOF.gip C hE)

/-- **Exact Håstad–Goldmann lower bound for `MAJ ∘ ANY_{k-1}` on `NOF.gip`**:
every `MajOfAnyGate k m` (`k ≥ 1`) computing `NOF.gip` satisfies
`2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 + 8)`. -/
theorem two_mul_le_four_pow_mul_majOfAny_gip {k m : ℕ} (hk : 1 ≤ k)
    (C : MajOfAnyGate k m) (h : ∀ x : Fin k → BitString m, C.eval x = NOF.gip x) :
    2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 + 8) :=
  two_mul_le_four_pow_mul_majOfAny_gip_approx hk C (by simp [h])

/-- **High-agreement Håstad–Goldmann (1991) lower bound for `MAJ ∘ SYM ∘ ANY_{k-1}` on `NOF.gip`**:
any `MajOfSymAnyGate k m` (`k ≥ 1`) with top `ℓ₁`-weight `W_top` and middle gate counts at most
`S_mid` disagreeing with `NOF.gip` on at most a `1 / (4 * (W_top + 1))` fraction of inputs satisfies
`2 * m ≤ 4 ^ k * Nat.clog 2 (16 * W_top * (S_mid + 1) ^ (k - 1) + 8)`. -/
theorem two_mul_le_four_pow_mul_majOfSymAny_gip_approx {k m S_mid : ℕ} (hk : 1 ≤ k)
    (C : MajOfSymAnyGate k m) (hS : ∀ j : Fin C.midCount, (C.midGate j).gateCount ≤ S_mid)
    (hE : #(univ.filter fun x : Fin k → BitString m => C.eval x ≠ NOF.gip x) *
        (4 * (C.topWeightL1 + 1)) ≤ Fintype.card (Fin k → BitString m)) :
    2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 * (S_mid + 1) ^ (k - 1) + 8) :=
  two_mul_le_four_pow_mul_gip_of_discrepancy_lb hk (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      one_le_mul_discrepancy_majOfSymAnyOn_approx NOF.gip C hS hE)

/-- **Exact Håstad–Goldmann (1991) lower bound for `MAJ ∘ SYM ∘ ANY_{k-1}` on `NOF.gip`**:
every `MajOfSymAnyGate k m` (`k ≥ 1`) computing `NOF.gip` satisfies
`2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 * (C.maxMidGateCount + 1) ^ (k - 1) + 8)`. -/
theorem two_mul_le_four_pow_mul_majOfSymAny_gip {k m : ℕ} (hk : 1 ≤ k)
    (C : MajOfSymAnyGate k m) (h : ∀ x : Fin k → BitString m, C.eval x = NOF.gip x) :
    2 * m ≤ 4 ^ k * Nat.clog 2 (16 * C.topWeightL1 * (C.maxMidGateCount + 1) ^ (k - 1) + 8) :=
  two_mul_le_four_pow_mul_majOfSymAny_gip_approx hk C
    (fun j => Finset.le_sup (f := fun j => (C.midGate j).gateCount) (mem_univ j)) (by simp [h])

end Cslib.Circuits.Boolean
