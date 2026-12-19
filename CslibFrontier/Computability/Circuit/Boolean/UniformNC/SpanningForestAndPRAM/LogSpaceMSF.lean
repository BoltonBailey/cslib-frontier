/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.ThresholdMSF
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Deterministic `FL` Search and `L` / `LogspaceUniformNC 2` Decision for MSF

Deterministic logarithmic-space (`FL` / `L`) and `L`-uniform `NC²` (`LogspaceUniformNC 2`)
algorithms for minimum spanning forest search (`computableInLogSpace_canonicalMSFMask`) and
decision (`MinSpanningForestEdgeMem_mem_L`, `MinSpanningForestWeightLe_mem_L`,
`MinSpanningForestEdgeMem_image_mem_LUniformNC_two`,
`MinSpanningForestWeightLe_image_mem_LUniformNC_two`) via Reingold's `USTCON_mem_L` [Reingold2008],
[NisanTaShma1995], and Borodin's simulation [Borodin1977].
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Algorithms.Lean.Kruskal Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Private Logspace Arithmetic Primitives -/

private theorem bits_getElem?_getD_eq_testBit (n k : ℕ) :
    n.bits[k]?.getD false = n.testBit k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    cases k with
    | zero => simp
    | succ k => simp [ih k, Nat.testBit_bit_succ]

private theorem bitCompare_step (strict : Bool) (a b j : ℕ) :
    (if a.testBit j != b.testBit j then b.testBit j
      else if strict then decide (a % 2 ^ j < b % 2 ^ j)
      else decide (a % 2 ^ j ≤ b % 2 ^ j)) =
    if strict then decide (a % 2 ^ (j + 1) < b % 2 ^ (j + 1))
    else decide (a % 2 ^ (j + 1) ≤ b % 2 ^ (j + 1)) := by
  rw [Nat.mod_two_pow_succ_testBit, Nat.mod_two_pow_succ_testBit]
  have h1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have h2 : b % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  cases strict <;> cases a.testBit j <;> cases b.testBit j <;>
    simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
      add_zero, decide_eq_decide]
  all_goals first
    | exact (decide_eq_true (by omega)).symm
    | exact (decide_eq_false (by omega)).symm
    | exact (Nat.add_lt_add_iff_right (k := 2 ^ j)).symm
    | exact Nat.add_le_add_iff_right.symm

private theorem nat_lt_two_pow_encLen (n : ℕ) : n < 2 ^ (encNat n).length := by
  rw [length_encNat_eq_size]
  exact Nat.lt_size_self n

private theorem polyBounded_of_le_mul_len {α : Type} {encA : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (h : ∀ a, f a ≤ c * (encA a).length) :
    PolyBounded (fun a => (encA a).length) f :=
  PolyBounded.of_forall_le c 1 fun a => by
    have := h a
    rw [pow_one]
    nlinarith

private theorem edges_length_le_weightBound (inst : WeightedGraphWeightBound) :
    inst.edges.length ≤ (encWeightedGraphWeightBound inst).length :=
  (length_le_length_encList encRawWeightedEdge inst.edges).trans
    (encWeightedGraphWeightBound_edges_length_le inst)

private theorem listLength_nat_logSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInLogSpace f encA (encList encB)) :
    ComputableInLogSpace (fun a => (f a).length) encA encNat :=
  (ComputableInLogSpace.listLength.comp hf).unaryToBinary_inSpace.computableInLogSpace

private theorem inSpace_of_polyBounded {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f encA encNat)
    (hpoly : PolyBounded (fun a => (encA a).length) f) :
    ComputableInSpaceWithOutput f encA encNat (fun a => Nat.log2 (encA a).length) := by
  obtain ⟨A, D, hAD⟩ := hpoly.exists_le
  exact hf.inSpace_of_length_log ⟨Nat.size A + 2 * D + 2, fun a => by
    have h1 := length_encNat_le_of_le_mul_pow (hAD a)
    have h2 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
    nlinarith⟩

private theorem inSpace_context_bitsGetElem? {R A : Type} {encR : R ↪ List Bool}
    {encA : A ↪ List Bool} {f : A → ℕ} {idx : R → ℕ}
    (hf : ComputableInLogSpace f encA encNat) (hidx : ComputableInLogSpace idx encR encNat) :
    ComputableInSpaceWithOutput (fun p : R × A => (encNat (f p.snd))[idx p.fst]?)
      (encProd encR encA) (encOption encBool)
      (fun p => (encR p.fst).length + Nat.log2 (encA p.snd).length) := by
  have hlog : ComputableInLogSpace (fun p : R × A => (encNat (f p.snd), idx p.fst))
      (encProd encR encA) (encProd encBits encNat) := by
    have hf' := hf.comp (ComputableInLogSpace.snd encR encA)
    have hidx' := hidx.comp (ComputableInLogSpace.fst encR encA)
    logspace
  exact (computableInLogSpace_bitsGetElem?.comp hlog).inSpace_context ⟨3, fun p => by
    have ho : (encOption encBool ((encNat (f p.snd))[idx p.fst]?)).length ≤ 3 := by
      rcases (encNat (f p.snd))[idx p.fst]? with _ | b <;> simp
    dsimp only [Function.comp_apply]
    omega⟩

private theorem inSpace_context_of_le_len {R A : Type} {encR : R ↪ List Bool}
    {encA : A ↪ List Bool} {f : R × A → ℕ}
    (hf : ComputableInLogSpace f (encProd encR encA) encNat)
    (hle : ∀ p, f p ≤ (encA p.snd).length) :
    ComputableInSpaceWithOutput f (encProd encR encA) encNat
      (fun p => (encR p.fst).length + Nat.log2 (encA p.snd).length) :=
  hf.inSpace_context ⟨2, fun p => by
    have hnat := length_encNat_le_log2 (hle p)
    dsimp only
    omega⟩

private structure NatLtReg where
  k : ℕ
  lt : Bool

private enc_structure encNatLtReg : NatLtReg logspace where
  k : encNat,
  lt : encBool

private def natLtStep (p : NatLtReg × (ℕ × ℕ)) : Option NatLtReg :=
  let (r, (a, b)) := p
  let ba := (encNat a)[r.k]?
  let bb := (encNat b)[r.k]?
  if ba.isNone && bb.isNone then none
  else
    let x := ba.getD false
    let y := bb.getD false
    some ⟨r.k + 1, if x != y then y else r.lt⟩

private theorem natLtStep_inSpace :
    ComputableInSpaceWithOutput natLtStep
      (encProd encNatLtReg (encProd encNat encNat)) (encOption encNatLtReg)
      (fun p => (encNatLtReg p.fst).length + Nat.log2 (encProd encNat encNat p.snd).length) := by
  have hcov : CoversContext encNatLtReg (encProd encNat encNat)
      (fun p => (encNatLtReg p.fst).length + Nat.log2 (encProd encNat encNat p.snd).length) :=
    .refl _
  have hba := inSpace_context_bitsGetElem?
    (ComputableInLogSpace.fst encNat encNat) encNatLtReg_k_logSpace
  have hbb := inSpace_context_bitsGetElem?
    (ComputableInLogSpace.snd encNat encNat) encNatLtReg_k_logSpace
  space [natLtStep]

private theorem computableInLogSpace_natLt :
    ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.fst < p.snd))
      (encProd encNat encNat) encBool := by
  let traj (p : ℕ × ℕ) (j : ℕ) : NatLtReg := ⟨j, decide (p.fst % 2 ^ j < p.snd % 2 ^ j)⟩
  let steps (p : ℕ × ℕ) : ℕ := max p.fst.bits.length p.snd.bits.length
  have hloop := ComputableInSpaceWithOutput.loopWith (encA := encProd encNat encNat)
    (encR := encNatLtReg) (step := natLtStep) (init := fun _ => (⟨0, false⟩ : NatLtReg))
    (S := fun _ => 0) (B := fun p => 3 * (Nat.log2 (encProd encNat encNat p).length + 2))
    traj steps (budget_const (⟨0, false⟩ : NatLtReg)) natLtStep_inSpace
    (fun p => by simp [traj, Nat.mod_one])
    (fun p j hj => by
      dsimp only [natLtStep, traj]
      have hne : ¬ ((encNat p.fst)[j]?.isNone && (encNat p.snd)[j]?.isNone) = true := by
        simp only [encNat_apply, Bool.and_eq_true, Option.isNone_iff_eq_none,
          List.getElem?_eq_none_iff]
        dsimp only [steps] at hj
        omega
      rw [ite_eq_right hne]
      congr 2
      rw [encNat_apply, encNat_apply, bits_getElem?_getD_eq_testBit, bits_getElem?_getD_eq_testBit]
      exact bitCompare_step true p.fst p.snd j)
    (fun p => by
      dsimp only [natLtStep, traj]
      rw [encNat_apply, encNat_apply]
      simp [steps])
    (fun p j hj => by
      have hj_le : j ≤ (encProd encNat encNat p).length := by enc_len [steps, encNat_apply] at hj ⊢
      have hnat := length_encNat_le_log2 hj_le
      enc_len [traj, encNatLtReg_apply] at hnat ⊢)
  have hres : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (traj p (steps p)).lt)
      (encProd encNat encNat) encBool (fun p => Nat.log2 (encProd encNat encNat p).length) :=
    (encNatLtReg_lt_budget hloop).weaken ⟨10, fun _ => by
      dsimp only
      omega⟩
  refine hres.computableInLogSpace.congr_fun fun p => ?_
  have hlt {x : ℕ} (hx : x.bits.length ≤ steps p) : x < 2 ^ steps p :=
    (nat_lt_two_pow_encLen x).trans_le (Nat.pow_le_pow_right two_pos hx)
  dsimp only [traj]
  rw [Nat.mod_eq_of_lt (hlt (le_max_left _ _)), Nat.mod_eq_of_lt (hlt (le_max_right _ _))]

@[local fun_prop]
private theorem natLt_logSpace {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInLogSpace f encIn encNat) (hg : ComputableInLogSpace g encIn encNat) :
    ComputableInLogSpace (fun a => decide (f a < g a)) encIn encBool :=
  computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hf hg)

private theorem clamp_toUnary_logSpace {α : Type} {encA : α ↪ List Bool} {idx lim : α → ℕ}
    (hidx : ComputableInLogSpace idx encA encNat) (hlim : ComputableInLogSpace lim encA encNat)
    (hle : ∀ a, lim a ≤ (encA a).length) :
    ComputableInLogSpace (fun a => if idx a < lim a then idx a else 0) encA encUnary :=
  (by logspace : ComputableInLogSpace (fun a => if idx a < lim a then idx a else 0) encA encNat)
    |>.toUnary_of_polyBounded <| polyBounded_of_le_mul_len 1 fun a => by
      have := hle a
      split_ifs <;> omega

private theorem computableInLogSpace_listGetElem?_nat {β : Type} (enc : β ↪ List Bool) :
    ComputableInLogSpace (fun p : List β × ℕ => p.fst[p.snd]?)
      (encProd (encList enc) encNat) (encOption enc) := by
  have hlenN := listLength_nat_logSpace (ComputableInLogSpace.fst (encList enc) encNat)
  have hclampU := clamp_toUnary_logSpace (ComputableInLogSpace.snd (encList enc) encNat) hlenN
    fun p => (length_le_length_encList enc p.fst).trans
      (length_le_encProd_left (encList enc) encNat p)
  have hget := ComputableInLogSpace.getElem?'
    (ComputableInLogSpace.fst (encList enc) encNat) hclampU
  refine (by logspace : ComputableInLogSpace (fun p : List β × ℕ =>
      if p.snd < p.fst.length then p.fst[if p.snd < p.fst.length then p.snd else 0]? else none)
      (encProd (encList enc) encNat) (encOption enc)).congr_fun fun p => ?_
  by_cases h : p.snd < p.fst.length
  · simp [h]
  · simp only [h, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem computableInLogSpace_natSq_of_polyBounded {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInLogSpace N encA encNat)
    (hN_poly : PolyBounded (fun a => (encA a).length) N) :
    ComputableInLogSpace (fun a => N a * N a) encA encNat := by
  have hNs : ComputableInSpaceWithOutput N encA encNat (fun a => Nat.log2 (encA a).length + 1) :=
    (inSpace_of_polyBounded hN hN_poly).mono_le (fun _ => Nat.le_succ _)
  have hN2_sp : ComputableInSpaceWithOutput (fun a => N a * N a) encA encNat
      (fun a => Nat.log2 (encA a).length + 1) := by space
  exact (hN2_sp.weaken ⟨2, fun _ => by
    dsimp only
    omega⟩).computableInLogSpace

private theorem computableInLogSpace_natDivMod_bounded {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInLogSpace N encA encNat)
    (hN_poly : PolyBounded (fun a => (encA a).length) N) :
    ComputableInLogSpace
      (fun p : ℕ × α => if p.fst < N p.snd * N p.snd then (p.fst / N p.snd, p.fst % N p.snd)
        else (0, 0))
      (encProd encNat encA) (encProd encNat encNat) := by
  have hN2_log := computableInLogSpace_natSq_of_polyBounded hN hN_poly
  have hcond : ComputableInLogSpace (fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd))
      (encProd encNat encA) encBool :=
    natLt_logSpace (by logspace) (hN2_log.comp' (by logspace))
  obtain ⟨AN, DN, hAN⟩ := hN_poly.exists_le
  let encSub := (Function.Embedding.subtype
    fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd) = true).trans (encProd encNat encA)
  have hN_sub_le : ∀ x : {p : ℕ × α // decide (p.fst < N p.snd * N p.snd) = true},
      N x.val.snd ≤ AN * ((encSub x).length + 1) ^ DN := fun x =>
    (hAN x.val.snd).trans (Nat.mul_le_mul_left AN (Nat.pow_le_pow_left
      (Nat.add_le_add_right (length_le_encProd_right encNat encA x.val) 1) DN))
  have hk_sub_poly : PolyBounded (fun x => (encSub x).length) (fun x => x.val.fst) :=
    PolyBounded.of_forall_le (AN * AN) (2 * DN) fun x => by
      have hlt : x.val.fst < N x.val.snd * N x.val.snd := of_decide_eq_true x.property
      have hNle := hN_sub_le x
      calc x.val.fst ≤ N x.val.snd * N x.val.snd := hlt.le
        _ ≤ (AN * ((encSub x).length + 1) ^ DN) * (AN * ((encSub x).length + 1) ^ DN) :=
          Nat.mul_le_mul hNle hNle
        _ = AN * AN * ((encSub x).length + 1) ^ (2 * DN) := by
          rw [two_mul, pow_add]
          ring
  have hk_sp := inSpace_of_polyBounded
    ((ComputableInLogSpace.fst encNat encA).restrict _) hk_sub_poly
  have hN_sp := inSpace_of_polyBounded
    ((hN.comp (ComputableInLogSpace.snd encNat encA)).restrict _)
    (PolyBounded.of_forall_le AN DN hN_sub_le)
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × α => (p.fst / N p.snd, p.fst % N p.snd)) ∘ Subtype.val)
      encSub (encProd encNat encNat) :=
    (budget_prod (budget_natDiv hk_sp hN_sp) (budget_natMod hk_sp hN_sp)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hcond htrue
    ((ComputableInLogSpace.const (0, 0)).restrict _)).congr_fun fun p => ?_
  by_cases h : p.fst < N p.snd * N p.snd <;> simp [h]

private theorem computableInLogSpace_natDiv2 :
    ComputableInLogSpace (fun n : ℕ => n / 2) encNat encNat :=
  ComputableInLogSpace.of_tail fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · simp [Nat.bit0_bits m hm.ne']
    · rw [encNat_apply, encNat_apply, Nat.bit1_bits m, List.tail_cons,
        show (2 * m + 1) / 2 = m by omega]

private theorem computableInLogSpace_natMod2Eq0 :
    ComputableInLogSpace (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
  have hhead : ComputableInLogSpace (fun n : ℕ => (encNat n).headD false) encNat encBool :=
    (ComputableInLogSpace.bitsHeadD false).comp (ComputableInLogSpace.of_eq fun _ => rfl)
  refine (by logspace : ComputableInLogSpace (fun n : ℕ => !(encNat n).headD false)
      encNat encBool).congr_fun fun n => ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · simp [Nat.bit0_bits m hm.ne']
  · simp [Nat.bit1_bits]

private theorem computableInLogSpace_rawEdgeAt {α : Type} {encA : α ↪ List Bool}
    {es : α → List RawWeightedEdge} {idx : α → ℕ}
    (hes : ComputableInLogSpace es encA encWeightedEdgeList)
    (hidx : ComputableInLogSpace idx encA encNat) :
    ComputableInLogSpace (fun a => (es a).getD (idx a) ⟨0, 0, 0⟩) encA encRawWeightedEdge := by
  have := computableInLogSpace_listGetElem?_nat encRawWeightedEdge
  refine (by logspace : ComputableInLogSpace (fun a => ((es a)[idx a]?).getD ⟨0, 0, 0⟩)
      encA encRawWeightedEdge).congr_fun fun a => by
    simp [List.getD_eq_getElem?_getD]

/-! ### Logspace Reduction to `thresholdUSTCON` and Edge Selection -/

private def edgeWeightLt (e₁ e₂ : RawWeightedEdge) (j i : ℕ) : Bool :=
  decide (e₁.weight < e₂.weight) || (decide (e₁.weight = e₂.weight) && decide (j < i))

@[local fun_prop]
private theorem edgeWeightLt_logSpace {α : Type} {encIn : α ↪ List Bool}
    {e₁ e₂ : α → RawWeightedEdge} {j i : α → ℕ}
    (he₁ : ComputableInLogSpace e₁ encIn encRawWeightedEdge)
    (he₂ : ComputableInLogSpace e₂ encIn encRawWeightedEdge)
    (hj : ComputableInLogSpace j encIn encNat) (hi : ComputableInLogSpace i encIn encNat) :
    ComputableInLogSpace (fun a => edgeWeightLt (e₁ a) (e₂ a) (j a) (i a)) encIn encBool := by
  logspace [edgeWeightLt]

private def thresholdAdjEntry (p : ℕ × WeightedGraphEdgeQuery) : Bool :=
  let N := 2 * p.snd.edges.length
  let ab := if p.fst < N * N then (p.fst / N, p.fst % N) else (0, 0)
  if ab.fst = ab.snd then false
  else if rawEdgeEndpoint p.snd.edges ab.fst = rawEdgeEndpoint p.snd.edges ab.snd then true
  else if ab.fst / 2 = ab.snd / 2 then
    let ea := p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩
    rawEdgeValid p.snd.numVerts ea &&
      edgeWeightLt ea (p.snd.edges.getD p.snd.queryIdx ⟨0, 0, 0⟩) (ab.fst / 2) p.snd.queryIdx
  else false

@[local fun_prop]
private theorem rawEdgeValid_logSpace {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {e : α → RawWeightedEdge}
    (hn : ComputableInLogSpace n encIn encNat)
    (he : ComputableInLogSpace e encIn encRawWeightedEdge) :
    ComputableInLogSpace (fun a => rawEdgeValid (n a) (e a)) encIn encBool :=
  (by logspace : ComputableInLogSpace (fun a => decide ((e a).u < n a) &&
      (decide ((e a).v < n a) && !decide ((e a).u = (e a).v))) encIn encBool).congr_fun fun _ => by
    simp [rawEdgeValid]

private theorem computableInLogSpace_thresholdAdjEntry
    (hN_N : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encNat)
    (hN_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => 2 * q.edges.length)) :
    ComputableInLogSpace thresholdAdjEntry
      (encProd encNat encWeightedGraphEdgeQuery) encBool := by
  have hab := computableInLogSpace_natDivMod_bounded hN_N hN_poly
  have ha_f := ComputableInLogSpace.fst' hab
  have hb_f := ComputableInLogSpace.snd' hab
  have hes_p : ComputableInLogSpace (fun p : ℕ × WeightedGraphEdgeQuery => p.2.edges)
      (encProd encNat encWeightedGraphEdgeQuery) encWeightedEdgeList := by logspace
  have ha_div := computableInLogSpace_natDiv2.comp' ha_f
  have hb_div := computableInLogSpace_natDiv2.comp' hb_f
  have hea := computableInLogSpace_rawEdgeAt hes_p ha_div
  have heb := computableInLogSpace_rawEdgeAt hes_p hb_div
  have hei := computableInLogSpace_rawEdgeAt hes_p (idx := fun p => p.2.queryIdx) (by logspace)
  have hep {idx : ℕ × WeightedGraphEdgeQuery → ℕ}
      (hidx : ComputableInLogSpace idx (encProd encNat encWeightedGraphEdgeQuery) encNat)
      (he : ComputableInLogSpace (fun p => p.snd.edges.getD (idx p / 2) ⟨0, 0, 0⟩)
        (encProd encNat encWeightedGraphEdgeQuery) encRawWeightedEdge) :
      ComputableInLogSpace (fun p => rawEdgeEndpoint p.snd.edges (idx p))
        (encProd encNat encWeightedGraphEdgeQuery) encNat := by
    have := computableInLogSpace_natMod2Eq0.comp hidx
    logspace [rawEdgeEndpoint]
  have hep_a := hep ha_f hea
  have hep_b := hep hb_f heb
  have heq_ab := ComputableInLogSpace.equal ha_f hb_f
  have heq_ep := ComputableInLogSpace.equal hep_a hep_b
  have heq_div := ComputableInLogSpace.equal ha_div hb_div
  logspace [thresholdAdjEntry]

private theorem thresholdAdjEntry_eq_matrix (q : WeightedGraphEdgeQuery)
    (hi : q.queryIdx < q.edges.length) :
    let N := 2 * q.edges.length
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩).matrix =
    (List.range (N * N)).map fun k => thresholdAdjEntry (k, q) := by
  intro N
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk_lt : k < N * N := by simpa using hk
  have hN_pos : 0 < N := by omega
  have hget_m := STCONInstance.getD_matrix
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩)
    ⟨k / N, (Nat.div_lt_iff_lt_mul hN_pos).mpr hk_lt⟩ ⟨k % N, Nat.mod_lt k hN_pos⟩
  have hidx_eq : k / N * N + k % N = k := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod k N
  rw [List.getD_eq_getElem?_getD, hidx_eq, List.getElem?_eq_getElem hk, Option.getD_some] at hget_m
  rw [hget_m, List.getElem_map, List.getElem_range]
  dsimp only [thresholdAdj, thresholdAdjEntry]
  rw [ite_eq_left hk_lt]
  split_ifs with hab hep hdiv
  · rfl
  · rfl
  · congr 1
    have hj_lt : k / N / 2 < q.edges.length := by
      have : k / N < N := (Nat.div_lt_iff_lt_mul hN_pos).mpr hk_lt
      omega
    rw [Bool.eq_iff_iff, rawEdgeLighter, edgeWeightLt, decide_eq_true_iff,
      msfTieWeight_lt_iff_of_lt hj_lt hi, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
  · rfl

private theorem computableInLogSpace_thresholdUSTCON :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      thresholdUSTCON q.numVerts q.edges q.queryIdx) encWeightedGraphEdgeQuery encUSTCON := by
  have hedges := encWeightedGraphEdgeQuery_edges_logSpace
  have hqIdx := encWeightedGraphEdgeQuery_queryIdx_logSpace
  have hmU := ComputableInLogSpace.listLength.comp hedges
  have hmN := listLength_nat_logSpace hedges
  have hm_le : ∀ q : WeightedGraphEdgeQuery,
      q.edges.length ≤ (encWeightedGraphEdgeQuery q).length := fun q =>
    (length_le_length_encList encRawWeightedEdge q.edges).trans
      (encWeightedGraphEdgeQuery_edges_length_le q)
  have hN_U : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hmU).congr_fun fun _ => Nat.mul_comm 2 _
  have hN_N := hN_U.unaryToBinary_inSpace.computableInLogSpace
  have hN_poly := polyBounded_of_le_mul_len (encA := encWeightedGraphEdgeQuery)
    (f := fun q => 2 * q.edges.length) 2 fun q => by
      have := hm_le q
      omega
  have hs_U : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 (clamp_toUnary_logSpace hqIdx hmN hm_le)).congr_fun
      fun _ => Nat.mul_comm 2 _
  have := ComputableInLogSpace.unaryAdd hs_U (ComputableInLogSpace.const 1)
  have := computableInLogSpace_natSq_of_polyBounded hN_N hN_poly
  have hN2_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => (2 * q.edges.length) * (2 * q.edges.length)) :=
    PolyBounded.of_forall_le 4 2 fun q => by
      have := hm_le q
      nlinarith
  have := computableInLogSpace_mapRangeBool ‹_› hN2_poly
    (computableInLogSpace_thresholdAdjEntry hN_N hN_poly)
  have hfull : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      if q.queryIdx < q.edges.length then
        (List.replicate (2 * q.edges.length) true ++
          [false] ++ (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
            true ++ [false] ++
            (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0) + 1) true
              ++ [false]))) ++
          (List.range ((2 * q.edges.length) * (2 * q.edges.length))).map
            (fun k => thresholdAdjEntry (k, q))
      else encUSTCON USTCONInstance.edgeTwo) encWeightedGraphEdgeQuery encBits := by logspace
  refine hfull.congr fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only [encUSTCON, Function.Embedding.coeFn_mk, USTCONInstance.encode,
      USTCONInstance.toSTCONInstance, STCONInstance.encode, thresholdUSTCON]
    rw [dite_eq_left hi]
    simp only [encBits_apply, List.append_assoc, List.cons_append, List.nil_append,
      thresholdAdjEntry_eq_matrix q hi]
  · simp [thresholdUSTCON, hi]

private theorem computableInLogSpace_canonicalMSFEdgeSelected :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx)
      encWeightedGraphEdgeQuery encBool := by
  classical
  have := listLength_nat_logSpace encWeightedGraphEdgeQuery_edges_logSpace
  have := computableInLogSpace_rawEdgeAt encWeightedGraphEdgeQuery_edges_logSpace
    encWeightedGraphEdgeQuery_queryIdx_logSpace
  have := Cslib.USTCON.computableInLogSpace_decide.comp computableInLogSpace_thresholdUSTCON
  refine (by logspace : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
    decide (q.queryIdx < q.edges.length) &&
      (rawEdgeValid q.numVerts (q.edges.getD q.queryIdx ⟨0, 0, 0⟩) &&
        !(decide (thresholdUSTCON q.numVerts q.edges q.queryIdx ∈ USTCON))))
    encWeightedGraphEdgeQuery encBool).congr_fun fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · dsimp only [canonicalMSFEdgeSelected, Function.comp_apply]
    rw [dite_eq_left hi, decide_eq_true hi, Bool.true_and,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    congr 2
    rw [Bool.eq_iff_iff, rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges]
    exact decide_eq_true_iff.symm
  · simp [canonicalMSFEdgeSelected, hi]

/-! ### Bit-Column Summation and Logspace Weight-Threshold Decision -/

private theorem list_count_true_map {α : Type*} (l : List α) (f : α → Bool) :
    (l.map f).count true = (l.map fun x => if f x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih, Nat.add_comm]

private def msfColSum (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i &&
        (edges.getD i ⟨0, 0, 0⟩).weight.testBit k then 1 else 0).sum

private theorem msfColSum_le_length (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) :
    msfColSum numVerts edges k ≤ edges.length := by
  rw [msfColSum, ← list_count_true_map]
  exact (List.count_le_length).trans_eq (by simp)

private theorem computableInLogSpace_msfColSum :
    ComputableInLogSpace
      (fun p : ℕ × WeightedGraphWeightBound => msfColSum p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedGraphWeightBound) encNat := by
  let encIn := encProd encNat encWeightedGraphWeightBound
  let instOf : ℕ × (ℕ × WeightedGraphWeightBound) → WeightedGraphWeightBound := fun (_, (_, w)) => w
  let bitOf : ℕ × (ℕ × WeightedGraphWeightBound) → ℕ := fun (_, (k, _)) => k
  have hmN := listLength_nat_logSpace (encWeightedGraphWeightBound_edges_logSpace.comp
    (ComputableInLogSpace.snd encNat encWeightedGraphWeightBound))
  have hm_poly : PolyBounded (fun p : ℕ × WeightedGraphWeightBound => (encIn p).length)
      (fun p : ℕ × WeightedGraphWeightBound => p.snd.edges.length) :=
    polyBounded_of_le_mul_len 1 fun p => by
      have := (edges_length_le_weightBound p.snd).trans
        (length_le_encProd_right encNat encWeightedGraphWeightBound p)
      dsimp only [encIn]
      omega
  have hinst : ComputableInLogSpace instOf (encProd encNat encIn) encWeightedGraphWeightBound := by
    logspace [instOf]
  have hbitIdx : ComputableInLogSpace bitOf (encProd encNat encIn) encNat := by logspace [bitOf]
  have hes : ComputableInLogSpace (fun q => (instOf q).edges)
      (encProd encNat encIn) encWeightedEdgeList := by logspace
  have htoQ : ComputableInLogSpace
      (fun q => WeightedGraphEdgeQuery.mk (instOf q).numVerts (instOf q).edges q.fst)
      (encProd encNat encIn) encWeightedGraphEdgeQuery :=
    (by logspace : ComputableInLogSpace (fun q =>
      ((instOf q).numVerts, (instOf q).edges, q.fst)) (encProd encNat encIn)
      (encProd encNat (encProd encWeightedEdgeList encNat))).congr fun _ => rfl
  have := computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ
  have := computableInLogSpace_rawEdgeAt hes (ComputableInLogSpace.fst encNat encIn)
  have := computableInLogSpace_bitsGetElem?.comp' (by logspace : ComputableInLogSpace
    (fun q => (encNat ((instOf q).edges.getD q.fst ⟨0, 0, 0⟩).weight, bitOf q))
    (encProd encNat encIn) (encProd encBits encNat))
  have hbits := computableInLogSpace_mapRangeBool hmN hm_poly
    (by logspace : ComputableInLogSpace (fun q =>
      canonicalMSFEdgeSelected (instOf q).numVerts (instOf q).edges q.fst &&
        ((encNat ((instOf q).edges.getD q.fst ⟨0, 0, 0⟩).weight)[bitOf q]?).getD false)
      (encProd encNat encIn) encBool)
  exact ((ComputableInLogSpace.bitsCount true).unaryToBinary.comp hbits).congr_fun fun p => by
    simp only [Function.comp_apply, msfColSum, instOf, bitOf, encNat_apply,
      bits_getElem?_getD_eq_testBit]
    exact (list_count_true_map _ _).symm

private theorem list_sum_mod_two_pow (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ k)).sum % 2 ^ k = l.sum % 2 ^ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

private theorem list_sum_mod_two_pow_succ (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ (k + 1))).sum =
      (l.map (· % 2 ^ k)).sum + 2 ^ k * (l.map fun x => if x.testBit k then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih, Nat.mod_two_pow_succ_testBit]
    cases a.testBit k <;> simp <;> ring

private theorem list_sum_carry_and_bit (l : List ℕ) (k : ℕ) :
    let c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
    let col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
    (l.map (· % 2 ^ (k + 1))).sum / 2 ^ (k + 1) = (c + col) / 2 ∧
      l.sum.testBit k = decide (1 ≤ (c + col) % 2) := by
  dsimp only
  set c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
  set col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
  have hdiv : 2 ^ k * c + l.sum % 2 ^ k = (l.map (· % 2 ^ k)).sum := by
    rw [← list_sum_mod_two_pow l k]
    exact Nat.div_add_mod _ _
  have hq : 2 * ((c + col) / 2) + (c + col) % 2 = c + col := Nat.div_add_mod _ _
  have hlt : l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) < 2 ^ (k + 1) := by
    have hr : (c + col) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (c + col) two_pos)
    have hrem := Nat.mod_lt l.sum (Nat.two_pow_pos k)
    rw [pow_succ]
    nlinarith [Nat.two_pow_pos k]
  have hsucc : (l.map (· % 2 ^ (k + 1))).sum =
      2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
    calc (l.map (· % 2 ^ (k + 1))).sum
        = (l.map (· % 2 ^ k)).sum + 2 ^ k * col := list_sum_mod_two_pow_succ l k
      _ = 2 ^ k * (c + col) + l.sum % 2 ^ k := by
          rw [← hdiv]
          ring
      _ = 2 ^ k * (2 * ((c + col) / 2) + (c + col) % 2) + l.sum % 2 ^ k := by rw [hq]
      _ = 2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
          rw [pow_succ]
          ring
  refine ⟨by rw [hsucc, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlt, add_zero],
    ?_⟩
  have hmod : l.sum % 2 ^ (k + 1) = l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) := by
    rw [← list_sum_mod_two_pow l (k + 1), hsucc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [Nat.mod_two_pow_succ_testBit] at hmod
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  cases hb : l.sum.testBit k <;> simp [hb] at hmod ⊢
  · nlinarith
  · have : (c + col) % 2 = 1 := by nlinarith
    omega

private structure MSFWeightReg where
  k : ℕ
  carry : ℕ
  le : Bool

private enc_structure encMSFReg : MSFWeightReg logspace where
  k : encNat,
  carry : encNat,
  le : encBool

private def msfWeightLeStep (p : MSFWeightReg × WeightedGraphWeightBound) :
    Option MSFWeightReg :=
  let (r, inst) := p
  let limit := 2 * (encWeightedGraphWeightBound inst).length + 1
  if limit ≤ r.k then none
  else
    let col := msfColSum inst.numVerts inst.edges r.k
    let tot := r.carry + col
    let sBit := decide (1 ≤ tot % 2)
    let bBit := (encNat inst.weightBound)[r.k]?.getD false
    some ⟨r.k + 1, tot / 2, if sBit != bBit then bBit else r.le⟩

private theorem msfWeightLeStep_inSpace :
    ComputableInSpaceWithOutput msfWeightLeStep
      (encProd encMSFReg encWeightedGraphWeightBound) (encOption encMSFReg)
      (fun p => (encMSFReg p.fst).length +
        Nat.log2 (encWeightedGraphWeightBound p.snd).length) := by
  have hcov : CoversContext encMSFReg encWeightedGraphWeightBound
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    .refl _
  have hL := inSpace_context_of_le_len
    (computableInLogSpace_bitsLength.comp (by logspace : ComputableInLogSpace
      (fun p : MSFWeightReg × WeightedGraphWeightBound => encWeightedGraphWeightBound p.snd)
      (encProd encMSFReg encWeightedGraphWeightBound) encBits))
    (fun _ => le_rfl)
  have hcol := inSpace_context_of_le_len
    (computableInLogSpace_msfColSum.comp (by logspace : ComputableInLogSpace
      (fun p : MSFWeightReg × WeightedGraphWeightBound => (p.fst.k, p.snd))
      (encProd encMSFReg encWeightedGraphWeightBound) (encProd encNat encWeightedGraphWeightBound)))
    (fun p => (msfColSum_le_length p.snd.numVerts p.snd.edges p.fst.k).trans
      (edges_length_le_weightBound p.snd))
  have hbBit := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false)
    (inSpace_context_bitsGetElem? encWeightedGraphWeightBound_weightBound_logSpace
      encMSFReg_k_logSpace)
  space [msfWeightLeStep]

private def msfWeightList (inst : WeightedGraphWeightBound) : List ℕ :=
  (List.range inst.edges.length).map fun i =>
    if canonicalMSFEdgeSelected inst.numVerts inst.edges i then
      (inst.edges.getD i ⟨0, 0, 0⟩).weight
    else 0

private theorem msfWeightList_sum_lt (inst : WeightedGraphWeightBound) :
    let steps := 2 * (encWeightedGraphWeightBound inst).length + 1
    (msfWeightList inst).sum < 2 ^ steps ∧ inst.weightBound < 2 ^ steps := by
  intro steps
  set L0 := (encWeightedGraphWeightBound inst).length
  have hwb_lt : inst.weightBound < 2 ^ steps :=
    (nat_lt_two_pow_encLen inst.weightBound).trans_le (Nat.pow_le_pow_right two_pos (by
      have := encWeightedGraphWeightBound_weightBound_length_le inst
      dsimp only [steps]
      omega))
  refine ⟨?_, hwb_lt⟩
  have hbound : ∀ x ∈ msfWeightList inst, x ≤ 2 ^ L0 := fun x hx => by
    simp only [msfWeightList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    split_ifs
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hlen : (encNat inst.edges[i].weight).length ≤ L0 :=
        (encRawWeightedEdge_weight_length_le _).trans
          ((length_le_encList_of_mem encRawWeightedEdge (List.getElem_mem hi)).trans
            (encWeightedGraphWeightBound_edges_length_le inst))
      exact ((nat_lt_two_pow_encLen _).trans_le (Nat.pow_le_pow_right two_pos hlen)).le
    · exact Nat.zero_le _
  have hlen_le : (msfWeightList inst).length ≤ L0 := by
    simpa only [msfWeightList, List.length_map, List.length_range] using
      edges_length_le_weightBound inst
  calc (msfWeightList inst).sum ≤ (msfWeightList inst).length * 2 ^ L0 :=
        (List.sum_le_length_nsmul _ _ hbound).trans_eq (smul_eq_mul ..)
    _ ≤ L0 * 2 ^ L0 := Nat.mul_le_mul_right _ hlen_le
    _ < 2 ^ L0 * 2 ^ L0 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos L0)
    _ = 2 ^ (2 * L0) := by rw [← pow_add, two_mul]
    _ < 2 ^ (2 * L0 + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos (2 * L0)
        omega

private theorem computableInLogSpace_msfWeightLe :
    ComputableInLogSpace
      (fun inst : WeightedGraphWeightBound =>
        decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound))
      encWeightedGraphWeightBound encBool := by
  let traj (inst : WeightedGraphWeightBound) (j : ℕ) : MSFWeightReg :=
    ⟨j, ((msfWeightList inst).map (· % 2 ^ j)).sum / 2 ^ j,
      decide ((msfWeightList inst).sum % 2 ^ j ≤ inst.weightBound % 2 ^ j)⟩
  let steps (inst : WeightedGraphWeightBound) : ℕ :=
    2 * (encWeightedGraphWeightBound inst).length + 1
  have hcol_eq (inst : WeightedGraphWeightBound) (j : ℕ) :
      ((msfWeightList inst).map fun x => if x.testBit j then 1 else 0).sum =
        msfColSum inst.numVerts inst.edges j := by
    simp only [msfWeightList, List.map_map, msfColSum]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    cases canonicalMSFEdgeSelected inst.numVerts inst.edges i <;> simp
  have hloop := ComputableInSpaceWithOutput.loopWith (encA := encWeightedGraphWeightBound)
    (encR := encMSFReg) (step := msfWeightLeStep) (init := fun _ => (⟨0, 0, true⟩ : MSFWeightReg))
    (S := fun _ => 0)
    (B := fun inst => 8 * (Nat.log2 (encWeightedGraphWeightBound inst).length + 4))
    traj steps (budget_const (⟨0, 0, true⟩ : MSFWeightReg)) msfWeightLeStep_inSpace
    (fun inst => by simp [traj, Nat.mod_one])
    (fun inst j hj => by
      dsimp only [msfWeightLeStep, traj]
      have hnot : ¬ (2 * (encWeightedGraphWeightBound inst).length + 1 ≤ j) := by
        dsimp only [steps] at hj
        omega
      simp only [hnot, ↓reduceIte]
      have hcb := list_sum_carry_and_bit (msfWeightList inst) j
      dsimp only at hcb
      rw [hcol_eq inst j] at hcb
      rw [hcb.1, ← hcb.2]
      congr 2
      rw [encNat_apply, bits_getElem?_getD_eq_testBit]
      exact bitCompare_step false (msfWeightList inst).sum inst.weightBound j)
    (fun inst => by simp [msfWeightLeStep, traj, steps])
    (fun inst j hj => by
      have hj_le : j ≤ 2 * (encWeightedGraphWeightBound inst).length + 1 := hj
      have hsz_j : (encNat j).length ≤ Nat.log2 (encWeightedGraphWeightBound inst).length + 3 := by
        rw [length_encNat_eq_size]
        have := Nat.lt_log2_self (n := (encWeightedGraphWeightBound inst).length)
        exact Nat.size_le.mpr (by
          rw [pow_succ, pow_succ, pow_succ]
          omega)
      have hc_le : ((msfWeightList inst).map (· % 2 ^ j)).sum / 2 ^ j ≤
          (encWeightedGraphWeightBound inst).length := by
        have hsum : ((msfWeightList inst).map (· % 2 ^ j)).sum ≤
            2 ^ j * (msfWeightList inst).length := by
          rw [Nat.mul_comm, ← List.length_map (· % 2 ^ j)]
          exact (List.sum_le_length_nsmul _ (2 ^ j) fun x hx => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
            exact (Nat.mod_lt a (Nat.two_pow_pos j)).le).trans_eq (smul_eq_mul ..)
        exact (Nat.div_le_of_le_mul hsum).trans <| by
          simpa only [msfWeightList, List.length_map, List.length_range] using
            edges_length_le_weightBound inst
      have hsz_c := length_encNat_le_log2 hc_le
      enc_len [traj, encMSFReg_apply])
  have hres : ComputableInSpaceWithOutput (fun inst => (traj inst (steps inst)).le)
      encWeightedGraphWeightBound encBool
      (fun inst => Nat.log2 (encWeightedGraphWeightBound inst).length) :=
    (encMSFReg_le_budget hloop).weaken ⟨40, fun _ => by
      dsimp only
      omega⟩
  refine hres.computableInLogSpace.congr_fun fun inst => ?_
  dsimp only [traj]
  obtain ⟨hsum_lt, hwb_lt⟩ := msfWeightList_sum_lt inst
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hwb_lt]
  rfl

/-! ### Logspace Total Decoders for Encoded MSF Languages -/

private def decodeNat (w : List Bool) : ℕ :=
  if w.foldl (fun _ b => b) true then ofBits w else 0

private theorem decodeNat_encNat (n : ℕ) : decodeNat (encNat n) = n := by
  have hlast : (encNat n).foldl (fun _ b => b) true = true := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b m h ih =>
      rw [encNat_apply, Nat.bits_append_bit m b h]
      cases hm : m.bits with
      | nil =>
        have : m = 0 := encNat.injective (by simp [encNat_apply, hm])
        simp [h this]
      | cons _ _ =>
        rw [List.foldl_cons]
        simpa [encNat_apply, hm] using ih
  dsimp only [decodeNat]
  rw [hlast]
  simp

private theorem computableInLogSpace_decodeNat :
    ComputableInLogSpace decodeNat encBits encNat := by
  have hlast : ComputableInLogSpace (fun w : List Bool => w.foldl (fun _ b => b) true)
      encBits encBool := ComputableInLogSpace.bitsFoldl (fun _ b => b) true
  refine (by logspace : ComputableInLogSpace
      (fun w : List Bool => if w.foldl (fun _ b => b) true then w else [])
      encBits encBits).congr fun w => ?_
  by_cases h : w.foldl (fun _ b => b) true = true
  · have henc : encNat (ofBits w) = w := by
      rcases w.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
      · rfl
      · have hb : b = true := by simpa [List.foldl_append] using h
        subst hb
        simp [encNat_apply]
    simp [decodeNat, h, henc]
  · simp [decodeNat, h]

private def natLogSpaceDecoder : Decoder encNat where
  decode := decodeNat
  decode_enc := decodeNat_encNat
  computable := computableInLogSpace_decodeNat.computableInPolyTime.exists_degree

private def rawEdgeDecoder : Decoder encRawWeightedEdge :=
  (natLogSpaceDecoder.pair (natLogSpaceDecoder.pair natLogSpaceDecoder)).map
    (fun (u, v, wt) => ⟨u, v, wt⟩) (fun e => (e.u, e.v, e.weight))
    (fun _ => rfl) (fun _ => rfl)

private def tripleDecoder : Decoder (encProd encNat (encProd encWeightedEdgeList encNat)) :=
  natLogSpaceDecoder.pair (rawEdgeDecoder.list.pair natLogSpaceDecoder)

private theorem tripleDecoder_logSpace :
    ComputableInLogSpace tripleDecoder.decode encBits
      (encProd encNat (encProd encWeightedEdgeList encNat)) := by
  have hn : ComputableInLogSpace natLogSpaceDecoder.decode encBits encNat :=
    computableInLogSpace_decodeNat
  have he : ComputableInLogSpace rawEdgeDecoder.decode encBits encRawWeightedEdge :=
    (Decoder.pair_logSpace hn (Decoder.pair_logSpace hn hn)).congr fun _ => rfl
  exact Decoder.pair_logSpace hn (Decoder.pair_logSpace (Decoder.list_logSpace he) hn)

private theorem image_mem_L_of_decoder {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (D : Decoder enc) (hd_log : ComputableInLogSpace D.decode encBits enc) (hA : A ∈ L enc) :
    (enc '' A : Set (List Bool)) ∈ L encBits := by
  obtain ⟨f, hf, hAf⟩ := hA
  have hre : ComputableInLogSpace (fun w => enc (D.decode w)) encBits encBits :=
    hd_log.congr fun _ => rfl
  have heq := ComputableInLogSpace.equal hre ComputableInLogSpace.id
  have hf' : ComputableInLogSpace (fun w => f (D.decode w)) encBits encBool := hf.comp hd_log
  refine ⟨fun w => decide (enc (D.decode w) = w) && f (D.decode w), by logspace, fun w => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [D.decode_enc]
    exact ⟨rfl, (hAf a).mp ha⟩
  · rintro ⟨heq, hfw⟩
    exact ⟨D.decode w, (hAf _).mpr hfw, heq⟩

/-! ### Public `FL` Search, `L` Decision, and `LogspaceUniformNC 2` Membership Theorems -/

/-- **Deterministic `FL` MSF search** ([Reingold2008]; [NisanTaShma1995]): computing the exact
`edges.length`-bit indicator mask of the canonical minimum spanning forest is computable in
deterministic logarithmic space on `MultiTapeTM`. -/
theorem computableInLogSpace_canonicalMSFMask :
    ComputableInLogSpace
      (fun G : RawWeightedMultigraph => canonicalMSFMask G.numVerts G.edges)
      encWeightedMultigraph
      encBits := by
  have hmN := listLength_nat_logSpace encWeightedMultigraph_edges_logSpace
  have hm_poly : PolyBounded (fun G => (encWeightedMultigraph G).length)
      (fun G : RawWeightedMultigraph => G.edges.length) :=
    polyBounded_of_le_mul_len 1 fun G => by
      have hle := (length_le_length_encList encRawWeightedEdge G.edges).trans
        (encWeightedMultigraph_edges_length_le G)
      omega
  have htoQ : ComputableInLogSpace
      (fun p : ℕ × RawWeightedMultigraph =>
        WeightedGraphEdgeQuery.mk p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedMultigraph) encWeightedGraphEdgeQuery :=
    (by logspace : ComputableInLogSpace (fun p : ℕ × RawWeightedMultigraph =>
      (p.2.numVerts, p.2.edges, p.1)) (encProd encNat encWeightedMultigraph)
      (encProd encNat (encProd encWeightedEdgeList encNat))).congr fun _ => rfl
  exact computableInLogSpace_mapRangeBool hmN hm_poly
    (computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ)

/-- **`L` decision membership for MSF edge-membership** [Reingold2008]. -/
theorem MinSpanningForestEdgeMem_mem_L :
    MinSpanningForestEdgeMem ∈ L encWeightedGraphEdgeQuery :=
  ⟨fun q => canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx,
    computableInLogSpace_canonicalMSFEdgeSelected, fun _ => Iff.rfl⟩

/-- **`L` decision membership for MSF total-weight threshold** [Reingold2008]. -/
theorem MinSpanningForestWeightLe_mem_L :
    MinSpanningForestWeightLe ∈ L encWeightedGraphWeightBound :=
  ⟨fun inst => decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound),
    computableInLogSpace_msfWeightLe, fun inst => by simp [MinSpanningForestWeightLe]⟩

private theorem L_subset_LogspaceUniformNC_two : L encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  obtain ⟨_, _, _, _, _, h⟩ := L_subset_NL hA
  exact mem_LogspaceUniformNC_two_of_recognizesInSpace h.recognizesInSpace

/-- **`L`-uniform `NC²` decision membership for encoded MSF edge-membership** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestEdgeMem_image_mem_LUniformNC_two :
    (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two <| image_mem_L_of_decoder
    (tripleDecoder.map (fun (n, es, i) => ⟨n, es, i⟩) (fun q => (q.numVerts, q.edges, q.queryIdx))
      (fun _ => rfl) (fun _ => rfl))
    (tripleDecoder_logSpace.congr fun _ => rfl) MinSpanningForestEdgeMem_mem_L

/-- **`L`-uniform `NC²` decision membership for encoded MSF total-weight threshold** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestWeightLe_image_mem_LUniformNC_two :
    (encWeightedGraphWeightBound '' MinSpanningForestWeightLe : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two <| image_mem_L_of_decoder
    (tripleDecoder.map (fun (n, es, b) => ⟨n, es, b⟩)
      (fun q => (q.numVerts, q.edges, q.weightBound)) (fun _ => rfl) (fun _ => rfl))
    (tripleDecoder_logSpace.congr fun _ => rfl) MinSpanningForestWeightLe_mem_L

end Cslib.Circuits.Boolean.ParallelMSF
