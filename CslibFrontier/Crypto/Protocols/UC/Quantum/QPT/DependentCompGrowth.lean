/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Normalize
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# State growth under composition with dependent ports

`AsymComp.runFrom_growth` bounds the encoded callee state by charging each
imported call of an activation. The budget applies after normalizing replies
at the middle cap. Each reply reached by the linked program already fits that
cap, so normalization leaves its continuation unchanged.

`AsymComp.runFrom_nonincreasing` specializes the same induction to a state
measure that cannot increase. It needs no call budget.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.AsymComp

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

private theorem support_changePos {V α : Type} (pos pos' : WirePos V)
    (p : PPTParam n) (prog : ProbOracleComp (QPorts V (LI p.secParam) (I p.secParam)) α) :
    OracleComp.support (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound prog) ⊆
      OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound prog) := by
  let φ := Function.extend pos pos' (fun _ => 0)
  have hpos (v : V) : pos' v = φ (pos v) := (pos.injective.extend_apply _ _ _).symm
  rw [← simulate_remapQuery_qLowerWith (iI.atParam p.secParam) (li p.secParam) pos pos' φ hpos]
  exact ProbOracleComp.support_simulate_subset _ _

private theorem support_device {W V : Type} (pos : WirePos W) (pos' : WirePos V)
    (f : W ↪ V) (op : QOp W) :
    OracleComp.support (lowerOp (Ch := iI.Channel) pos' (op.map f)) ⊆
      OracleComp.support (lowerOp (Ch := iJ.Channel) pos op) := by
  let φ := Function.extend pos (f.trans pos') (fun _ => 0)
  have hp (v : W) : (f.trans pos') v = φ (pos v) := (pos.injective.extend_apply _ _ _).symm
  let d : (DeviceOperation ⊕ iJ.Channel) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
    Sum.elim (fun k => id <$> remapQuery (Ch := iI.Channel) φ (.inl k, r.2)) (fun _ => pure []) r.1
  rw [lowerOp_map,
      ← simulate_lowerOp_of_remap d φ id (fun _ _ => rfl) (fun _ => rfl) pos (f.trans pos') hp]
  exact ProbOracleComp.support_simulate_subset _ _

private theorem runFrom_measure (p : PPTParam n)
    (cap g : ℕ) (fits : QMachine.SupportedRepliesFit B iI iJ li p cap)
    (measure : (B p.secParam p.corrupted).State → ℕ) (cost : ιJ p.secParam → ℕ)
    (step : ∀ j (pos : WirePos (OB p.secParam ⊕ LJ p.secParam j)) s
      (out : J p.secParam j × (B p.secParam p.corrupted).State),
      out ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam)
          pos p.replyBound
          (((B p.secParam p.corrupted).handle j).run s)) →
      measure out.2 ≤ measure s + cost j * g)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    {prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α} {k : ℕ}
    (hk : Cslib.OracleComp.IsCostBounded (portCost (WZ := W) cost)
      (normalizeImports (iJ.atParam p.secParam) cap prog) k)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) ∧
      measure out.2 ≤ measure s + k * g := by
  induction prog using ProbOracleComp.induction generalizing k s out with
  | pure r =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact ho)
    exact ⟨by simp, Nat.le_add_right _ _⟩
  | sample_bind j cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample] at ho
    simp only [bind_map_left, qLowerWith_bind, qLowerWith_sample] at ho
    obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
    obtain ⟨hq, hs⟩ := ih v (OracleComp.IsCostBounded.liftBind_iff.mp hk |>.2 v) s out hout
    rw [qLowerWith_bind, qLowerWith_sample]
    exact ⟨OracleComp.mem_supportWith_bind_iff.mpr ⟨v, hv, hq⟩, hs⟩
  | query_bind qry cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_query] at ho
    unfold normalizeImports Extraction.liftReply at hk
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query] at hk
    rcases qry with op | ⟨j, e⟩
    · rw [QMachine.host_handle_inl, bind_map_left, qLowerWith_bind, qLowerWith_query_inl] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      obtain ⟨hq, hs⟩ := ih v (OracleComp.IsCostBounded.liftBind_iff.mp hk |>.2 v) s out hout
      simp only [qLowerWith_bind, qpt_simps]
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨v, support_device pos pos' Function.Embedding.inl op hv, hq⟩, hs⟩
    · rw [QMachine.host_handle_inr, qLowerWith_bind, qLowerWith_simulate_wireMap] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      have hfit := fits j ((resolve e).trans pos') s v hv
      obtain ⟨hle, hnext⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hk
      have hcont : OracleComp.IsCostBounded (portCost cost)
        (normalizeImports (iJ.atParam p.secParam) cap
          (cont (normalizeImportedReply (iJ.atParam p.secParam) cap j v.1))) (k - cost j) :=
        hnext v.1
      rw [normalizeImportedReply_eq (iJ.atParam p.secParam) hfit] at hcont
      obtain ⟨hq, hs⟩ := ih v.1 hcont v.2 out hout
      have hb := step j ((resolve e).trans pos') s v hv
      simp only [qLowerWith_bind, qpt_simps]
      refine ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨v.1, (iJ.atParam p.secParam).mem_support_decodeReply_query j v.1 hfit _, hq⟩, ?_⟩
      have := Nat.mul_le_mul_right g (show cost j ≤ k from hle)
      rw [Nat.sub_mul] at hs
      omega

/-- The caller result is in the support of its own certified lowering, and
only actual calls of the callee contribute to the callee's additive growth. -/
theorem runFrom_growth (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n)
    (cap g : ℕ) (fits : QMachine.SupportedRepliesFit B iI iJ li p cap)
    (hg : ∀ j, b.growth p (iJ.request p.secParam j) ≤ g)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    {prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α} {k : ℕ}
    (hk : Cslib.OracleComp.IsCostBounded (portCost (WZ := W) (fun _ => 1))
      (normalizeImports (iJ.atParam p.secParam) cap prog) k)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) ∧
      ((b.codec p.secParam p.corrupted).enc out.2).length ≤
        ((b.codec p.secParam p.corrupted).enc s).length + k * g := by
  refine runFrom_measure (B := B) (li := li) (lj := lj) (iI := iI) (iJ := iJ)
    p cap g fits
    (fun s => ((b.codec p.secParam p.corrupted).enc s).length) (fun _ => 1)
    (fun j place s out h => ?_) pos pos' hk s out ho
  rw [Nat.one_mul]
  refine (b.preserve p (iJ.channel p.secParam j, iJ.request p.secParam j) s
    (iJ.reply p.secParam j out.1, (b.codec p.secParam p.corrupted).enc out.2) ?_).trans
    (Nat.add_le_add_left (hg j) _)
  unfold qWordHandleDep qWordHandle
  dsimp -zeta only
  rw [iJ.decodeQuery_request, WordCodec.decode_enc]
  exact OracleComp.mem_supportWith_map_iff.mpr
    ⟨out, support_changePos _ place p _ h, rfl⟩

/-- Every result of the linked caller is also possible when its imported replies may be arbitrary
well-encoded replies of length at most `cap`. Any nonincreasing measure of the callee's
state stays nonincreasing throughout the call. This requires no clock or certificate. -/
theorem runFrom_nonincreasing (p : PPTParam n)
    (cap : ℕ) (fits : QMachine.SupportedRepliesFit B iI iJ li p cap)
    (measure : (B p.secParam p.corrupted).State → ℕ)
    (step : ∀ j (pos : WirePos (OB p.secParam ⊕ LJ p.secParam j)) s
      (out : J p.secParam j × (B p.secParam p.corrupted).State),
      out ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound
          (((B p.secParam p.corrupted).handle j).run s)) →
      measure out.2 ≤ measure s)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    (prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) ∧
      measure out.2 ≤ measure s :=
  runFrom_measure (B := B) (li := li) (lj := lj) (iI := iI) (iJ := iJ)
    p cap 0 fits measure (fun _ => 0) step
    pos pos' (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by
      rcases q with _ | _ | _ <;> rfl) (normalizeImports (iJ.atParam p.secParam) cap prog))
      s out ho

end
end Cslib.Crypto.Protocols.UC.Quantum.AsymComp
