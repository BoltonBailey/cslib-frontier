/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionMachine
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionStep
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Finset

/-!
# The leaves of the fast contraction algorithm

The cost of the leaves of the native recursion of Theorem D.1 of [OpenAI2026ETH]
(`Cslib.Circuits.Frontier.FastContraction.leafCertificate ce`, for a native certificate `ce` of the
entry procedure of the roots), the leaf clause of the resource analysis
`Cslib.Complexity.CountingSimulation.FastAnalysis`. A leaf sums directly over the `2 ^ M` edge
assignments of a call with `M` edges, with polynomially many entry evaluations each (§D.4.7,
p. 64). The entry of a packet vertex costs `(m + 2) ^ L` for `m` target modes and `L` row ports,
the source's `exp(O(L log s))` (§D.4.6, p. 63), and the entry of a root costs what `ce` costs.

**The cost of a leaf** (`FastContraction.leafCertificate_le`): with at most `R` target modes and
`Λ` row ports per vertex, and roots costing time at most `E` and space at most `ES` in `ce`, time
`K (n + R + ES + 1) ^ K 2 ^ M ((R + 2) ^ Λ + E)` and space `K (n + R + ES + 1) ^ K` on a call of
encoded length `n`, from the bounds of direct summation
(`DescribedNetwork.contractionCertificate_le`) and of the evaluator of descriptors
(`VertexDesc.entryCertificate_le`). A root's output is at most a constant times `ES + 1` long,
since a native certificate charges its output to its space bound. For tables the root costs are
polynomial, which gives time `K (n + 1) ^ K 2 ^ M (A p + 2) ^ A` with the packet shape
(`FastContraction.leafCertificate_tableEntry_le_of_packetShape`).

**The packet shape** (`FastContraction.PacketShape`). Every packet vertex of a call of the
recursion has `i < a ≤ ⌊log₂ s⌋ / 32768`, `2 ^ (i + 1)` tiles, at most `p` exponents per tile, and
row ports in distinct slots below `2 ^ a`. So, with `A = 2 ^ (⌊log₂ s⌋ / 32768)`, it has at most
`A p` target modes and `A` row ports. The root has no packets, and the shape passes to the native
children of a well-formed active call (`FastContraction.packetShape_child`): a retained vertex
keeps its descriptor, and the row ports of a new packet are edges of one packet of the packing,
in distinct slots (`NativeChild.desc_of_mem_nativeChild`).

**The leaf bound** (`FastContraction.exists_leafCertificate_le`). For `s ≤ m ≤ C s`, a leaf with
the packet shape and at most `2 m` edges takes time `K (n + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋)` and space
`K (n + 1) ^ K`, provided that from some `s₀` on it has at most `leafSize m` edges and precision at
most `m ^ c`: then `2 ^ M ≤ 2 ^ (C s / √⌊log₂ s⌋)`, and `(A p + 2) ^ A` is
`2 ^ O(s ^ (1 / 32768) log s)` (`FastContraction.exists_packetFactor_le`). Below `s₀` everything
but a polynomial in `n` is a constant (`FastContraction.exists_leafFactor_le`). With an entry
procedure whose roots cost time `E` and space `ES`, the leaf takes time
`K (n + ES + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋) (E + 1)` and space `K (n + ES + 1) ^ K`
(`FastContraction.exists_leafCertificate_le_of_entry`).

## Main definitions

* `Cslib.Circuits.Frontier.FastContraction.PacketShape`: the shape of the packets of a call.

## Main results

* `Cslib.Circuits.Frontier.FastContraction.leafCertificate_le`: the cost of a leaf.
* `Cslib.Circuits.Frontier.FastContraction.packetShape_root`,
  `Cslib.Circuits.Frontier.FastContraction.packetShape_child`: the packet shape on the reached
  calls.
* `Cslib.Circuits.Frontier.FastContraction.leafCertificate_le_of_packetShape`,
  `Cslib.Circuits.Frontier.FastContraction.leafCertificate_tableEntry_le_of_packetShape`: the cost
  of a leaf with the packet shape, and over tables.
* `Cslib.Circuits.Frontier.FastContraction.exists_leafFactor_le`: the factor `2 ^ M (A p + 2) ^ A`
  is subexponential.
* `Cslib.Circuits.Frontier.FastContraction.exists_leafCertificate_le`,
  `Cslib.Circuits.Frontier.FastContraction.exists_leafCertificate_le_of_entry`: the leaf bound of
  the resource analysis, over tables and with the costs of the root entries.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.6–§D.4.7,
  pp. 63–64.
-/

public section

namespace Cslib.Circuits.Frontier

namespace FastContraction

open GaloisRingArith NativePacket ChildCursor NativeRecovery ContractionSchedule NativeChild
  Cslib.GenericRAM Cslib.Algorithms.StackRecursion Turing.MultiTapeTM

variable {T : Type}

/-! ### Encoded lengths -/

section Lengths

variable (encT : T ↪ List Bool)

/-- The scale, the precision and the coefficients of the modulus are at most the encoded length
of a call. -/
theorem scale_add_prec_add_length_fl_le (x : Call T) :
    x.scale + x.prec + x.fl.length ≤ (encCall encT x).length := by
  have h := length_le_length_encList encNat x.fl
  obtain ⟨⟨s, d, b, p, fl, r⟩, D⟩ := x
  enc_len [Call.scale, Call.prec, Call.fl, encCall_apply, encCallFields, encParams_apply,
    encParamsFields] at h ⊢

/-- A vertex of a call is at most its encoded length. -/
theorem length_vertex_le {x : Call T} {v : List ℕ × VertexDesc T}
    (hv : v ∈ x.net.vertices) :
    (encProd (encList encNat) (VertexDesc.enc encT) v).length ≤ (encCall encT x).length := by
  have h := length_le_encList_of_mem (encProd (encList encNat) (VertexDesc.enc encT)) hv
  have h2 : (encList (encProd (encList encNat) (VertexDesc.enc encT)) x.net.vertices).length ≤
      (DescribedNetwork.encDescribed (VertexDesc.enc encT) x.net).length := by
    change _ ≤ (encProd encUnary (encList (encProd (encList encNat) (VertexDesc.enc encT)))
      (x.net.numEdges, x.net.vertices)).length
    enc_len
  have h3 := encCall_net_length_le encT x
  omega

/-- The number of vertices of a call is at most its encoded length. -/
theorem length_vertices_le (x : Call T) :
    x.net.vertices.length ≤ (encCall encT x).length := by
  have h := DescribedNetwork.length_numEdges_vertices_le (encT := VertexDesc.enc encT) x.net
  have h3 := encCall_net_length_le encT x
  omega

end Lengths

/-! ### The cost of a leaf -/

/-- Lift a monomial bound `x ≤ a * W ^ E` to `c * x ^ K ≤ c * a ^ K * W ^ D` for `E * K ≤ D`. -/
private theorem mul_pow_le_poly {c x a W E K D : ℕ} (hW : 1 ≤ W) (hx : x ≤ a * W ^ E)
    (hD : E * K ≤ D) : c * x ^ K ≤ c * a ^ K * W ^ D :=
  calc c * x ^ K ≤ c * (a * W ^ E) ^ K := by gcongr
    _ = c * a ^ K * W ^ (E * K) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ c * a ^ K * W ^ D := by gcongr

/-- The reduced coefficient lists against `W`. -/
private theorem rv_le {n W cf df cp dp : ℕ} (hnW : n + 1 ≤ W) :
    n * (2 * n + 3) + cf * (n + 1) ^ df * (2 * (cp * (n + 1) ^ dp) + 3) ≤
      (5 + cf * (2 * cp + 3)) * W ^ (2 + df + dp) := by
  have hW1 : 1 ≤ W := by omega
  have h1 : n * (2 * n + 3) ≤ 5 * W ^ (2 + df + dp) :=
    calc n * (2 * n + 3) ≤ 5 * W ^ 2 := by nlinarith
      _ ≤ 5 * W ^ (2 + df + dp) := by gcongr; omega
  have h2 : cf * (n + 1) ^ df * (2 * (cp * (n + 1) ^ dp) + 3) ≤
      cf * (2 * cp + 3) * W ^ (2 + df + dp) :=
    calc _ ≤ cf * W ^ df * ((2 * cp + 3) * W ^ dp) := by
          have : (n + 1) ^ dp ≤ W ^ dp := by gcongr
          have : 1 ≤ W ^ dp := Nat.one_le_pow _ _ hW1
          gcongr
          nlinarith
      _ = cf * (2 * cp + 3) * W ^ (df + dp) := by rw [pow_add]; ring
      _ ≤ cf * (2 * cp + 3) * W ^ (2 + df + dp) := by gcongr; omega
  rw [add_mul]
  omega

/-- The arithmetic of the time of a leaf. -/
private theorem time_assemble {Td Ti Ts cd dd ci di P X E k W A Zb c₁ c₂ E₀ K₁ K₂ : ℕ}
    (hW : 1 ≤ W) (hP : 1 ≤ P) (hX : 1 ≤ X) (hd : Td ≤ cd * W ^ dd) (hi : Ti ≤ ci * W ^ di)
    (hs : Ts ≤ (P * (k + 1) + 1) * (K₁ * (A + 1) ^ K₁ + 2 * (K₂ * X * Zb ^ K₂ + E)))
    (hk : k + 1 ≤ W) (hA : A + 1 ≤ c₁ * W ^ E₀) (hZ : Zb ≤ c₂ * W ^ E₀) :
    Td + (Ti + Ts) ≤ (2 * (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) + cd + ci) *
      W ^ (1 + E₀ * (K₁ + K₂) + dd + di) * P * (X + E) := by
  set F := E₀ * (K₁ + K₂)
  set S := W ^ (1 + F + dd + di)
  set Y := X + E
  have hA' : K₁ * (A + 1) ^ K₁ ≤ K₁ * c₁ ^ K₁ * W ^ F :=
    mul_pow_le_poly hW hA (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hZ' : K₂ * Zb ^ K₂ ≤ K₂ * c₂ ^ K₂ * W ^ F :=
    mul_pow_le_poly hW hZ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hF1 : 1 ≤ W ^ F := Nat.one_le_pow _ _ hW
  have hin : K₁ * (A + 1) ^ K₁ + 2 * (K₂ * X * Zb ^ K₂ + E) ≤
      (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) * W ^ F * Y := by
    have h1 : K₁ * (A + 1) ^ K₁ ≤ K₁ * c₁ ^ K₁ * W ^ F * Y :=
      hA'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : K₂ * X * Zb ^ K₂ ≤ K₂ * c₂ ^ K₂ * W ^ F * Y :=
      calc K₂ * X * Zb ^ K₂ = X * (K₂ * Zb ^ K₂) := by ring
        _ ≤ Y * (K₂ * c₂ ^ K₂ * W ^ F) := by gcongr; omega
        _ = K₂ * c₂ ^ K₂ * W ^ F * Y := by ring
    have h3 : E ≤ W ^ F * Y := (Nat.le_add_left E X).trans (Nat.le_mul_of_pos_left _ hF1)
    have he : (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) * W ^ F * Y =
        K₁ * c₁ ^ K₁ * W ^ F * Y + 2 * (K₂ * c₂ ^ K₂ * W ^ F * Y) + 2 * (W ^ F * Y) := by ring
    omega
  have hs' : Ts ≤ 2 * (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) * S * P * Y :=
    calc Ts ≤ (2 * P * W) * ((K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) * W ^ F * Y) :=
          hs.trans (Nat.mul_le_mul (by nlinarith) hin)
      _ = 2 * (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) * W ^ (1 + F) * P * Y := by
          rw [pow_add, pow_one]; ring
      _ ≤ _ := by
          have : W ^ (1 + F) ≤ S := Nat.pow_le_pow_right hW (by omega)
          gcongr
  have hPY : 1 ≤ P * Y := Nat.mul_pos hP (by omega)
  have hd' : Td ≤ cd * S * P * Y :=
    calc Td ≤ cd * S := hd.trans (by dsimp only [S]; gcongr; omega)
      _ ≤ cd * S * (P * Y) := Nat.le_mul_of_pos_right _ hPY
      _ = cd * S * P * Y := by ring
  have hi' : Ti ≤ ci * S * P * Y :=
    calc Ti ≤ ci * S := hi.trans (by dsimp only [S]; gcongr; omega)
      _ ≤ ci * S * (P * Y) := Nat.le_mul_of_pos_right _ hPY
      _ = ci * S * P * Y := by ring
  simp only [add_mul]
  omega

/-- The arithmetic of the space of a leaf. -/
private theorem space_assemble {Sd Si Ss cd dd ci di W A Zb c₁ c₂ E₀ K₁ K₂ ES : ℕ}
    (hW : 1 ≤ W) (hd : Sd ≤ cd * W ^ dd) (hi : Si ≤ ci * W ^ di)
    (hs : Ss ≤ K₁ * (A + 1) ^ K₁ + (K₂ * Zb ^ K₂ + ES)) (hA : A + 1 ≤ c₁ * W ^ E₀)
    (hESW : ES ≤ W) (hZ : Zb ≤ c₂ * W ^ E₀) :
    Sd + (Si + Ss) ≤ (K₁ * c₁ ^ K₁ + K₂ * c₂ ^ K₂ + cd + ci + 1) *
      W ^ (1 + E₀ * (K₁ + K₂) + dd + di) := by
  set S := W ^ (1 + E₀ * (K₁ + K₂) + dd + di)
  have hA' : K₁ * (A + 1) ^ K₁ ≤ K₁ * c₁ ^ K₁ * S :=
    mul_pow_le_poly hW hA (by rw [Nat.mul_add]; omega)
  have hZ' : K₂ * Zb ^ K₂ ≤ K₂ * c₂ ^ K₂ * S :=
    mul_pow_le_poly hW hZ (by rw [Nat.mul_add]; omega)
  have hWS : ES ≤ S := hESW.trans (Nat.le_self_pow (by omega) W)
  have hd' : Sd ≤ cd * S := hd.trans (by dsimp only [S]; gcongr; omega)
  have hi' : Si ≤ ci * S := hi.trans (by dsimp only [S]; gcongr; omega)
  simp only [add_mul, one_mul]
  omega

variable {encT : T ↪ List Bool} {ev : T → List Bool → List ℕ}

/-- **The cost of a leaf.** For a native certificate `ce` of the entry procedure of the roots, there
is `K` such that, on a call of encoded length `n` with `M` edges whose vertices have at most `R`
target modes and at most `Λ` row ports on every bit list on their ports, and whose roots take time
at most `E` and space at most `ES` in `ce` on every bit list on their ports, direct summation takes
time at most `K (n + R + ES + 1) ^ K 2 ^ M ((R + 2) ^ Λ + E)` and space at most
`K (n + R + ES + 1) ^ K`, whatever the child builder. -/
theorem leafCertificate_le
    (ce : NativeCertificate (fun q : T × List Bool => ev q.1 q.2) (encProd encT encBits)
      (encList encNat)) :
    ∃ K : ℕ, ∀ (mk : Call T → State → ℕ × DescribedNetwork (VertexDesc T)) (x : Call T)
      (R Λ E ES : ℕ),
      (∀ v ∈ x.net.vertices, v.2.modes ≤ R ∧
        ∀ bs : List Bool, bs.length = v.1.length → v.2.rowPorts bs ≤ Λ) →
      (∀ v ∈ x.net.vertices, ∀ t, v.2 = .inl t → ∀ bs : List Bool, bs.length = v.1.length →
        ce.time (t, bs) ≤ E ∧ ce.space (t, bs) ≤ ES) →
      (leafCertificate ce mk).time x ≤
          K * ((encCall encT x).length + R + ES + 1) ^ K * 2 ^ x.edges * ((R + 2) ^ Λ + E) ∧
        (leafCertificate ce mk).space x ≤ K * ((encCall encT x).length + R + ES + 1) ^ K := by
  obtain ⟨K₁, hK₁⟩ := DescribedNetwork.contractionCertificate_le (ops := SumOps.galois)
    (eval := VertexDesc.entry ev) (encQ := encProd encUnary (encList encNat))
    (encY := encList encNat) (encT := VertexDesc.enc encT) SumOps.galois_polyTime
    (VertexDesc.entryCertificate ce)
  obtain ⟨K₂, hK₂⟩ := VertexDesc.entryCertificate_le ce
  obtain ⟨cE, -, hcE⟩ := ce.computes
  have hD := NativeCertificate.ofPolyTime_isPolynomial (depth_polyTime encT)
  have hI := NativeCertificate.ofPolyTime_isPolynomial (leafInput_polyTime encT)
  obtain ⟨cd, dd, hdt⟩ := hD.1.exists_le
  obtain ⟨cd', dd', hds⟩ := hD.2.exists_le
  obtain ⟨ci, di, hit⟩ := hI.1.exists_le
  obtain ⟨ci', di', his⟩ := hI.2.exists_le
  obtain ⟨cl, dl, hl⟩ := (leafInput_polyTime encT).polyBounded_length.exists_le
  obtain ⟨cp, dp, hp⟩ := PacketCtx.p_polyTime.polyBounded_length.exists_le
  obtain ⟨cf, df, hf⟩ := PacketCtx.fl_polyTime.polyBounded_length.exists_le
  let e := 2 + df + dp
  let cRv := 5 + cf * (2 * cp + 3)
  let cR := cRv + cE
  let E₀ := dl + e
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cl + 2 * cR + 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 3 + cR := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * (K₁ * c₁ ^ K₁ + 2 * (K₂ * c₂ ^ K₂) + 2) + cd + ci +
      (K₁ * c₁ ^ K₁ + K₂ * c₂ ^ K₂ + cd' + ci' + 1) := ⟨_, rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ Dg, Dg = 1 + E₀ * (K₁ + K₂) + dd + di + dd' + di' := ⟨_, rfl⟩
  refine ⟨G + Dg, fun mk x R Λ E ES hRΛ hroot => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (encCall encT x).length := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = n + R + ES + 1 := ⟨_, rfl⟩
  rw [← hn, ← hW]
  have hW1 : 1 ≤ W := by omega
  have hnW : n + 1 ≤ W := by omega
  have hpfl := scale_add_prec_add_length_fl_le encT x
  rw [← hn] at hpfl
  obtain ⟨Rv, hRv⟩ : ∃ Rv, Rv = n * (2 * n + 3) +
      cf * (n + 1) ^ df * (2 * (cp * (n + 1) ^ dp) + 3) := ⟨_, rfl⟩
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = Rv + cE * (ES + 1) := ⟨_, rfl⟩
  have hred : ∀ y, SumOps.galois.Reduced (x.prec, x.fl) y → (encList encNat y).length ≤ Rv := by
    intro y hy
    have h := SumOps.length_encList_le_of_galois_reduced hy
    dsimp only at h
    have : x.fl.length * (2 * x.prec + 3) ≤ n * (2 * n + 3) := by gcongr <;> omega
    omega
  have hpacket (v : List ℕ × VertexDesc T) (hv : v ∈ x.net.vertices) (d : PacketDesc)
      (hd : v.2 = .inr d) :
      ∀ y, SumOps.galois.Reduced (d.ctx.p, d.ctx.fl) y → (encList encNat y).length ≤ Rv := by
    intro y hy
    have h := SumOps.length_encList_le_of_galois_reduced hy
    dsimp only at h
    have h1 := length_vertex_le encT hv
    rw [← hn, length_encProd, hd, length_encSum, Sum.elim_inr] at h1
    have h2 : (PacketCtx.enc d.ctx).length ≤ (encPacketDesc d).length := by
      enc_len [encPacketDesc_apply, encPacketDescFields]
    have hpd : d.ctx.p ≤ cp * (n + 1) ^ dp :=
      (by simpa [encUnary_apply] using hp d.ctx : d.ctx.p ≤ _).trans (by gcongr; omega)
    have hfd : d.ctx.fl.length ≤ cf * (n + 1) ^ df :=
      (length_le_length_encList encNat d.ctx.fl).trans ((hf d.ctx).trans (by gcongr; omega))
    have : d.ctx.fl.length * (2 * d.ctx.p + 3) ≤
        cf * (n + 1) ^ df * (2 * (cp * (n + 1) ^ dp) + 3) := by gcongr
    omega
  obtain ⟨Zb, hZb⟩ : ∃ Zb, Zb = 3 * n + R + Rv + 3 := ⟨_, rfl⟩
  have hentry : ∀ v ∈ ((x.prec, x.fl), x.net).2.vertices, ∀ bs : List Bool,
      bs.length = v.1.length →
      (VertexDesc.entryCertificate ce).time (v.2, bs) ≤ K₂ * (R + 2) ^ Λ * Zb ^ K₂ + E ∧
        (VertexDesc.entryCertificate ce).space (v.2, bs) ≤ K₂ * Zb ^ K₂ + ES ∧
        (encList encNat (VertexDesc.entry ev v.2 bs)).length ≤ Ev := by
    intro v hv bs hbs
    have hlen : (encProd (VertexDesc.enc encT) encBits (v.2, bs)).length ≤ 3 * n + 1 := by
      have h1 := length_vertex_le encT hv
      have h2 := length_le_length_encList encNat v.1
      rw [← hn, length_encProd] at h1
      rw [length_encProd]
      change 2 * (VertexDesc.enc encT v.2).length + 1 + bs.length ≤ 3 * n + 1
      omega
    obtain ⟨hmodes, hrows⟩ := hRΛ v hv
    obtain ⟨hT, hS⟩ := hK₂ (v.2, bs) Rv E ES
      (match hd : v.2 with | .inl _ => trivial | .inr d => hpacket v hv d hd)
      fun t ht => hroot v hv t ht bs hbs
    dsimp only at hT hS
    have hZ : (encProd (VertexDesc.enc encT) encBits (v.2, bs)).length + v.2.modes + Rv + 2 ≤
        Zb := by omega
    have hpowm : (v.2.modes + 2) ^ v.2.rowPorts bs ≤ (R + 2) ^ Λ :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hrows bs hbs))
    refine ⟨hT.trans (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowm) (Nat.pow_le_pow_left hZ _)) _),
      hS.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ _)) _), ?_⟩
    rcases hd : v.2 with t | d
    · have h1 := hcE (t, bs)
      dsimp only at h1
      have h2 : cE * (ce.space (t, bs) + 1) ≤ cE * (ES + 1) :=
        Nat.mul_le_mul_left _ (by have := (hroot v hv t hd bs hbs).2; omega)
      simp only [VertexDesc.entry_inl]
      omega
    · have := hpacket v hv d hd _ (VertexDesc.reduced_entry_inr ev d bs)
      omega
  obtain ⟨hsT, hsS⟩ := hK₁ ((x.prec, x.fl), x.net) (K₂ * (R + 2) ^ Λ * Zb ^ K₂ + E)
    (K₂ * Zb ^ K₂ + ES) Ev Rv hentry hred
  clear hK₁ hK₂ hD hI hentry hred hpacket hRΛ hroot
  have hscale {c d y : ℕ} (hy : y ≤ c * ((encCall encT x).length + 1) ^ d) : y ≤ c * W ^ d :=
    hy.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hk : x.net.vertices.length + 1 ≤ W := by have := length_vertices_le encT x; omega
  have hW_E₀ : W ≤ W ^ E₀ := Nat.le_self_pow (by omega) W
  have hRvW : Rv ≤ cRv * W ^ E₀ := by
    rw [hRv]
    exact (rv_le hnW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))
  have hEvW : Ev ≤ cR * W ^ E₀ := by
    have : cE * (ES + 1) ≤ cE * W ^ E₀ := Nat.mul_le_mul_left _ (by omega)
    dsimp only [cR]
    rw [add_mul]
    omega
  have hA1 : (DescribedNetwork.encInput (encProd encUnary (encList encNat))
      (VertexDesc.enc encT) ((x.prec, x.fl), x.net)).length + Ev + Rv + 1 ≤ c₁ * W ^ E₀ := by
    have h1 : (DescribedNetwork.encInput (encProd encUnary (encList encNat))
        (VertexDesc.enc encT) ((x.prec, x.fl), x.net)).length ≤ cl * W ^ E₀ :=
      (hscale (hl x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))
    rw [hc₁, add_mul, add_mul, one_mul, mul_assoc]
    omega
  have hZW : Zb ≤ c₂ * W ^ E₀ := by
    have h1 : Rv ≤ cR * W ^ E₀ := hRvW.trans (Nat.mul_le_mul_right _ (by omega))
    rw [hc₂, add_mul]
    omega
  refine ⟨?_, ?_⟩
  · rw [leafCertificate_time]
    refine (time_assemble hW1 Nat.one_le_two_pow (Nat.one_le_pow _ _ (by omega))
      (hscale (hdt x)) (hscale (hit x)) hsT hk (by omega) hZW).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hW1 (by omega))))
  · rw [leafCertificate_space]
    refine (space_assemble hW1 (hscale (hds x)) (hscale (his x))
      hsS (by omega) (by omega) hZW).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hW1 (by omega))

/-! ### The shape of the packets -/

/-- **The shape of the packets of a call**: every packet vertex has `i < a ≤ ⌊log₂ s⌋ / 32768`,
`2 ^ (i + 1)` tiles and at most `p` exponents per tile, and the slots of its ports are below
`2 ^ a` and distinct among its row ports. So it has at most `2 ^ (⌊log₂ s⌋ / 32768) p` target modes
and at most `2 ^ (⌊log₂ s⌋ / 32768)` row ports (`modes_le_of_packetShape`,
`rowPorts_le_of_packetShape`). -/
@[expose] def PacketShape (x : Call T) : Prop :=
  ∀ v ∈ x.net.vertices, ∀ d : PacketDesc, v.2 = .inr d →
    d.ctx.i < d.ctx.a ∧ d.ctx.a ≤ Nat.log 2 x.scale / 32768 ∧
      d.ctx.tiles = 2 ^ (d.ctx.i + 1) ∧ d.ctx.nb ≤ x.prec ∧
      (∀ y ∈ d.ports, y.2 < 2 ^ d.ctx.a) ∧ ((d.ports.filter (·.1)).map (·.2)).Nodup

/-- **A call on a root network has no packets**: its descriptors are those of a network
`G`, by `rootNet G`. -/
theorem packetShape_of_net_eq_rootNet {x : Call T} {G : DescribedNetwork T}
    (h : x.net = rootNet G) : PacketShape x := by
  intro v hv d hd
  simp only [h, rootNet, List.mem_map] at hv
  obtain ⟨_, -, rfl⟩ := hv
  cases hd

/-- **The root has no packets.** -/
theorem packetShape_root (q : ExplicitTensorNetwork.ContractionInput) : PacketShape (root q) :=
  packetShape_of_net_eq_rootNet rfl

/-- **The packet shape passes to the native children** of a well-formed active call: a retained
vertex keeps its descriptor, at a precision that only grows, and a new packet has `a` slot bits
(`slotBits_le`), `i < a` (the valuation of its node), `2 ^ (i + 1)` tiles, the child's precision
as its number of exponents per tile, and the slots of the packing, distinct within a packet. -/
theorem packetShape_child {x : Call T} (hx : WF x) (ha : active x = true) (hs : PacketShape x)
    {c : State} (hc : c ∈ children x) : PacketShape (child x nativeMk c) := by
  rcases c with ⟨j, i, β, g⟩
  have hD := hx.2
  obtain ⟨hj, -, hg⟩ := lt_of_mem_children hc
  have ha' := ha
  simp only [active, decide_eq_true_eq] at ha'
  obtain ⟨-, -, -, hua, -, -, -⟩ := ha'
  have hkmem : (nodes x).getD j 0 ∈ nodes x := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  obtain ⟨hk, -, hq⟩ := mem_nodes.mp hkmem
  have hia : level x ((nodes x).getD j 0) < slots x := by
    rw [level_eq hk]
    exact padicValInt_lt_of_taperMult_pos (by rwa [← mult_eq _ _ hk]) hua
  have hp : x.prec ≤ nodePrec x j := by unfold nodePrec nodePrecision; omega
  intro v hv d hd
  have hmk := congrArg Prod.snd (nativeMk_eq hx ha hc)
  dsimp only at hmk
  change v ∈ (nativeMk x ⟨j, i, β, g⟩).2.vertices at hv
  rw [hmk] at hv
  rcases NativeChild.desc_of_mem_nativeChild hD (pow_slots_le_edges_of_active ha) hia _ _ _ _
      ⟨g, hg⟩ hv with ⟨w, hw, hvw⟩ | ⟨q, tags, hvq, hslot, hnodup⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs w hw d (hvw ▸ hd)
    exact ⟨h1, h2, h3, h4.trans hp, h5, h6⟩
  · cases hvq ▸ hd
    dsimp only [packetCtx, child]
    exact ⟨hia, slotBits_le _ _, rfl, le_rfl, hslot, hnodup⟩

/-- `2 ^ (⌊log₂ s⌋ / 32768)` is at most `s + 1`. -/
theorem two_pow_log_div_le (s : ℕ) : 2 ^ (Nat.log 2 s / 32768) ≤ s + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hs.ne')).trans (Nat.le_succ s)

/-- **The target modes of a call with the packet shape**: at most `2 ^ (⌊log₂ s⌋ / 32768) p`. -/
theorem modes_le_of_packetShape {x : Call T} (hs : PacketShape x) {v : List ℕ × VertexDesc T}
    (hv : v ∈ x.net.vertices) : v.2.modes ≤ 2 ^ (Nat.log 2 x.scale / 32768) * x.prec := by
  rcases hd : v.2 with t | d
  · simp [VertexDesc.modes]
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hs v hv d hd
    dsimp only [VertexDesc.modes, targetModes]
    calc ((List.range (d.ctx.tiles * d.ctx.nb)).filter _).length
        ≤ (List.range (d.ctx.tiles * d.ctx.nb)).length := List.length_filter_le _ _
      _ = 2 ^ (d.ctx.i + 1) * d.ctx.nb := by rw [List.length_range, h3]
      _ ≤ 2 ^ (Nat.log 2 x.scale / 32768) * x.prec := by
          gcongr
          omega

/-- **The row ports of a call with the packet shape**: at most `2 ^ (⌊log₂ s⌋ / 32768)`, since
the slots of the row ports of a packet are distinct and below `2 ^ a`. -/
theorem rowPorts_le_of_packetShape {x : Call T} (hs : PacketShape x) {v : List ℕ × VertexDesc T}
    (hv : v ∈ x.net.vertices) (bs : List Bool) :
    v.2.rowPorts bs ≤ 2 ^ (Nat.log 2 x.scale / 32768) := by
  rcases hd : v.2 with t | d
  · simp [VertexDesc.rowPorts]
  · obtain ⟨-, h2, -, -, h5, h6⟩ := hs v hv d hd
    simp only [VertexDesc.rowPorts, sidePorts, List.length_map, beq_true]
    rw [List.length_filter_range_getD d.ports (false, 0) (·.1)]
    have hcard : ((d.ports.filter (·.1)).map (·.2)).length ≤ (Finset.range (2 ^ d.ctx.a)).card :=
      h6.length_le_card_of_subset fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_range.mpr (h5 z (List.mem_filter.mp hz).1)
    rw [Finset.card_range, List.length_map] at hcard
    exact hcard.trans (by gcongr)

/-- **The cost of a leaf with the packet shape.** For a native certificate `ce` of the entry
procedure of the roots, there is `K` such that, on a call of encoded length `n` with `M` edges,
scale `s` and precision `p` with the packet shape, whose roots take time at most `E` and space at
most `ES` in `ce` on every bit list on their ports, writing `A = 2 ^ (⌊log₂ s⌋ / 32768)`, direct
summation takes time at most `K (n + ES + 1) ^ K 2 ^ M ((A p + 2) ^ A + E)` and space at most
`K (n + ES + 1) ^ K`. -/
theorem leafCertificate_le_of_packetShape
    (ce : NativeCertificate (fun q : T × List Bool => ev q.1 q.2) (encProd encT encBits)
      (encList encNat)) :
    ∃ K : ℕ, ∀ (mk : Call T → State → ℕ × DescribedNetwork (VertexDesc T)) (x : Call T)
      (E ES : ℕ), PacketShape x →
      (∀ v ∈ x.net.vertices, ∀ t, v.2 = .inl t → ∀ bs : List Bool, bs.length = v.1.length →
        ce.time (t, bs) ≤ E ∧ ce.space (t, bs) ≤ ES) →
      (leafCertificate ce mk).time x ≤ K * ((encCall encT x).length + ES + 1) ^ K * 2 ^ x.edges *
          ((2 ^ (Nat.log 2 x.scale / 32768) * x.prec + 2) ^ 2 ^ (Nat.log 2 x.scale / 32768) + E) ∧
        (leafCertificate ce mk).space x ≤ K * ((encCall encT x).length + ES + 1) ^ K := by
  obtain ⟨K, hK⟩ := leafCertificate_le ce
  refine ⟨2 * K, fun mk x E ES hs hroot => ?_⟩
  obtain ⟨hT, hS⟩ := hK mk x (2 ^ (Nat.log 2 x.scale / 32768) * x.prec)
    (2 ^ (Nat.log 2 x.scale / 32768)) E ES (fun v hv =>
      ⟨modes_le_of_packetShape hs hv, fun bs _ => rowPorts_le_of_packetShape hs hv bs⟩) hroot
  have hn := scale_add_prec_add_length_fl_le encT x
  have hA := two_pow_log_div_le x.scale
  set N := (encCall encT x).length + ES with hN
  have hR : (encCall encT x).length + 2 ^ (Nat.log 2 x.scale / 32768) * x.prec + ES + 1 ≤
      (N + 1) ^ 2 := by
    have : 2 ^ (Nat.log 2 x.scale / 32768) * x.prec ≤ (N + 1) * N := by gcongr <;> omega
    nlinarith only [this, hN]
  have hpow : K * ((encCall encT x).length + 2 ^ (Nat.log 2 x.scale / 32768) * x.prec + ES +
      1) ^ K ≤ 2 * K * (N + 1) ^ (2 * K) :=
    calc _ ≤ K * ((N + 1) ^ 2) ^ K := by gcongr
      _ = K * (N + 1) ^ (2 * K) := by rw [← pow_mul]
      _ ≤ 2 * K * (N + 1) ^ (2 * K) := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hT.trans (by gcongr), hS.trans hpow⟩

/-- **The cost of a leaf over tables with the packet shape.** The entry procedure of tables is
polynomial, so there is `K` such that, on a call over tables of encoded length `n` with `M` edges,
scale `s` and precision `p` with the packet shape, writing `A = 2 ^ (⌊log₂ s⌋ / 32768)`, direct
summation takes time at most `K (n + 1) ^ K 2 ^ M (A p + 2) ^ A` and space at most
`K (n + 1) ^ K`. -/
theorem leafCertificate_tableEntry_le_of_packetShape : ∃ K : ℕ,
    ∀ (mk : Call (List ℕ) → State → ℕ × DescribedNetwork (VertexDesc (List ℕ)))
      (x : Call (List ℕ)), PacketShape x →
      (leafCertificate tableEntryCertificate mk).time x ≤
          K * ((encCall (encList encNat) x).length + 1) ^ K * 2 ^ x.edges *
            (2 ^ (Nat.log 2 x.scale / 32768) * x.prec + 2) ^ 2 ^ (Nat.log 2 x.scale / 32768) ∧
        (leafCertificate tableEntryCertificate mk).space x ≤
          K * ((encCall (encList encNat) x).length + 1) ^ K := by
  obtain ⟨K, hK⟩ := leafCertificate_le_of_packetShape tableEntryCertificate
  obtain ⟨ct, dt, ht⟩ := tableEntryCertificate_isPolynomial.1.exists_le
  obtain ⟨cs, ds, hs⟩ := tableEntryCertificate_isPolynomial.2.exists_le
  let c₁ := 1 + cs * 3 ^ ds
  let c₂ := 1 + ct * 3 ^ dt
  refine ⟨K * c₁ ^ K * c₂ + (ds + 1) * K + dt, fun mk x hshape => ?_⟩
  set n := (encCall (encList encNat) x).length
  have hlen : ∀ v ∈ x.net.vertices, ∀ t, v.2 = .inl t → ∀ bs : List Bool,
      bs.length = v.1.length →
        (encProd (encList encNat) encBits (t, bs)).length + 1 ≤ 3 * (n + 1) := by
    intro v hv t hvt bs hbs
    have h1 := length_vertex_le (encList encNat) hv
    have h2 := length_le_length_encList encNat v.1
    rw [length_encProd, hvt, length_encSum, Sum.elim_inl] at h1
    rw [length_encProd]
    change 2 * (encList encNat t).length + 1 + bs.length + 1 ≤ 3 * (n + 1)
    omega
  obtain ⟨hT, hS⟩ := hK mk x (ct * 3 ^ dt * (n + 1) ^ dt) (cs * 3 ^ ds * (n + 1) ^ ds) hshape
    fun v hv t hvt bs hbs =>
      ⟨(ht (t, bs)).trans (by rw [mul_assoc, ← mul_pow]; gcongr; exact hlen v hv t hvt bs hbs),
       (hs (t, bs)).trans (by rw [mul_assoc, ← mul_pow]; gcongr; exact hlen v hv t hvt bs hbs)⟩
  set A := 2 ^ (Nat.log 2 x.scale / 32768)
  set X := (A * x.prec + 2) ^ A
  set B := n + 1
  have hB1 : 1 ≤ B := by omega
  have hW : n + cs * 3 ^ ds * B ^ ds + 1 ≤ c₁ * B ^ (ds + 1) := by
    have h1 : B ≤ B ^ (ds + 1) := Nat.le_self_pow (by omega) B
    have h2 : cs * 3 ^ ds * B ^ ds ≤ cs * 3 ^ ds * B ^ (ds + 1) := by gcongr; omega
    simp only [c₁, add_mul, one_mul]
    omega
  have hXE : X + ct * 3 ^ dt * B ^ dt ≤ c₂ * B ^ dt * X := by
    have h1 : 1 ≤ B ^ dt := Nat.one_le_pow _ _ hB1
    have h2 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have : ct * 3 ^ dt * B ^ dt ≤ ct * 3 ^ dt * B ^ dt * X := Nat.le_mul_of_pos_right _ h2
    have : X ≤ B ^ dt * X := Nat.le_mul_of_pos_left _ h1
    have he : c₂ * B ^ dt * X = B ^ dt * X + ct * 3 ^ dt * B ^ dt * X := by dsimp [c₂]; ring
    omega
  have hWK : K * (n + cs * 3 ^ ds * B ^ ds + 1) ^ K ≤ K * c₁ ^ K * B ^ ((ds + 1) * K) :=
    mul_pow_le_poly hB1 hW le_rfl
  set K' := K * c₁ ^ K * c₂ + (ds + 1) * K + dt
  refine ⟨hT.trans ?_, hS.trans (hWK.trans (by
    have : K * c₁ ^ K ≤ K * c₁ ^ K * c₂ := Nat.le_mul_of_pos_right _ (by omega)
    gcongr <;> omega))⟩
  calc _ ≤ K * c₁ ^ K * B ^ ((ds + 1) * K) * 2 ^ x.edges * (c₂ * B ^ dt * X) := by gcongr
    _ = K * c₁ ^ K * c₂ * B ^ ((ds + 1) * K + dt) * 2 ^ x.edges * X := by rw [pow_add]; ring
    _ ≤ K' * B ^ K' * 2 ^ x.edges * X := by gcongr <;> omega

/-! ### The leaf bound of the analysis -/

/-- `(μ + 1) ^ 2 ≤ 16 · 2 ^ (μ / 2)`. -/
private theorem succ_sq_le_two_pow (μ : ℕ) : (μ + 1) ^ 2 ≤ 16 * 2 ^ (μ / 2) := by
  have hk : μ / 4 + 1 ≤ 2 ^ (μ / 4) := Nat.lt_two_pow_self
  have h1 : μ + 1 ≤ 4 * 2 ^ (μ / 4) := by omega
  calc (μ + 1) ^ 2 ≤ (4 * 2 ^ (μ / 4)) ^ 2 := by gcongr
    _ = 16 * 2 ^ (2 * (μ / 4)) := by rw [mul_pow, ← pow_mul, mul_comm (μ / 4)]; norm_num
    _ ≤ 16 * 2 ^ (μ / 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))

/-- **The packet factor is subexponential.** For `s ≤ m ≤ C s` and `p ≤ m ^ c`, with
`A = 2 ^ (⌊log₂ m⌋ / 32768)`, `(A p + 2) ^ A ≤ 2 ^ (K s / √⌊log₂ s⌋)` for a constant `K` depending
only on `C` and `c`: `A ≤ 2 ^ O(1) s ^ (1 / 32768)`, against `s / √⌊log₂ s⌋`. -/
theorem exists_packetFactor_le (C c : ℕ) : ∃ K : ℕ, ∀ s m p : ℕ, 2 ≤ s → s ≤ m → m ≤ C * s →
    p ≤ m ^ c → (2 ^ (Nat.log 2 m / 32768) * p + 2) ^ 2 ^ (Nat.log 2 m / 32768) ≤
      2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) := by
  let c₀ := Nat.log 2 C + 1
  refine ⟨16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀, fun s m p hs hsm hmC hp => ?_⟩
  set μ := Nat.log 2 s
  set lam := Nat.log 2 m
  set A := 2 ^ (lam / 32768)
  have hm2 : 2 ≤ m := hs.trans hsm
  have hS1 : 1 ≤ Nat.sqrt μ := Nat.one_le_sqrt_log_two hs
  have hAm : A ≤ m := (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self 2 (by omega))
  have hmlam : m < 2 ^ (lam + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have hlamμ : lam ≤ c₀ + μ := by
    have hC : C < 2 ^ c₀ := Nat.lt_pow_succ_log_self one_lt_two C
    have hs' : s < 2 ^ (μ + 1) := Nat.lt_pow_succ_log_self one_lt_two s
    have : m < 2 ^ (c₀ + μ + 1) :=
      calc m ≤ C * s := hmC
        _ < 2 ^ c₀ * 2 ^ (μ + 1) := Nat.mul_lt_mul'' hC hs'
        _ = 2 ^ (c₀ + μ + 1) := by rw [← pow_add]; ring_nf
    have := Nat.log_lt_of_lt_pow (by omega) this
    omega
  have hbase : A * p + 2 ≤ 2 ^ ((lam + 1) * (c + 1) + 1) := by
    have h1 : A * p ≤ m ^ (c + 1) := by rw [pow_succ']; gcongr
    have h2 : 2 ≤ m ^ (c + 1) := hm2.trans (Nat.le_self_pow (by omega) m)
    calc A * p + 2 ≤ 2 * m ^ (c + 1) := by omega
      _ ≤ 2 * (2 ^ (lam + 1)) ^ (c + 1) := by gcongr
      _ = 2 ^ ((lam + 1) * (c + 1) + 1) := by rw [← pow_mul, pow_succ']
  have hA' : A ≤ 2 ^ c₀ * 2 ^ (μ / 32768) := by
    dsimp only [A]
    rw [← pow_add]
    gcongr
    omega
  have hE : ((lam + 1) * (c + 1) + 1) * A * Nat.sqrt μ ≤
      16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀ * s := by
    have h1 : (lam + 1) * (c + 1) + 1 ≤ (c₀ + 2) * (c + 1) * (μ + 1) := by
      have : lam + 1 ≤ (c₀ + 1) * (μ + 1) := by nlinarith only [hlamμ]
      nlinarith only [this]
    have h2 : Nat.sqrt μ ≤ μ + 1 := (Nat.sqrt_le_self μ).trans (Nat.le_succ μ)
    have h3 := succ_sq_le_two_pow μ
    have h4 : 2 ^ (μ / 2) * 2 ^ (μ / 32768) ≤ s :=
      (by rw [← pow_add]; gcongr; omega : _ ≤ 2 ^ μ).trans (Nat.pow_log_le_self 2 (by omega))
    calc ((lam + 1) * (c + 1) + 1) * A * Nat.sqrt μ
        ≤ ((c₀ + 2) * (c + 1) * (μ + 1)) * (2 ^ c₀ * 2 ^ (μ / 32768)) * (μ + 1) := by gcongr
      _ = (c₀ + 2) * (c + 1) * 2 ^ c₀ * ((μ + 1) ^ 2 * 2 ^ (μ / 32768)) := by ring
      _ ≤ (c₀ + 2) * (c + 1) * 2 ^ c₀ * (16 * 2 ^ (μ / 2) * 2 ^ (μ / 32768)) := by gcongr
      _ = 16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀ * (2 ^ (μ / 2) * 2 ^ (μ / 32768)) := by ring
      _ ≤ 16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀ * s := by gcongr
  have hE' : ((lam + 1) * (c + 1) + 1) * A ≤
      16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀ * s / Nat.sqrt μ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hE
  calc (A * p + 2) ^ A ≤ (2 ^ ((lam + 1) * (c + 1) + 1)) ^ A := by gcongr
    _ = 2 ^ (((lam + 1) * (c + 1) + 1) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ (16 * ((c₀ + 2) * (c + 1)) * 2 ^ c₀ * s / Nat.sqrt μ) := by gcongr

/-- **The leaf factor is subexponential.** For all constants `C`, `c` and `s₀` there is `K` such
that, for `s ≤ m ≤ C s`, `M ≤ 2 m` and `p ≤ n`, writing `A = 2 ^ (⌊log₂ m⌋ / 32768)`,
`2 ^ M (A p + 2) ^ A ≤ K (n + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋)`, provided that from `s₀` on
`M ≤ leafSize m` and `p ≤ m ^ c`. Below `s₀`, `m` is bounded, so the packet factor is polynomial
in `n` and `2 ^ M` is a constant; from `s₀` on, `2 ^ M ≤ 2 ^ (C s / √⌊log₂ s⌋)` and the packet
factor is subexponential (`exists_packetFactor_le`). This is the factor of the cost of a leaf with
the packet shape (`leafCertificate_le_of_packetShape`) that is not polynomial. -/
theorem exists_leafFactor_le (C c s₀ : ℕ) : ∃ K : ℕ, ∀ s m M p n : ℕ, 2 ≤ s → s ≤ m →
    m ≤ C * s → M ≤ 2 * m → p ≤ n → (s₀ ≤ s → M ≤ leafSize m ∧ p ≤ m ^ c) →
    2 ^ M * (2 ^ (Nat.log 2 m / 32768) * p + 2) ^ 2 ^ (Nat.log 2 m / 32768) ≤
      K * (n + 1) ^ K * 2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) := by
  obtain ⟨K₁, hK₁⟩ := exists_packetFactor_le C c
  let Ks := 2 ^ (2 * (C * s₀)) * (C * s₀ + 2) ^ (C * s₀)
  have hKs1 : 0 < Ks := by positivity
  refine ⟨Ks + C * s₀ + C + K₁, fun s m M p n hs hsm hmC hM hp hbig => ?_⟩
  set K := Ks + C * s₀ + C + K₁
  set S := Nat.sqrt (Nat.log 2 s)
  set A := 2 ^ (Nat.log 2 m / 32768)
  have hS1 : 1 ≤ S := Nat.one_le_sqrt_log_two hs
  have hAm : A ≤ m := (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self 2 (by omega))
  rcases lt_or_ge s s₀ with hsmall | hlarge
  · have hmC' : m ≤ C * s₀ := hmC.trans (by gcongr)
    have hbase : A * p + 2 ≤ (C * s₀ + 2) * (n + 1) := by
      nlinarith only [Nat.mul_le_mul (hAm.trans hmC') hp]
    have hfac : (A * p + 2) ^ A ≤ (C * s₀ + 2) ^ (C * s₀) * (n + 1) ^ (C * s₀) :=
      calc (A * p + 2) ^ A ≤ ((C * s₀ + 2) * (n + 1)) ^ A := by gcongr
        _ ≤ ((C * s₀ + 2) * (n + 1)) ^ (C * s₀) := by
            have : 0 < (C * s₀ + 2) * (n + 1) := by positivity
            gcongr
            exact hAm.trans hmC'
        _ = (C * s₀ + 2) ^ (C * s₀) * (n + 1) ^ (C * s₀) := mul_pow _ _ _
    calc 2 ^ M * (A * p + 2) ^ A
        ≤ 2 ^ (2 * (C * s₀)) * ((C * s₀ + 2) ^ (C * s₀) * (n + 1) ^ (C * s₀)) := by gcongr; omega
      _ = Ks * (n + 1) ^ (C * s₀) := by dsimp [Ks]; ring
      _ ≤ K * (n + 1) ^ K := by gcongr <;> omega
      _ ≤ K * (n + 1) ^ K * 2 ^ (K * s / S) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  · obtain ⟨hleaf, hpm⟩ := hbig hlarge
    have hMs : M ≤ C * s / S :=
      calc M ≤ m / Nat.sqrt (Nat.log 2 m) := hleaf
        _ ≤ m / S := Nat.div_le_div_left (Nat.sqrt_log_two_mono hsm) hS1
        _ ≤ C * s / S := by gcongr
    have hfac : (A * p + 2) ^ A ≤ 2 ^ (K₁ * s / S) := hK₁ s m p hs hsm hmC hpm
    have hexp : C * s / S + K₁ * s / S ≤ K * s / S :=
      Nat.div_add_div_le_add_div.trans (by rw [← add_mul]; gcongr; omega)
    have hKn : 0 < K * (n + 1) ^ K := by positivity
    calc 2 ^ M * (A * p + 2) ^ A ≤ 2 ^ (C * s / S) * 2 ^ (K₁ * s / S) := by gcongr
      _ = 2 ^ (C * s / S + K₁ * s / S) := (pow_add ..).symm
      _ ≤ 2 ^ (K * s / S) := by gcongr
      _ ≤ K * (n + 1) ^ K * 2 ^ (K * s / S) := Nat.le_mul_of_pos_left _ hKn

/-- A polynomial factor `K₀ B ^ K₀` absorbed into a leaf bound `K₁ B ^ K₁ 2 ^ (K₁ s / S)`. -/
private theorem mul_leafBound_le {K₀ K₁ B s S : ℕ} (hB : 1 ≤ B) :
    K₀ * B ^ K₀ * (K₁ * B ^ K₁ * 2 ^ (K₁ * s / S)) ≤
      (K₀ * K₁ + K₀ + K₁) * B ^ (K₀ * K₁ + K₀ + K₁) * 2 ^ ((K₀ * K₁ + K₀ + K₁) * s / S) :=
  calc K₀ * B ^ K₀ * (K₁ * B ^ K₁ * 2 ^ (K₁ * s / S))
      = K₀ * K₁ * B ^ (K₀ + K₁) * 2 ^ (K₁ * s / S) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr <;> omega

/-- **The leaf bound of the resource analysis.** For all constants `C`, `c` and `s₀` there is `K`
such that a call with the packet shape, scale `m` with `s ≤ m ≤ C s` and at most `2 m` edges takes
time at most `K (n + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋)` and space at most `K (n + 1) ^ K` at a leaf,
provided that from `s₀` on it has at most `leafSize m` edges and precision at most `m ^ c`: the
cost of a leaf over tables with the packet shape
(`leafCertificate_tableEntry_le_of_packetShape`), with its factor `2 ^ M (A p + 2) ^ A` bounded by
`exists_leafFactor_le`. -/
theorem exists_leafCertificate_le (C c s₀ : ℕ) : ∃ K : ℕ,
    ∀ (mk : Call (List ℕ) → State → ℕ × DescribedNetwork (VertexDesc (List ℕ))) (s : ℕ)
      (x : Call (List ℕ)), 2 ≤ s →
      s ≤ x.scale → x.scale ≤ C * s → PacketShape x → x.edges ≤ 2 * x.scale →
      (s₀ ≤ s → x.edges ≤ leafSize x.scale ∧ x.prec ≤ x.scale ^ c) →
      (leafCertificate tableEntryCertificate mk).time x ≤
          K * ((encCall (encList encNat) x).length + 1) ^ K * 2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) ∧
        (leafCertificate tableEntryCertificate mk).space x ≤
          K * ((encCall (encList encNat) x).length + 1) ^ K := by
  obtain ⟨K₀, hK₀⟩ := leafCertificate_tableEntry_le_of_packetShape
  obtain ⟨K₁, hK₁⟩ := exists_leafFactor_le C c s₀
  refine ⟨K₀ * K₁ + K₀ + K₁, fun mk s x hs hsm hmC hshape hM hbig => ?_⟩
  obtain ⟨hT, hS⟩ := hK₀ mk x hshape
  set n := (encCall (encList encNat) x).length
  have hp : x.prec ≤ n := by have := scale_add_prec_add_length_fl_le (encList encNat) x; omega
  have hF := hK₁ s x.scale x.edges x.prec n hs hsm hmC hM hp hbig
  refine ⟨hT.trans ?_, hS.trans (by gcongr <;> omega)⟩
  rw [Nat.mul_assoc]
  exact (by gcongr : _ ≤ K₀ * (n + 1) ^ K₀ * _).trans (mul_leafBound_le (by omega))

/-- **The leaf bound with the costs of the root entries.** For a native certificate `ce` of the
entry procedure and all constants `C`, `c` and `s₀` there is `K` such that a call with the packet
shape, scale `m` with `s ≤ m ≤ C s` and at most `2 m` edges, whose root entries take time at most
`E` and space at most `ES`, takes time at most `K (n + ES + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋) (E + 1)`
and space at most `K (n + ES + 1) ^ K` at a leaf, provided that from `s₀` on it has at most
`leafSize m` edges and precision at most `m ^ c`: the cost of a leaf with the packet shape
(`leafCertificate_le_of_packetShape`), with its factor `2 ^ M (A p + 2) ^ A` bounded as for tables
by `exists_leafFactor_le`. -/
theorem exists_leafCertificate_le_of_entry
    (ce : NativeCertificate (fun q : T × List Bool => ev q.1 q.2) (encProd encT encBits)
      (encList encNat)) (C c s₀ : ℕ) : ∃ K : ℕ,
    ∀ (mk : Call T → State → ℕ × DescribedNetwork (VertexDesc T)) (s : ℕ) (x : Call T)
      (E ES : ℕ), 2 ≤ s → s ≤ x.scale → x.scale ≤ C * s → PacketShape x →
      x.edges ≤ 2 * x.scale → (s₀ ≤ s → x.edges ≤ leafSize x.scale ∧ x.prec ≤ x.scale ^ c) →
      (∀ v ∈ x.net.vertices, ∀ t, v.2 = .inl t → ∀ bs : List Bool, bs.length = v.1.length →
        ce.time (t, bs) ≤ E ∧ ce.space (t, bs) ≤ ES) →
      (leafCertificate ce mk).time x ≤ K * ((encCall encT x).length + ES + 1) ^ K *
          2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) * (E + 1) ∧
        (leafCertificate ce mk).space x ≤ K * ((encCall encT x).length + ES + 1) ^ K := by
  obtain ⟨K₀, hK₀⟩ := leafCertificate_le_of_packetShape ce
  obtain ⟨K₁, hK₁⟩ := exists_leafFactor_le C c s₀
  refine ⟨K₀ * K₁ + K₀ + K₁, fun mk s x E ES hs hsm hmC hshape hM hbig hroot => ?_⟩
  obtain ⟨hT, hS⟩ := hK₀ mk x E ES hshape hroot
  set W := (encCall encT x).length + ES + 1
  have hp : x.prec ≤ (encCall encT x).length + ES := by
    have := scale_add_prec_add_length_fl_le encT x; omega
  have hF := hK₁ s x.scale x.edges x.prec _ hs hsm hmC hM hp hbig
  set Pk := (2 ^ (Nat.log 2 x.scale / 32768) * x.prec + 2) ^ 2 ^ (Nat.log 2 x.scale / 32768)
  refine ⟨?_, hS.trans (by gcongr <;> omega)⟩
  have hPE : Pk + E ≤ Pk * (E + 1) := by
    have : 1 ≤ Pk := Nat.one_le_pow _ _ (by omega)
    nlinarith only [this]
  calc _ ≤ K₀ * W ^ K₀ * 2 ^ x.edges * (Pk + E) := hT
    _ ≤ K₀ * W ^ K₀ * (2 ^ x.edges * Pk) * (E + 1) := by
        rw [Nat.mul_assoc (K₀ * W ^ K₀), Nat.mul_assoc (K₀ * W ^ K₀), Nat.mul_assoc (2 ^ x.edges)]
        gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ ((by gcongr : _ ≤ K₀ * W ^ K₀ * _).trans
        (mul_leafBound_le (by omega)))

end FastContraction

end Cslib.Circuits.Frontier
