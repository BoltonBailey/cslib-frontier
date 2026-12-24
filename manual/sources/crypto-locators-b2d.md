<a id="barnesbhargavanlippwood2022"></a>
## barnesbhargavanlippwood2022

Richard Barnes, Karthikeyan Bhargavan, Benjamin Lipp, and Christopher A. Wood.
*Hybrid Public Key Encryption*, IRTF RFC 9180, February 2022, https://doi.org/10.17487/RFC9180 , https://www.rfc-editor.org/rfc/rfc9180 , https://www.rfc-editor.org/rfc/rfc9180.txt (bibliography key `BarnesBhargavanLippWood2022`).
Checked firsthand on 2026-12-24 UTC against the published RFC Editor plain text (February 2022, masthead "Internet Research Task Force (IRTF)", SHA-256 `f45a8b7c30231b26d668b1e8168074e5ab514b174d656b67e859895117f1f8f6`): Section 4 ("Cryptographic Dependencies", `"HPKE-v1"` version tag, `LabeledExtract`, and `LabeledExpand`), Section 4.1 ("DH-Based KEM (DHKEM)", `suite_id`, `ExtractAndExpand`, Base `Encap`/`Decap`, and Auth `AuthEncap`/`AuthDecap`), Section 5.1 ("Creating the Encryption Context", `VerifyPSKInputs`, `KeySchedule`, Section 5.1.1 Base `SetupBaseS`/`SetupBaseR`, and Section 5.1.3 Auth `SetupAuthS`/`SetupAuthR`), Section 5.2 ("Encryption and Decryption", `ComputeNonce` XOR sequence schedule, message-limit guard, and `Context.Seal`/`Context.Open`), Section 6.1 ("Single-Shot APIs", `SealBase`/`OpenBase` and `SealAuth`/`OpenAuth` via Sections 5.1.1, 5.1.3, and 5.2), and Section 7.1.4 ("Validation of Inputs and Outputs", public-key and shared-secret validation).
Verified locators are recorded in [HPKE/Security.lean](../../CslibFrontier/Crypto/Protocols/HPKE/Security.lean), [HPKE/Spec.lean](../../CslibFrontier/Crypto/Protocols/HPKE/Spec.lean), [HPKE/BaseSecurity.lean](../../CslibFrontier/Crypto/Protocols/HPKE/BaseSecurity.lean), [HPKE/AuthSecurity.lean](../../CslibFrontier/Crypto/Protocols/HPKE/AuthSecurity.lean), [OHTTP/Spec.lean](../../CslibFrontier/Crypto/Protocols/OHTTP/Spec.lean), and [RFC9180Hpke.lean](../../CslibFrontierTests/Crypto/Vectors/RFC9180Hpke.lean).

<a id="barnescookpattonschoppmann2026"></a>
## barnescookpattonschoppmann2026

Richard Barnes, David Cook, Christopher Patton, and Phillipp Schoppmann.
*Verifiable Distributed Aggregation Functions*, IRTF CFRG Internet-Draft `draft-irtf-cfrg-vdaf-22`, 14 August 2026, https://www.ietf.org/archive/id/draft-irtf-cfrg-vdaf-22.txt , https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-vdaf-22 (167 pages; bibliography key `BarnesCookPattonSchoppmann2026`).
Checked firsthand on 2026-12-24 UTC against the archived IETF plain-text draft `draft-irtf-cfrg-vdaf-22.txt` (167 pages with `[Page N]` footers, SHA-256 `334e789de497c3711453e107d86f96528e9b563b41ece4223057112df33ae577`): Section 7.1 ("Fully Linear Proofs", pp. 61-67, with Section 7.2 beginning on p. 67), Section 7.3 (Sections 7.3.2-7.3.5, pp. 88-97, where Sections 7.3.2-7.3.4 span pp. 88-96, Section 7.3.5 begins on p. 96, and Section 7.4 begins on p. 97), Section 7.4.1 ("Prio3Count", pp. 97-98, single multiplication gate on a 1-bit measurement), and Section 7.4.2 ("Prio3Sum", pp. 98-101, with Section 7.4.3 beginning on p. 102; `Sum` encodes `MEAS_LEN = self.bits` range-checked bits via per-bit `PolyEval([0, -1, 1])` and folds `sum 2^i * b_i` into `truncate` via `decode_range_checked_int`).
Verified `draft-irtf-cfrg-vdaf-22` locators are recorded as background context in [VDAF/FLP.lean](../../CslibFrontier/Crypto/Protocols/VDAF/FLP.lean) (noting the quotient-polynomial FLP challenge-domain difference from NTT evaluation domains and `prio3SumCircuit`'s explicit `(value, b_0, ..., b_{bits-1})` gate-0 encoding, tracked under `#18077`); [VDAF/Basic.lean](../../CslibFrontier/Crypto/Protocols/VDAF/Basic.lean) and [VDAF/Prio3.lean](../../CslibFrontier/Crypto/Protocols/VDAF/Prio3.lean) retain unverified background references to `draft-irtf-cfrg-vdaf`.

<a id="bennettbrassard1984"></a>
## bennettbrassard1984

Charles H. Bennett and Gilles Brassard.
"Quantum Cryptography: Public Key Distribution and Coin Tossing."
*Proceedings of the IEEE International Conference on Computers, Systems and Signal Processing*, Bangalore, vol. 1, pp. 175-179, December 1984 (bibliography key `BennettBrassard1984`); open-access 1984 proceedings scan `arXiv:2003.06557v1` (6 PDF pages; printed pp. 175-179 appear on PDF pp. 2-6), https://arxiv.org/abs/2003.06557 , https://arxiv.org/pdf/2003.06557v1.pdf . Checked firsthand on 2026-12-24 UTC against `arXiv:2003.06557v1` (SHA-256 `6c936dc191cbd5c54a69170a57ed46dbc2a5df9b7acea00cf819644284950f27`): Section II ("Essential Properties of Polarized Photons", printed pp. 175-176 / PDF pp. 2-3) and Section III ("Quantum Public Key Distribution", printed pp. 176-178 / PDF pp. 3-5, with Section IV beginning on printed p. 178 / PDF p. 5, including the `1/4` naive rectilinear intercept-and-resend sifted disagreement rate on printed p. 177 / PDF p. 4).
Verified locators are recorded in [BB84.lean](../../CslibFrontier/Crypto/Quantum/Information/BB84.lean).

<a id="bht1998"></a>
## bht1998

Gilles Brassard, Peter Høyer, and Alain Tapp.
"Quantum Cryptanalysis of Hash and Claw-Free Functions."
*LATIN '98: Theoretical Informatics*, Lecture Notes in Computer Science 1380, pp. 163-169, Springer, 1998 (bibliography key `BHT1998`). https://doi.org/10.1007/BFb0054319 ; open-access preliminary preprint titled "Quantum Algorithm for the Collision Problem", `arXiv:quant-ph/9705002v1` (8 pages, dated 1 May 1997; printed page equals PDF page), https://arxiv.org/abs/quant-ph/9705002 , https://arxiv.org/pdf/quant-ph/9705002v1.pdf . Checked firsthand on 2026-12-24 UTC against `arXiv:quant-ph/9705002v1` (SHA-256 `1560d4fe06fba805102e91fa8748448df789c8a7d215681074b86b618cb05310`): Section 2 ("Algorithms for the collision problem", printed/PDF pp. 3-6, with algorithm `Collision(F, k)` on p. 4, Theorems 1 and 2 on p. 5, Corollary 3 on p. 6, and Section 3 beginning on p. 7).
Verified preprint locators are recorded in [CollisionQrom.lean](../../CslibFrontier/Crypto/Quantum/QROM/CollisionQrom.lean) and [MerkleQrom.lean](../../CslibFrontier/Crypto/Quantum/QROM/MerkleQrom.lean).

<a id="konigrennerschaffner2009"></a>
## konigrennerschaffner2009

Robert König, Renato Renner, and Christian Schaffner.
"The Operational Meaning of Min- and Max-Entropy."
*IEEE Transactions on Information Theory* 55(9), 4337-4347, 2009 (bibliography key `KonigRennerSchaffner2009`). https://doi.org/10.1109/TIT.2009.2025545 ; open-access preprint `arXiv:0807.1338v2` (12 pages, dated 23 November 2015; printed page equals PDF page), https://arxiv.org/abs/0807.1338 , https://arxiv.org/pdf/0807.1338v2.pdf . Checked firsthand on 2026-12-24 UTC against `arXiv:0807.1338v2` (SHA-256 `250ec6cf10e9139e48c571dae2fe172d7f47f6c6ca606d28b32f5277d43cd1d3`): Section I.C.1 ("1.
Uncertainty about classical information", Eqs. (17) and (18), `p_guess(X|B) = 2^{-H_min(X|B)_rho}`, printed/PDF p. 5) and Section III.A ("Proof of the operational characterization of H_min", Lemma 4 and Theorem 1, printed/PDF pp. 8-9).
Verified `arXiv:0807.1338v2` locators are recorded in [MinEntropy.lean](../../CslibFrontier/Crypto/Quantum/Information/MinEntropy.lean).

<a id="renner2005"></a>
## renner2005

Renato Renner.
*Security of Quantum Key Distribution*, PhD thesis, ETH Zurich, Diss.
ETH No. 16242, September 2005 (bibliography key `Renner2005`); open-access thesis PDF `arXiv:quant-ph/0512258v2` (148 PDF pages, dated 11 January 2006; printed page equals PDF page minus 2), https://arxiv.org/abs/quant-ph/0512258 , https://arxiv.org/pdf/quant-ph/0512258v2.pdf . Checked firsthand on 2026-12-24 UTC against `arXiv:quant-ph/0512258v2` (SHA-256 `8995cf32eabbb5db2b472c02186072821bb6110fc4a8e92bd5599533fdd8397b`): Section 3.1.1 (Definition 3.1.1 on printed p. 35 / PDF p. 37 and Definition 3.1.2 on printed p. 36 / PDF p. 38), Section 3.2.1 (Definitions 3.2.1-3.2.2 and Remarks 3.2.4-3.2.5, printed pp. 43-45 / PDF pp. 45-47), Section 5.1 (Lemma 5.1.3, printed p. 82 / PDF p. 84), Section 5.4 (Lemma 5.4.3, printed pp. 85-86 / PDF pp. 87-88), Section 5.5 ("Security of privacy amplification", section opening on printed p. 86 / PDF p. 88, with Theorem 5.5.1 and Corollary 5.5.2 on printed p. 87 / PDF p. 89), Section 5.6 (Corollary 5.6.1, printed p. 88 / PDF p. 90), Section 6.1.3 ("Security definition for key distillation", section opening on printed p. 90 / PDF p. 92, with Definition 6.1.2 and Remark 6.1.3 on printed p. 91 / PDF p. 93), and Section 6.4 ("Classical post-processing", Fig. 6.3 on printed p. 97 / PDF p. 99 and Lemma 6.4.1 with proof on printed pp. 98-99 / PDF pp. 100-101).
Verified locators are recorded across [MinEntropy.lean](../../CslibFrontier/Crypto/Quantum/Information/MinEntropy.lean), [QuantumLHL.lean](../../CslibFrontier/Crypto/Quantum/Information/QuantumLHL.lean), and [BB84.lean](../../CslibFrontier/Crypto/Quantum/Information/BB84.lean).

<a id="tomamichelschaffnersmithrenner2011"></a>
## tomamichelschaffnersmithrenner2011

Marco Tomamichel, Christian Schaffner, Adam Smith, and Renato Renner.
"Leftover Hashing Against Quantum Side Information."
*IEEE Transactions on Information Theory* 57(8), 5524-5535, 2011 (bibliography key `TomamichelSchaffnerSmithRenner2011`). https://doi.org/10.1109/TIT.2011.2158473 ; open-access preprint `arXiv:1002.2436v1` (13 pages, dated 12 February 2010; printed page equals PDF page), https://arxiv.org/abs/1002.2436 , https://arxiv.org/pdf/1002.2436v1.pdf . Checked firsthand on 2026-12-24 UTC against `arXiv:1002.2436v1` (SHA-256 `e3bcc29a8f10b7c55805468aa9cc932beb07ab7a05c10ac89ab8fa051241057a`): Section I.D ("Main result", Lemma 2 and Eq. (8), printed/PDF p. 3, deduced from the `epsilon = 0` specialization on printed/PDF p. 7) and Section III (Lemmas 4 and 5 on printed/PDF p. 5 and Theorem 6 on printed/PDF p. 6).
Verified `arXiv:1002.2436v1` locators are recorded in [QuantumLHL.lean](../../CslibFrontier/Crypto/Quantum/Information/QuantumLHL.lean).
