# The Uniform Weighted Yau–Tian–Donaldson Conjecture Holds for All Real Kähler Classes on Compact Manifolds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/HVSQF.DQGGK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25747769  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25649159  
**Hexagon Math:** https://hexagonmath.org/2612.08806

## Abstract

We prove the uniform weighted Yau–Tian–Donaldson conjecture for every real Kähler class on a compact connected Kähler manifold of positive dimension. Earlier results required either a polarized class or no continuous symmetries; we remove both restrictions and allow arbitrary smooth positive weights v, w on the moment polytope. Fix a maximal compact torus T of reduced automorphisms. We show that a real Kähler class admits a (v, w)-extremal metric if and only if a single positive constant bounds the weighted Donaldson–Futaki invariant from below by the reduced d₁-norm, or up to scaling by the reduced J-slope, across all smooth dominating T-equivariant Kähler test configurations with reduced simple normal crossing central fiber. Calabi's extremal metrics appear as a special case, and taking v = 1 with constant scalar average yields the constant scalar curvature criterion without imposing vanishing of the Futaki character in advance. We also identify the reduced-d₁ coercivity threshold with the infimum of these slope quotients over positive-norm configurations. The proof combines equivariant barycentric vertex approximation with complementary-weight transfer.

## Lean 4 Verification

Lean 4 and nanoda 0.4.32 checked the proofs, and `lake comparator` compared ten formal statements with their proofs. They prove Theorem 1.1, Corollary 1.2, Theorem 4.1, Lemma 4.5, Proposition 5.2 and the limits in Lemma 1.3 from 41 named entries of published results of other authors, passed as explicit Lean hypotheses with only Lean’s three standard axioms and no computer checks. The paper’s alternate proofs of cited steps, its comparisons with earlier work, Table 1, and the standard enrichment of a test configuration with its complexified torus lift, invariant Kähler form and normalized moment map stay outside Lean. See the [Lean guide](lean/README.md) and the [overview](lean/WHAT_TO_READ.md).

Lean 4 source: https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/tree/main/lean

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weighted_extremal_metrics_kahler_classes/

## Contents

- `paper/weighted_extremal_metrics_kahler_classes_v3.pdf`: the paper (v3, 34 pages).
- `paper/weighted_extremal_metrics_kahler_classes_v3.tex`: its LaTeX source.
- `paper/fig1_kahler_weight_phase.pdf, paper/fig2_sharp_threshold_cone.pdf, paper/fig3_barycentric_vertex.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:09:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981660** (`2026-12-26 07:36:36 UTC`)
- **`v1_lean`** — [`timestamps/v1_lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1_lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1_lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1_lean/SHA256SUMS.txt) (776 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 18:38:50 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 18:38 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 19:00:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981722** (`2026-12-26 19:15:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:55:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982146** (`2026-12-29 10:37:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
