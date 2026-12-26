# Uniform Stability Decides Which Kähler Classes Carry Weighted Extremal Metrics

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/HVSQF.DQGGK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25649160  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25649159

## Abstract

We prove, for arbitrary smooth positive weights, that a real Kähler class on a compact connected Kähler manifold of positive dimension contains a weighted extremal metric if and only if it is uniformly stable relative to a fixed maximal compact torus of reduced automorphisms. Stability means that one positive constant bounds the weighted Donaldson–Futaki invariant from below by the reduced norm on all test configurations that are smooth and Kähler, dominate the product, have reduced simple normal crossing central fiber, and carry the action of that torus. The class need not come from a projective embedding, and the manifold may have symmetries. The result includes Calabi's extremal metrics and metrics of constant scalar curvature. We also show that the optimal coercivity coefficient of the weighted Mabuchi functional, for the reduced d₁ distance, is the infimum of the corresponding slope quotients. The main new step is an equivariant approximation. Given an invariant weak geodesic ray from zero, normalized to have zero energy and of finite ordinary Mabuchi slope, we move the mass of its non-Archimedean Monge–Ampère measure to the vertices of one equivariant resolution for each positive integer m. The dual energy gap between the new measure and the potential of the ray is at most (1+H)/m, where H is the entropy of the original measure. One sequence of positively time-rescaled configuration rays then recovers the slopes for all smooth balanced pairs of weights with positive first weight.

## Contents

- `paper/weighted_extremal_metrics_kahler_classes_v1.pdf`: the paper (v1, 29 pages).
- `paper/weighted_extremal_metrics_kahler_classes_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 statements, proofs, and verification instructions. Start with the [Lean guide](lean/README.md).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files (`lean/`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (see [`LICENSE-APACHE`](LICENSE-APACHE)). Files under `lean/WeightedYTD/Library/` are shortened copies from public libraries and keep the notices of their authors.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:09:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981660** (`2026-12-26 07:36:36 UTC`)
- **`v1_lean`** — [`timestamps/v1_lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1_lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1_lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weighted_extremal_metrics_kahler_classes/blob/main/timestamps/v1_lean/SHA256SUMS.txt) (776 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 18:38:50 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 18:38 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
