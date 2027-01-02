# The Sharp Neumann Perimeter Bound Holds on Every Open Set of Finite Volume and Finite Perimeter, However Rough the Boundary

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/XCKTW.MNSKG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25810877  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25810876

## Abstract

We prove the sharp perimeter bound for the Neumann Riesz means at high energy, as a bound for the lower limit after subtracting the Weyl term, on every open set Ω of finite positive volume and finite perimeter in ℝᵈ, d ≥ 2, with no further condition on its boundary. Let H_Ω be the Neumann Laplacian and let P be the perimeter of Ω in the sense of De Giorgi. For every order σ > 0 the difference between Tr(E−H_Ω)₊^σ and its Weyl term L_(σ,d)|Ω|E^(σ+d/2), divided by E^(σ+(d−1)/2), has a lower limit of at least (1/4)L_(σ,d−1)P as E → ∞, where L_(σ,n) is the semiclassical constant in dimension n. No larger constant is possible, because bounded Lipschitz domains attain this one by a theorem of Frank and Larson. Together with a theorem of Nie for infinite perimeter, this proves Conjecture 8.2 of our earlier paper, for every open set of finite positive volume, of finite or infinite perimeter, and every order σ ≥ 1. The bound known before had the fraction 2/π² of the sharp constant. The proof constructs an explicit compact operator below the Neumann resolvent. After subtraction of the volume term, the traces of its sufficiently high powers localize at the reduced boundary, where the comparison recovers the reflected resolvent of a half-space as a smoothing parameter tends to zero. A one-sided counting estimate of Nie then gives all positive orders.

## Contents

- `paper/neumann_perimeter_bound_v1.pdf`: the paper (v1, 8 pages).
- `paper/neumann_perimeter_bound_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982369** (`2026-12-30 22:41:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
