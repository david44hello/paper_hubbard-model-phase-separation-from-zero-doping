# Light Doping Splits the Hubbard Model into an Undoped Phase and a Hole-Rich Phase at Every Fixed Strong Repulsion U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/RBSTR.BZKPD  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25838475  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25599281  
**Hexagon Math:** https://hexagonmath.org/2612.11015

## Abstract

Visscher argued in 1974 that the lightly doped Hubbard model on the simple cubic lattice at strong repulsion U separates into an undoped antiferromagnet and a hole-rich ferromagnet; Emery, Kivelson and Lin proposed a similar separation for the t-J model in 1990. For the pure Hubbard model with unit nearest-neighbor hopping on the square (d = 2) and simple cubic (d = 3) lattices, we prove that for every fixed large U the thermodynamic ground-state energy per site is exactly affine in the hole density on [0, δ_U] (δ_U > 0), with (U/4)^(d/(d+2)) δ_U → ρ_* as U → ∞, determined explicitly by the undoped spin-1/2 Heisenberg energy density. For every 0 < ν < 1 and U ≥ U_ν, in every ground state on a large even torus at density at most (1 - ν) ρ_* (4/U)^(d/(d+2)), on arbitrarily large scales for a suitable grid shift, the expected fraction of cubes that are nearly undoped or hole-rich approaches 1. A finite-range unitary circuit and random matching of doubly occupied and empty sites yield an operator inequality with error proportional to the real-hole count rather than the volume.

## Lean 4 Verification

The Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization proves all four headline results of version 3 (`Theorem 1.1`, `Corollary 1.2`, `Theorem 1.3`, and `Theorem 7.1`) for both the square lattice (`d = 2`) and the simple cubic lattice (`d = 3`) across `4` compared declarations (`FromZero.linearity`, `FromZero.endpoints`, `FromZero.spatial_fractions`, and `FromZero.scaled_linearity`) verified against `DopingChallenge.lean` with `lake comparator` and independently checked with `nanoda` (`0.4.32`). All four declarations are proved unconditionally using only Lean's three standard axioms, with no external literature hypotheses, no extra axioms, no external computer checks, no `native_decide`, and no steps of the paper's own deduction assumed. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements and verification instructions.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-phase-separation-from-zero-doping/

## Contents

- `paper/hubbard_model_undoped_and_hole_rich_v3.pdf`: the paper (v3, 33 pages).
- `paper/hubbard_model_undoped_and_hole_rich_v3.tex`: its LaTeX source.
- `paper/fig1_energy_and_cubes.pdf, paper/fig2_random_matching.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean work and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved (see [`LICENSE`](LICENSE)).
- Earlier inherited Lean files listed in [`NOTICE`](NOTICE): licensed under the Apache License, Version 2.0 (see [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 12:06:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 08:10:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982134** (`2026-12-29 08:22:34 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 16:00:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (2,896 files: Lean 4 formalization under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 07:37:25 UTC` (verified) | Bitcoin (OpenTimestamps): Submitted `2026-12-29 07:37 UTC` (pending Bitcoin block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
