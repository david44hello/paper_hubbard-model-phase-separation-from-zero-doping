# Light Doping Splits the Hubbard Model into an Undoped Phase and a Hole-Rich Phase at Every Fixed Strong Repulsion U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/RBSTR.BZKPD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25599282  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25599281

## Abstract

We consider the Hubbard model with nearest-neighbor hopping on the square and on the simple cubic lattice, in the ground state and in the thermodynamic limit. We prove that for every fixed large repulsion U the energy per site is exactly an affine function of the density of holes on an interval [0, δ_U] with δ_U > 0. So a lightly doped system separates into the undoped one and a phase that is rich in holes. For the t-J model this was proposed by Emery, Kivelson and Lin in 1990. In units of (4/U)^(d/(d+2)), where d is 2 or 3, the length δ_U of the interval tends to a constant for large U, which is given explicitly in terms of the ground state energy of the undoped antiferromagnet. Let ν > 0, and let U be large depending on ν. In the ground states with a density of at most 1 - ν times the leading-order value of δ_U, nearly all large cubes, in the mean and for a suitable position of their grid, are nearly undoped, or have a density of at least 1 - ν times this value, on arbitrarily large scales. In a companion paper we proved that the energy is an affine function on an interval that begins at a small positive density, and it was open if the phase with few holes has any. The difficulty is that the undoped ground state contains empty sites too, in virtual pairs with doubly occupied sites, and that no local measurement that we know tells a real hole from a virtual one without a cost per volume. Here we define the real holes by a random matching of the doubly occupied sites with empty sites. The empty sites without a partner are the real holes, and their number is always the doping. The main new tool is an operator inequality for all states: the doubly occupied sites in a random neighborhood of the real holes cost the energy U/2 each, with an error that is proportional to the number of the real holes and not to the volume.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`).

All four main results of the paper — Theorem 1.1 (`FromZero.linearity`), Corollary 1.2 (`FromZero.endpoints`), Theorem 1.3 (`FromZero.spatial_fractions`), and Theorem 7.1 (`FromZero.scaled_linearity`) — are proved unconditionally in [`lean/`](lean/README.md) in both dimensions d = 2 and d = 3, using only Lean's three standard axioms, with no external results assumed and no custom Lean axioms. Theorem numbers as in version 1 of the paper.

- **Claim map & guide:** [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/README.md`](lean/README.md) (build and verification instructions).
- **Blog and proof news:** https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-phase-separation-from-zero-doping/

## Contents

- `paper/hubbard_model_undoped_and_hole_rich_v1.pdf`: the paper (v1, 25 pages).
- `paper/hubbard_model_undoped_and_hole_rich_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization and verification files (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: licensing and third-party attribution notices.
- `timestamps/v1/`, `timestamps/lean_v1/`: cryptographic timestamp proofs for the paper and Lean files.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean work and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved (see [`LICENSE`](LICENSE)).
- Earlier inherited Lean files listed in [`NOTICE`](NOTICE): licensed under the Apache License, Version 2.0 (see [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 12:06:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (2,896 files: Lean 4 formalization under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 07:37:25 UTC` (verified) | Bitcoin (OpenTimestamps): Submitted `2026-12-29 07:37 UTC` (pending Bitcoin block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
