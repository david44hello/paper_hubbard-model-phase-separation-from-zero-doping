<!-- LIVE-LINKS-START -->
**Lean 4, nanoda, and Comparator checked the proofs of this version.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms have the stated types. | Passed |
| nanoda | An independent kernel checks the exported proofs. | Passed |
| Comparator | The proved theorems match the stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-phase-separation-from-zero-doping/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping/tree/main/lean

# Light Doping Splits the Hubbard Model into an Undoped Phase and a Hole-Rich Phase at Every Fixed Strong Repulsion U

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hubbard-model-phase-separation-from-zero-doping).

## What the four proofs establish

Consider nearest-neighbor hopping of amplitude one on the square lattice (d = 2) or the simple cubic lattice (d = 3). On an even torus of side L with N = L^d sites, let E_h be the lowest energy with N−h electrons and uncentered on-site repulsion U. The hole density is δ = h/N. The excess energy e_U(δ) is the limit of (E_h − E_0 + 2dh)/N as L tends to infinity along even tori with 0 ≤ h ≤ N and h/N tending to δ.

Write J = 4/U and R = J^(−1/(d+2)). Let a be the limiting maximum sum of nearest-neighbor singlet projections per site at half filling with one electron on each site, counting each bond once. With K₂ = 2π and K₃ = (3/5)(6π²)^(2/3), set ρ_\* = (ad/(2K_d))^(d/(d+2)) and κ = (1+2/d)K_d ρ_\*^(2/d). The critical density δ_c = ρ_\* R^(−d) gives the leading scale of the endpoint.

| Paper | Proof in the FromZero namespace | Conclusion in both dimensions |
| --- | --- | --- |
| Theorem 1.1 | `linearity` | For every 0 < ν < 1 and sufficiently large fixed U depending on d and ν, the limit exists throughout [0,1] and one slope m gives e_U(δ) = mδ throughout [0,(1−ν)δ_c]. |
| Corollary 1.2 | `endpoints` | For all sufficiently large U, the largest endpoint δ_U of linearity from zero within [0,1] is positive and attained. As U grows, R²m tends to κ and R^d δ_U tends to ρ_\*. In two dimensions √U δ_U tends to 2ρ_\*. |
| Theorem 1.3 | `spatial_fractions` | For 0 < ν < 1 and sufficiently large fixed U, both bounds below hold on arbitrarily large scales for ground states at 0 ≤ h/N ≤ (1−ν)δ_c. |
| Theorem 7.1 | `scaled_linearity` | For 0 < ν < 1 and sufficiently large fixed U, the printed formula is that of Theorem 1.1. Lean proves it together with exact linearity of R^(d+2)e_U(ρ R^(−d)) on [0,(1−ν)ρ_\*]. |

In Theorem 1.3 the lower threshold for U precedes the tolerance ε > 0. For every sufficiently large t, with the threshold independent of U, there are an ℓ in [t,2t] and a positive integer q = ℓR with the following property. On every sufficiently large even torus, each pure or mixed ground state in the specified sector and each nonempty disjoint family of side-q cubes covering at least 1−ε of the sites admit **one translation** with both properties below. In a cube let X be its number of sites minus its measured number of electrons, and put A = ρ_\* ℓ^d.

* The expected fraction with X < −εA or εA ≤ X ≤ (1−ν)A is at most ε.
* The expected fraction with X ≥ (1−ν)A is at least h/(3δ_c N) − ε.

This includes regular grids. The larger of the two repulsion thresholds for Theorems 1.1 and 1.3 works for both. The result gives neither a numerical threshold for U nor the shape or connectedness of a region.

## Proof and scope

The [proofs](FromZero/MainProof.lean) take no paper step, external theorem or computer calculation as a hypothesis. There are no additional axiom declarations. In the [claim map](CLAIM_MAP.tsv), the comparator column identifies which statements the comparison targets. The map identifies the intermediate results and the [guide](WHAT_TO_READ.md) explains the proof. Proposition 4.1 is the cleaning inequality for sector vectors under the assumptions of Section 4. Lemma 5.2 uses the prescribed product cutoff, 0 < b ≤ 1/8 and 0 < c₅ ≤ 1. Section 5 takes this scale convention from [the companion paper on positive densities](https://doi.org/10.5281/zenodo.25595982). Proposition 5.3 uses the same cutoff with a further upper bound on c₅ depending on c₄. 
[Proposition 6.1 and Corollary 7.2](FromZero/SelectedClaims.lean) use the constructed circuit and the rounding convention of Section 5, which cites [Section 3.1 of the companion paper](https://doi.org/10.5281/zenodo.25595349). For every sufficiently large requested base width S and sufficiently large U depending on S, the estimates hold for every compatible width q/R in [S,S+1], including the first one. Compatibility requires the integer q to be divisible by a prescribed power of two. The coefficient of the term a_k h in Proposition 6.1 can be fixed using only d. Corollary 7.2 uses 0 < b ≤ b₀ < 1/8. For each requested ν > 0, `expected_for_density` takes b = min(b₀, ν/8) as in the reduction in Theorem 7.1, so the charge range contains the requested one. The bounds concern the product grid with the divisibility conditions in the [guide](WHAT_TO_READ.md). The formulations without this rounding convention or with arbitrary cutoffs or circuit parameters remain unproved. None of the four compared results requires a choice of circuit or divisibility of the torus side beyond evenness.

## How to verify

Install Lean with Elan and use the pinned Lean and Mathlib 4.35.0 versions. This is a large build. We suggest 32 GiB of available memory and four Lean workers as a starting point. From the `lean` directory of a checkout with network access for the pinned dependencies, run

```sh
LEAN_NUM_THREADS=4 ./scripts/check.sh
```

The script verifies the statement hashes, builds the solution and comparison modules, prints the four types and their axioms, and runs the standard Lake comparator. A successful run ends with `All four comparisons passed.` Only [DopingChallenge.lean](DopingChallenge.lean) contains four open proof bodies, one for each comparison problem. [DopingSolution.lean](DopingSolution.lean) imports the proofs independently. Comparator checks the proofs against the Lean statements. Checking the correspondence with the paper requires reading the statements and definitions.

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. Earlier Apache-2.0 material from revision `11fdc534805b04627ec5d240b4eee15b6136ec53` retains its terms. See the file list and adaptations in [NOTICE](../NOTICE), [LICENSE](../LICENSE) and the [Apache license text](../third_party/Apache-2.0.txt).
