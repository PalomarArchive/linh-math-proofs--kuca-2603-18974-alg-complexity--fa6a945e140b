# Algebraic Complexity, Sharp Degree Profiles, and Hilbert-Function Rigidity for Polynomial Progressions

[![Palomar Verified (PALOMAR-2026-12-19-000302)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000302](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25361647](https://doi.org/10.5281/zenodo.25361647)  
**Source Problem:** [arXiv:2603.18974](https://arxiv.org/abs/2603.18974)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1)

## Quick Idea (Overview)

[![Research Overview (page 1)](OVERVIEW-1.png)](OVERVIEW.pdf)
[![Research Overview (page 2)](OVERVIEW-2.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25361647)

We give an independent, matrix-free, factorial-free Hasse-derivative proof that any l >= 1 essentially distinct integer polynomials have algebraic complexity at most l - 1 (the bound posed in Problem 34 of Kuca, arXiv:2603.18974, and previously proved via confluent Vandermonde derivative matrices by A. Gupta, doi:10.5281/zenodo.25208353), and establish three structural refinements. First (Theorem 1.1 and Corollary 1.2), over any field K of characteristic 0 or exceeding the relation degree D, consider N >= 2 polynomial forms c_j b(x) + a_j(x) in K[x_1, ..., x_s] with nonzero slopes c_j in K*, pairwise nonconstant normalized shift differences a_i/c_i - a_j/c_j not in K (i != j), and pivot b(x) transcendental over K(a_1/c_1, ..., a_N/c_N) (or pairwise non-parallel affine-linear forms in at least two variables); any nontrivial relation sum_{j=1}^N Q_j(c_j b(x) + a_j(x)) = 0 of maximum degree D obeys D <= |{j : Q_j != 0}| - 2 <= N - 2 and, when D >= 1, a sharp degree-profile law with sum_{j=1}^N max(0, deg Q_j) >= D(D + 5)/2, attained over Z[t] by power-of-2 cascades. Second (Lemma 3.1, Theorem 3.2, and Corollary 3.3), universal {0, 1}-step graded span monotonicity over any commutative K-algebra with char(K) = 0 or char(K) > k yields sharp graded Hilbert-function and relation-space bounds for these separated polynomial forms (N >= 2, or a nonconstant form when N = 1) and for pairwise non-parallel affine-linear forms in at least two variables: for every k >= 0 with char(K) = 0 or char(K) > k, the degree-truncated relation space modulo constants satisfies dim_K(V^*_{<= k} / C) <= sum_{t=1}^k max(0, N - 1 - t) <= C(N - 1, 2), and when char(K) = 0 the full relation space obeys dim_K(V^* / C) <= C(N - 1, 2) and dim_K(V^*) <= C(N, 2); moreover, for N >= 3 separated polynomial forms under char(K) = 0 or char(K) > N - 2, equality dim_K(V^*_{<= N - 2} / C) = C(N - 1, 2) holds if and only if the normalized shifts a_j/c_j form a one-dimensional affine pencil. On Weyl systems, this gives sharp Weyl-polynomial growth dim_R w_k(P) >= min(l, k) and uniform l-step Weyl recurrence stabilization. Finally (Proposition 4.1), explicit Frobenius witnesses and non-pivot counterexamples prove threshold sharpness across every hypothesis. For the polarized tropical theory, complete length <= 5 complexity equality, and prime-characteristic breakdown, see the companion sequel (doi:10.5281/zenodo.25431903, Hexagon 2612.04620).

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 5 Lean modules (1,425 lines total), including the 89-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (89 lines, SHA-256 `646658b2c697ce4b…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Kuca2603AlgComplexity.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Kuca2603AlgComplexity.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Kuca2603AlgComplexity.EssentiallyDistinct` | Essential distinctness of integer polynomials a_1, ..., a_l in Z[t] (Section 1) |
| `Kuca2603AlgComplexity.IsAlgIndepOfDegree` | Algebraic independence of degree d for m, m + a_1(n), ..., m + a_l(n) (Section 1, eq. (1.1)) |
| `Kuca2603AlgComplexity.HasAlgebraicComplexity` | Algebraic complexity s of essentially distinct polynomials a_1, ..., a_l (Section 1) |
| `Kuca2603AlgComplexity.UpperBoundOnComplexity` | Problem 34 of arXiv:2603.18974: algebraic complexity <= l - 1 for all l >= 1 (Corollary 1.2(a)) |
| `Kuca2603AlgComplexity.hermite_hasse_vanishing_bound` | Core vanishing form of Lemma 2.1 (top L coefficients of shifted sum vanish => L + 1 <= sum (q - p_u + 1)) |
| `Kuca2603AlgComplexity.hermite_hasse_shifted_sum_bound` | Lemma 2.1 (Unconditional Hermite-Hasse shifted-sum degree bound) |
| `Kuca2603AlgComplexity.wt` | Weighted degree wt_lambda(F) of a bivariate polynomial F in K[y, n] (Section 2) |
| `Kuca2603AlgComplexity.shiftPoly` | Shifted bivariate polynomial Q(y + a(n)) in K[n][y] (Section 2) |
| `Kuca2603AlgComplexity.topPoly` | Top weight-W slice polynomial R_u(T) of F at weight Delta (Lemma 2.2) |
| `Kuca2603AlgComplexity.weighted_top_monomial_bound` | Lemma 2.2 (Weighted top-monomial bound for shifted sums) |
| `Kuca2603AlgComplexity.algebraic_relation_degree_bound` | Corollary 1.2(a) degree bound d <= l - 1 (d + 1 <= l) for integer polynomial relations |
| `Kuca2603AlgComplexity.isAlgIndepOfDegree_of_ge` | Algebraic independence of all degrees d >= l for l essentially distinct polynomials |
| `Kuca2603AlgComplexity.upperBoundOnComplexity` | Independent Hasse-derivative proof of UpperBoundOnComplexity (Problem 34 of arXiv:2603.18974) |
| `Kuca2603AlgComplexity.answer` | Boolean truth value (true) for Problem 34 of arXiv:2603.18974 |
| `Kuca2603AlgComplexity.main_target` | Main formal target theorem matching Challenge.lean (Problem 34 of arXiv:2603.18974) |

**Scope:** Mechanized unconditionally across four sorry-free Lean modules (Defs.lean, HermiteHasse.lean, WeightedBound.lean, Solution.lean) and independently verified using only the three standard axioms (propext, Quot.sound, Classical.choice; zero custom axioms). HermiteHasse.lean formalizes Lemma 2.1 (hermite_hasse_vanishing_bound and hermite_hasse_shifted_sum_bound) over any field K where C(q, k) != 0 for 0 <= k <= q; WeightedBound.lean formalizes Lemma 2.2 (weighted_top_monomial_bound) over any field K where C(q, k) != 0 for 0 <= k <= q <= M; Solution.lean formalizes the degree-bound and algebraic-complexity statement of Corollary 1.2(a) over Z[t] (algebraic_relation_degree_bound, isAlgIndepOfDegree_of_ge, upperBoundOnComplexity, answer := true, and main_target), giving an independent Hasse-derivative proof of the bound posed in Problem 34 of arXiv:2603.18974 (previously proved via confluent Vandermonde derivative matrices by A. Gupta, doi:10.5281/zenodo.25208353) for all l >= 1 and all essentially distinct integer polynomials. The structural extensions in RESEARCH_NOTE.pdf (Theorem 1.1 transcendental-pivot and degree-profile dominance, the degree-profile and Weyl-complexity assertions of Corollary 1.2(a), Corollary 1.2(b)-(c), Lemma 3.1, Theorem 3.2, Corollary 3.3, and Proposition 4.1) are proved analytically in RESEARCH_NOTE.pdf and are not formalized in Lean.

**Mechanization boundary:** Independently verified in Lean (4 sorry-free modules, using only the three standard axioms propext, Quot.sound, Classical.choice) for Lemma 2.1, Lemma 2.2, and an independent, unconditional Hasse-derivative proof of the bound posed in Kuca's Problem 34 (the degree-bound and algebraic-complexity statement of Corollary 1.2(a) over Z[t] / UpperBoundOnComplexity for all l >= 1 and all essentially distinct integer polynomials; previously proved via confluent Vandermonde derivative matrices by A. Gupta, doi:10.5281/zenodo.25208353). All additional structural refinements, dynamical corollaries (invoking Kuca 2023 Theorem 1.18 and Hernandez 2025 Lemma 2.6 and Theorems A-B), and sharpness constructions and non-pivot counterexamples (Theorem 1.1, the degree-profile and Weyl-complexity assertions of Corollary 1.2(a), Corollary 1.2(b)-(c), Lemma 3.1, Theorem 3.2, Corollary 3.3, Proposition 4.1) are proved analytically in RESEARCH_NOTE.pdf.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000302`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `646658b2c697ce4b…`, `Defs.lean` `9d4581c170018a95…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity
cd kuca-2603-18974-alg-complexity
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Kuca2603AlgComplexity.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`HermiteHasse.lean`](HermiteHasse.lean), [`WeightedBound.lean`](WeightedBound.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kuca_2603_18974_alg_complexity,
  author       = {Linh V. H. Le},
  title        = {Algebraic Complexity, Sharp Degree Profiles, and Hilbert-Function Rigidity for Polynomial Progressions},
  year         = {2026},
  doi          = {10.5281/zenodo.25361647},
  url          = {https://doi.org/10.5281/zenodo.25361647}
}
```
