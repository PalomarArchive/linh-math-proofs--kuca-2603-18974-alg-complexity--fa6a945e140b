# Review guide: Algebraic Complexity, Sharp Degree Profiles, Hilbert-Function Rigidity, and Ultrametric Bounds for Polynomial Progressions

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25361647](https://doi.org/10.5281/zenodo.25361647)
- **Source problem:** [arXiv:2603.18974](https://arxiv.org/abs/2603.18974) (Problem 34)
- **Prior proof:** A. Gupta, *What polynomial progressions see: Polarization and true complexity* ([doi:10.5281/zenodo.25208353](https://doi.org/10.5281/zenodo.25208353))
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 89 | `646658b2c697ce4bdab29426148693b738445d05321e3daec7f192925da0e154` |
| [`Defs.lean`](Defs.lean) | 71 | `9d4581c170018a9537138d422323c89f4a9b854da6ec0e9c26d2f2ff308a67fa` |
| [`comparator.json`](comparator.json) | 15 | `f8b1410eff995faadbd369f92b65267d7db8f0ef27b89f01cc04e37c208e2157` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Kuca2603AlgComplexity.main_target`
- **Exported answer/definition(s):** `Kuca2603AlgComplexity.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Upper Bound on the Algebraic Complexity of Essentially Distinct Integer Polynomials

Formalization of Problem (`\label{Pr: upper bound on complexity}`) from Section 6.1 of:
Borys Kuca, *Joint ergodicity — 40 years on*, `arXiv:2603.18974` (2026)
(recording the open problem of Bergelson–Leibman–Lesigne 2007, Leibman 2009,
Frantzikinakis 2016, and Kuca 2022).

The problem asks to show that for every integer `ℓ ≥ 1` and any `ℓ` essentially distinct
integer polynomials `a₁, …, a_ℓ ∈ ℤ[t]`, their algebraic complexity is at most `ℓ - 1`.
Since the truth value of this open problem is unsettled in the source paper, `main_target`
is parameterized by `answer : Bool`.

## Notation Dictionary
- `EssentiallyDistinct a`: `a₁, …, a_ℓ ∈ ℤ[t]` are essentially distinct, i.e., each `a_i`
  and each difference `a_i - a_j` (`i ≠ j`) is nonconstant (`0 < natDegree`; Section 3.2).
- `IsAlgIndepOfDegree a d`: the progression `m, m + a₁(n), …, m + a_ℓ(n)` is algebraically
  independent of degree `d`, meaning there exist no `Q₀, Q₁, …, Q_ℓ ∈ ℤ[t]` with
  `max_{0 ≤ j ≤ ℓ} deg Q_j = d` such that `Q₀(m) + ∑_{j=1}^ℓ Q_j(m + a_j(n)) = 0` holds
  identically in `ℤ[m, n]` (equivalently, for all `m, n : ℤ`; Section 6.1, Definition &
  eq. `(E: algebraic independence)`).
- `HasAlgebraicComplexity a s`: `s : ℕ` is the smallest nonnegative integer such that
  `m, m + a₁(n), …, m + a_ℓ(n)` is algebraically independent of degree `s + 1`
  (Section 6.1, Definition).
- `UpperBoundOnComplexity`: for every `ℓ ≥ 1` and every `ℓ`-tuple of essentially distinct
  polynomials `a₁, …, a_ℓ ∈ ℤ[t]`, there exists `s ≤ ℓ - 1` such that `a` has algebraic
  complexity `s` (Section 6.1, `\label{Pr: upper bound on complexity}`).
-/

namespace Kuca2603AlgComplexity

/-- A tuple of integer polynomials `a₁, …, a_ℓ ∈ ℤ[t]` is *essentially distinct*
(`arXiv:2603.18974`, Section 3.2 & Section 6.1) if every `a_i` is nonconstant and every
difference `a_i - a_j` (`i ≠ j`) is nonconstant. -/
def EssentiallyDistinct {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) : Prop :=
  (∀ i : Fin ℓ, 0 < (a i).natDegree) ∧
  (∀ i j : Fin ℓ, i ≠ j → 0 < (a i - a j).natDegree)

/-- The polynomial progression `m, m + a₁(n), …, m + a_ℓ(n)` is *algebraically independent
of degree `d`* (`arXiv:2603.18974`, Section 6.1, Definition & eq. `(E: algebraic independence)`)
if there exist no polynomials `Q₀, Q₁, …, Q_ℓ ∈ ℤ[t]` with `max_{0 ≤ j ≤ ℓ} deg Q_j = d`
satisfying `Q₀(m) + ∑_{j=1}^ℓ Q_j(m + a_j(n)) = 0` identically in `ℤ[m, n]` (equivalently,
for all `m, n : ℤ`, since `ℤ` is an infinite integral domain). -/
def IsAlgIndepOfDegree {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (d : ℕ) : Prop :=
  ¬ ∃ Q : Fin (ℓ + 1) → Polynomial ℤ,
    Finset.univ.sup (fun j : Fin (ℓ + 1) => (Q j).degree) = (d : WithBot ℕ) ∧
    ∀ m n : ℤ, (Q 0).eval m + ∑ j : Fin ℓ, (Q j.succ).eval (m + (a j).eval n) = 0

/-- Integer polynomials `a₁, …, a_ℓ ∈ ℤ[t]` have *algebraic complexity `s`* (`s : ℕ`)
(`arXiv:2603.18974`, Section 6.1, Definition) if `s` is the smallest nonnegative integer
such that the progression `m, m + a₁(n), …, m + a_ℓ(n)` is algebraically independent of
degree `s + 1`. -/
def HasAlgebraicComplexity {ℓ : ℕ} (a : Fin ℓ → Polynomial ℤ) (s : ℕ) : Prop :=
  IsAlgIndepOfDegree a (s + 1) ∧ ∀ s' : ℕ, s' < s → ¬ IsAlgIndepOfDegree a (s' + 1)

/-- **Problem (Upper bound on complexity)** (`\label{Pr: upper bound on complexity}`,
`arXiv:2603.18974`, Section 6.1): for every `ℓ ≥ 1` and every `ℓ`-tuple of essentially
distinct integer polynomials `a₁, …, a_ℓ ∈ ℤ[t]`, their algebraic complexity exists and
is at most `ℓ - 1`. -/
def UpperBoundOnComplexity : Prop :=
  ∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∀ (a : Fin ℓ → Polynomial ℤ), EssentiallyDistinct a →
      ∃ s : ℕ, s ≤ ℓ - 1 ∧ HasAlgebraicComplexity a s

/-- Open truth value of Problem (Upper bound on complexity) (`\label{Pr: upper bound on complexity}`,
`arXiv:2603.18974`, Section 6.1): `true` if every `ℓ ≥ 1` essentially distinct integer
polynomials have algebraic complexity at most `ℓ - 1`, and `false` otherwise. -/
def answer : Bool := sorry

/-- Main target (`arXiv:2603.18974`, Section 6.1, `\label{Pr: upper bound on complexity}`):
settle whether every `ℓ ≥ 1` essentially distinct integer polynomials have algebraic
complexity at most `ℓ - 1`, according to `answer`. -/
theorem main_target :
    if answer then UpperBoundOnComplexity else ¬ UpperBoundOnComplexity := by
  sorry

end Kuca2603AlgComplexity

end
```

## 2. Dictionary to the paper and mechanization boundary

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
| `Kuca2603AlgComplexity.topPoly` | Top weight-W slice polynomial R_u(T) of F at weight D (Lemma 2.2) |
| `Kuca2603AlgComplexity.weighted_top_monomial_bound` | Lemma 2.2 (Weighted top-monomial bound for shifted sums) |
| `Kuca2603AlgComplexity.algebraic_relation_degree_bound` | Corollary 1.2(a) degree bound d <= l - 1 (d + 1 <= l) for integer polynomial relations |
| `Kuca2603AlgComplexity.isAlgIndepOfDegree_of_ge` | Algebraic independence of all degrees d >= l for l essentially distinct polynomials |
| `Kuca2603AlgComplexity.upperBoundOnComplexity` | Independent Hasse-derivative proof of UpperBoundOnComplexity (Problem 34 of arXiv:2603.18974) |
| `Kuca2603AlgComplexity.answer` | Boolean truth value (true) for Problem 34 of arXiv:2603.18974 |
| `Kuca2603AlgComplexity.main_target` | Main formal target theorem matching Challenge.lean (Problem 34 of arXiv:2603.18974) |

- **Formalized scope:** Mechanized unconditionally across four sorry-free Lean modules (Defs.lean, HermiteHasse.lean, WeightedBound.lean, Solution.lean) and independently verified using only the three standard axioms (propext, Quot.sound, Classical.choice; zero custom axioms). HermiteHasse.lean formalizes Lemma 2.1 (hermite_hasse_vanishing_bound and hermite_hasse_shifted_sum_bound) over any field K where C(q, k) != 0 for 0 <= k <= q; WeightedBound.lean formalizes Lemma 2.2 (weighted_top_monomial_bound) over any field K where C(q, k) != 0 for 0 <= k <= q <= M; Solution.lean formalizes Corollary 1.2(a) (algebraic_relation_degree_bound), isAlgIndepOfDegree_of_ge, upperBoundOnComplexity, answer := true, and main_target, giving an independent Hasse-derivative proof of the bound posed in Problem 34 of arXiv:2603.18974 (previously proved via confluent Vandermonde derivative matrices by A. Gupta, doi:10.5281/zenodo.25208353) for all l >= 1 and all essentially distinct integer polynomials. The structural extensions in RESEARCH_NOTE.pdf (Theorem 1.1 transcendental-pivot and degree-profile dominance, Corollary 1.2(b)-(c), Lemma 3.1, Theorem 3.2, Corollary 3.3, Definition 4.1, Theorems 4.2-4.3, Corollary 4.4, and Proposition 5.1) are proved analytically in RESEARCH_NOTE.pdf and are not formalized in Lean.
- **Mechanization boundary:** Independently verified in Lean (4 sorry-free modules, using only the three standard axioms propext, Quot.sound, Classical.choice) for Lemma 2.1, Lemma 2.2, and an independent, unconditional Hasse-derivative proof of the bound posed in Kuca's Problem 34 (Corollary 1.2(a) / UpperBoundOnComplexity for all l >= 1 and all essentially distinct integer polynomials; previously proved via confluent Vandermonde derivative matrices by A. Gupta, doi:10.5281/zenodo.25208353). All additional structural refinements, dynamical corollaries (invoking Kuca 2023 Theorem 1.18 and Hernandez 2025 Lemma 2.6 and Theorems A-B), ultrametric and polarized/true/Host-Kra complexity bounds (invoking Gupta 2026 Theorem 1.2), and sharpness constructions and bivariate boundaries (Theorem 1.1, Corollary 1.2(b)-(c), Lemma 3.1, Theorem 3.2, Corollary 3.3, Theorems 4.2-4.3, Corollary 4.4, Proposition 5.1) are proved analytically in RESEARCH_NOTE.pdf.
- **Statement divergences from source paper:** Two scoped differences between the Lean formalization and RESEARCH_NOTE.pdf: (1) Lean formalizes the exact target statement UpperBoundOnComplexity (Problem 34 of arXiv:2603.18974, i.e., Corollary 1.2(a) over Z[t]) together with the core engines Lemma 2.1 and Lemma 2.2 in full field generality, whereas RESEARCH_NOTE.pdf additionally establishes transcendental-pivot and affine-linear transfer, sharp degree-profile dominance, universal {0,1}-step graded span monotonicity, sharp graded Hilbert-function bounds and affine-pencil rigidity, Weyl-polynomial growth and l-step Weyl recurrence stabilization, ultrametric degree-tree and polarized/true/Host-Kra bounds, and sharpness witnesses/bivariate boundaries (Theorem 1.1, Corollary 1.2(b)-(c), Lemma 3.1, Theorem 3.2, Corollary 3.3, Theorems 4.2-4.3, Corollary 4.4, Proposition 5.1). (2) In Defs.lean and Solution.lean, algebraic relations are stated via pointwise vanishing for all m, n in Z and lifted to bivariate polynomial identities in Q[n][y] (biv_eq_zero_of_eval_zero), which is equivalent over Z to vanishing in Z[m, n]; in HermiteHasse.lean and WeightedBound.lean, the characteristic assumption is stated directly as nonvanishing of binomial coefficients C(q, k) != 0 in K (which holds whenever char(K) = 0 or char(K) > M).

## 3. Proof architecture and module map

Section 1 defines algebraic complexity, situates Problem 34 of Kuca (arXiv:2603.18974) alongside prior partial results and A. Gupta's prior confluent-Vandermonde proof (doi:10.5281/zenodo.25208353), and states Theorem 1.1 (transcendental-pivot bound and sharp degree-profile dominance for forms with nonzero slopes, pairwise nonconstant normalized shift differences, and transcendental pivot) and Corollary 1.2 (independent Hasse-derivative proof of Problem 34, mixed pivots, and pairwise non-parallel affine-linear forms). Section 2 proves the unconditional Hermite-Hasse shifted-sum degree bound (Lemma 2.1) using a single Hermite test polynomial without matrices or factorials, pairs it with top-degree weighted peeling (Lemma 2.2) to establish Theorem 1.1(a), and applies Hasse derivatives D_m^(u-1) to obtain the sharp degree-profile dominance in Theorem 1.1(b) and Corollary 1.2. Section 3 proves universal {0, 1}-step monotonicity of graded span dimensions over arbitrary nonzero commutative K-algebras with char(K) = 0 or char(K) > k via Hasse derivatives (Lemma 3.1), combines it with Theorem 1.1 on small subsets to prove sharp graded Hilbert-function and degree-truncated relation-space bounds dim_K(V^*_{<= k}/C) <= sum_{t=1}^k max(0, N - 1 - t) <= C(N - 1, 2) (valid for k < char(K) in positive characteristic and for the full relation space in characteristic 0) together with 1-dimensional affine-pencil equality rigidity for relations through degree N - 2 when N >= 3 and char(K) = 0 or char(K) > N - 2 (Theorem 3.2), and derives multivariate Weyl complexity, sharp Weyl-polynomial growth dim_R w_k(P) >= min(l, k), W(P) <= l, and uniform l-step Weyl recurrence stabilization via Chu-Vandermonde duality (Corollary 3.3). Section 4 refines weighted peeling across the ultrametric degree tree to prove recursive position-wise complexity bounds B_i(a_1, ..., a_N) <= N - 2 (Definition 4.1, Theorem 4.2), upgrades them to polarized, prime-field true, and Host-Kra complexity via tensor products of separating linear functionals (Theorem 4.3), and evaluates closed-form inhomogeneous families (Corollary 4.4). Section 5 proves sharpness at every characteristic and degree threshold—including recursive integer power-of-2 cascade extremizers—and maps the bivariate non-separation boundary, including the sharp quadratic ceiling D <= 2 for three linear-in-m variable-slope forms over characteristic zero with nonzero slopes and no pair differing by a constant after nonzero scalar rescaling (Proposition 5.1).

Total Lean source: **5 modules** (**1,425 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 89 | Upper Bound on the Algebraic Complexity of Essentially Distinct Integer Polynomials — `EssentiallyDistinct` (L45), `IsAlgIndepOfDegree` (L54), `HasAlgebraicComplexity` (L63), `UpperBoundOnComplexity` (L70), `answer` (L78), `main_target` (L83) |
| [`Defs.lean`](Defs.lean) | 71 | Shared Definitions: Upper Bound on Algebraic Complexity — `EssentiallyDistinct` (L39), `IsAlgIndepOfDegree` (L48), `HasAlgebraicComplexity` (L57), `UpperBoundOnComplexity` (L64) |
| [`HermiteHasse.lean`](HermiteHasse.lean) | 322 | HermiteHasse: Unconditional Hermite–Hasse Shifted-Sum Degree Bound (Lemma 3) — `hermite_hasse_vanishing_bound` (L94), `hermite_hasse_shifted_sum_bound` (L291) |
| [`Solution.lean`](Solution.lean) | 244 | Solution: Upper Bound `ℓ - 1` on the Algebraic Complexity of `ℓ` Essentially Distinct Polynomials — `algebraic_relation_degree_bound` (L93), `isAlgIndepOfDegree_of_ge` (L211), `upperBoundOnComplexity` (L220), `answer` (L234), `main_target` (L238) |
| [`WeightedBound.lean`](WeightedBound.lean) | 699 | WeightedBound: Weighted Top-Monomial Bound (Lemma 4) — `bivSupp` (L36), `mem_bivSupp` (L41), `bivSupp_nonempty_iff` (L56), `wt` (L70), `le_wt_of_coeff_ne_zero` (L73), `coeff_eq_zero_of_wt_lt` (L78), +14 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Kuca2603AlgComplexity.main_target'
```
