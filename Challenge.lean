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
