# Algebraic Complexity, Sharp Degree Profiles, and Hilbert-Function Rigidity for Polynomial Progressions

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity>
- **Source problem:** arXiv:2603.18974
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25361647>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000302](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove that any $\ell \ge 1$ essentially distinct integer polynomials have algebraic complexity at most $\ell - 1$ by a matrix-free, factorial-free Hasse-derivative argument, and establish three structural refinements. First, over any field $K$ of characteristic~$0$ or exceeding the relation degree~$D$, any nontrivial relation $\sum_{j=1}^N Q_j(c_j b(\mathbf{x}) + a_j(\mathbf{x})) = 0$ on $N \ge 2$ transcendental-pivot forms (or pairwise non-parallel affine-linear forms in at least two variables) obeys $D \le |\{j : Q_j \neq 0\}| - 2 \le N - 2$ and a sharp degree-profile law with $\sum_{j=1}^N \max(0, \deg Q_j) \ge D(D + 5)/2$, attained over $\Z[t]$ by power-of-$2$ cascades. Second, universal $\{0, 1\}$-step graded span monotonicity yields sharp Hilbert-function bounds, affine-pencil rigidity for the $\binom{N - 1}{2}$ relation-dimension ceiling, and uniform $\ell$-step Weyl recurrence stabilization. Finally, explicit Frobenius witnesses and non-pivot counterexamples prove threshold sharpness across every hypothesis.

## Introduction and main results

Let $\ell \ge 1$ be an integer. Following Bergelson (see~\cite[Section~3.1]{Kuc26}), we call integer polynomials $a_1, \dots, a_\ell \in \Z[t]$ *essentially distinct* if each $a_j$ ($1 \le j \le \ell$) and each difference $a_i - a_j$ ($1 \le i < j \le \ell$) is nonconstant. In~\cite{Kuc23} and Section~6.2 of the survey~\cite{Kuc26}, Kuca defined $a_1, \dots, a_\ell$ to have *algebraic complexity $s$* if $s \in \Z_{\ge 0}$ is the smallest nonnegative integer such that the polynomial progression
\[
  m,\; m + a_1(n),\; \dots,\; m + a_\ell(n)
\]
is *algebraically independent of degree $s + 1$*, meaning that there exist no polynomials $Q_0, Q_1, \dots, Q_\ell \in \Z[t]$ with $\max_{0 \le j \le \ell} \deg Q_j = s + 1$ satisfying
\begin{equation}
  Q_0(m) + Q_1\bigl(m + a_1(n)\bigr) + \cdots + Q_\ell\bigl(m + a_\ell(n)\bigr) = 0
\end{equation}
identically in $\Z[m, n]$. Throughout this paper we adopt the convention $\deg Q \in \Z_{\ge 0}$ for nonzero univariate polynomials $Q \in K[t] \setminus \{0\}$ and $\deg 0 = -\infty$, so that $\max_j \deg Q_j = \max \{ \deg Q_j : Q_j \neq 0 \} \in \Z_{\ge 0}$ for any tuple not identically zero.

By Kuca's theorem~\cite[Theorem~1.18]{Kuc23}, algebraic complexity coincides with the Weyl complexity governing multiple ergodic averages along $a_1(n), \dots, a_\ell(n)$ on connected Weyl systems, paralleling Gowers--Wolf true complexity~\cite{GW10} in additive combinatorics. Problem~34 (*Upper bound on complexity*) in Section~6.2 of Kuca's survey~\cite{Kuc26}---recording an open problem posed by Bergelson, Leibman, and Lesigne~\cite[Section~5]{BLL07}, Leibman~\cite[Section~0.9]{L10}, Frantzikinakis~\cite[Problem~9]{Fr16}, and Kuca~\cite[Conjecture~1.9]{Kuc23}---asks to show that any $\ell$ essentially distinct integer polynomials have algebraic complexity at most $\ell - 1$. Prior case analyses verified this sharp bound for $\ell \le 3$ (Frantzikinakis~\cite[Proposition~3.5]{Fr08}), for $\ell = 4$ (McClendon~\cite[Theorem~1]{McClendon}), and for homogeneous progressions of arbitrary length (Kuca~\cite[Theorem~1.11 and Proposition~4.3]{Kuc23}).

In a recent preprint, Gupta~\cite[Lemma~2.1, Corollary~2.2, and Theorems~1.2--1.4]{Gup26} proved the uniform upper bound $\ell - 1$ for position-wise Weyl complexity $\cW_i$, algebraic complexity $\cA_i$, polarized complexity $\Pi_i$, prime-field Gowers-norm true complexity $\cT_i$, and totally ergodic Host--Kra complexity $\HK_i$ (establishing $\cW_i = \cA_i \le \Pi_i = \cT_i = \HK_i \le \ell - 1$, including multivariate shifts $m + a_j(n_1, \dots, n_r)$) via confluent Vandermonde derivative matrices, while constructing a progression with $\cA_i = \cW_i = 3 < 4 = \Pi_i = \cT_i = \HK_i$ that answers Kuca's Problem~33 negatively.

Our first main theorem gives a self-contained, zero-casework, matrix-free, factorial-free proof of the algebraic complexity bound over arbitrary fields of zero or large characteristic, together with a sharp lower bound on the entire degree profile of any nontrivial relation. Writing the input forms as $c_j b(\mathbf{x}) + a_j(\mathbf{x})$ with a single shared polynomial $b(\mathbf{x})$ that is algebraically independent of the normalized shifts $\tilde{a}_j(\mathbf{x}) = a_j(\mathbf{x}) / c_j$ lets $b(\mathbf{x})$ decouple cleanly as a fresh indeterminate~$m$. This transcendental-pivot structure unifies standard progressions $m + a_j(n)$, mixed-pivot progressions, and pairwise non-parallel affine-linear forms in at least two variables under one theorem.

**Theorem (Transcendental-pivot relation bound and sharp degree-profile dominance).** 
Let $K$ be a field, let $s \ge 1$ and $N \ge 2$ be integers, let $c_1, \dots, c_N \in K^\times$, and let $b(\mathbf{x}), a_1(\mathbf{x}), \dots, a_N(\mathbf{x}) \in K[x_1, \dots, x_s]$. Set $\tilde{a}_j(\mathbf{x}) = a_j(\mathbf{x})/c_j \in K[\mathbf{x}]$ for $1 \le j \le N$, and assume:

  
- [\textup{(H1)}] $\tilde{a}_i(\mathbf{x}) - \tilde{a}_j(\mathbf{x}) \notin K$ for all $1 \le i < j \le N$;
  
- [\textup{(H2)}] $b(\mathbf{x})$ is transcendental over the subfield $K(\tilde{a}_1, \dots, \tilde{a}_N) \subseteq K(x_1, \dots, x_s)$.

Then, for a fresh indeterminate $m$, the map $(Q_1, \dots, Q_N) \mapsto (\widetilde{Q}_1, \dots, \widetilde{Q}_N)$ given by $\widetilde{Q}_j(t) = Q_j(c_j t)$ is a degree-preserving $K$-linear isomorphism from
\[
  \Bigl\{ (Q_1, \dots, Q_N) \in K[t]^N : \sum_{j=1}^N Q_j\bigl(c_j b(\mathbf{x}) + a_j(\mathbf{x})\bigr) = 0 \text{ in } K[\mathbf{x}] \Bigr\}
\]
onto
\[
  \Bigl\{ (\widetilde{Q}_1, \dots, \widetilde{Q}_N) \in K[t]^N : \sum_{j=1}^N \widetilde{Q}_j\bigl(m + \tilde{a}_j(\mathbf{x})\bigr) = 0 \text{ in } K[m, \mathbf{x}] \Bigr\}.
\]
Consequently, if $Q_1, \dots, Q_N \in K[t]$ are not all zero, satisfy $\sum_{j=1}^N Q_j(c_j b(\mathbf{x}) + a_j(\mathbf{x})) = 0$ in $K[x_1, \dots, x_s]$, and have maximum degree $D = \max \{ \deg Q_j : 1 \le j \le N,\; Q_j \neq 0 \} \in \Z_{\ge 0}$ with $\charK(K) = 0$ or $\charK(K) > D$, then:

  
- Letting $I^+ = \{ j \in \{1, \dots, N\} : Q_j \neq 0 \}$ denote the support, we have
  \[
    D \le |I^+| - 2 \le N - 2.
  \]
  
- If $D \ge 1$, then for every integer $1 \le u \le D$, at least $D - u + 3$ indices $j \in \{1, \dots, N\}$ satisfy $\deg Q_j \ge u$. Equivalently, writing $d_j = \max(0, \deg Q_j)$ and sorting $d_{(1)} \ge d_{(2)} \ge \cdots \ge d_{(N)}$, we have $N \ge D + 2$,
  \begin{equation}
    d_{(1)} = d_{(2)} = d_{(3)} = D, \qquad d_{(k)} \ge D - k + 3 \quad (3 \le k \le D + 2),
  \end{equation}
  and
  \[
    \sum_{j=1}^N \max(0, \deg Q_j) \ge \frac{D(D + 5)}{2}.
  \]

Unlike homogeneous progressions (which require at least $D + 2$ top-degree terms to cancel in degree~$D$), inhomogeneous progressions can realize a degree-$D$ relation with only three top-degree terms, provided the remaining degrees dominate the staircase $(D - 1, \dots, 1)$. For instance, at $D = 3$ the identity
\[
  (m^3 + 3m^2 - 3m) - 2(m + n)^3 + (m + 2n)^3 - 3(m + n^2)^2 + 3(m + n^4 - 2n^3) = 0
\]
achieves the minimal degree profile $(3, 3, 3, 2, 1)$ and degree sum $12 = 3(3 + 5)/2$.

Theorem~(thm:main) immediately settles Kuca's Problem~34, extends to mixed-pivot progressions, and applies to arbitrary systems of pairwise non-parallel affine-linear forms in at least two variables.

**Corollary (Resolution of Kuca's Problem~34~\cite{Kuc26}, mixed pivots, and affine-linear forms).** 
\leavevmode

  
- For every integer $\ell \ge 1$ and any $\ell$ essentially distinct polynomials $a_1, \dots, a_\ell \in \Z[t]$ (or in $K[n_1, \dots, n_r]$ over any field $K$ of characteristic~$0$), every nonzero relation of the form~(eq:alg-rel) (with $a_0 = 0$) satisfies $\max_{0 \le j \le \ell} \deg Q_j \le \ell - 1$ as well as the degree-profile bounds~(eq:degree-profile) of Theorem~(thm:main)\,\textup{(b)}. In particular, the algebraic complexity and (by Kuca~\cite[Theorem~1.18]{Kuc23} and Corollary~(cor:weyl)\,\textup{(a)}) the Weyl complexity of $a_1, \dots, a_\ell$---both globally and at every position $0 \le i \le \ell$---are at most $\ell - 1$.

  
- Let $K$ be a field, let $N \ge 2$, let $\mathbf{m} = (m_1, \dots, m_q)$ ($q \ge 1$) and $\mathbf{n} = (n_1, \dots, n_r)$ ($r \ge 1$) be disjoint variable tuples, let $c_1, \dots, c_N \in K^\times$, let $a_1, \dots, a_N \in K[\mathbf{n}]$ satisfy $a_i/c_i - a_j/c_j \notin K$ for $i < j$, and let $b(\mathbf{m}, \mathbf{n}) \in K[\mathbf{m}, \mathbf{n}] \setminus K[\mathbf{n}]$. Then all conclusions of Theorem~(thm:main) hold for $P_j(\mathbf{m}, \mathbf{n}) = c_j b(\mathbf{m}, \mathbf{n}) + a_j(\mathbf{n})$.

  
- Let $K$ be a field, let $r \ge 2$ and $N \ge 2$, and let $P_j(\mathbf{x}) = \mathbf{v}_j \cdot \mathbf{x} + \gamma_j \in K[x_1, \dots, x_r]$ ($\mathbf{v}_j \in K^r \setminus \{\mathbf{0}\}$, $\gamma_j \in K$) have pairwise $K$-linearly independent direction vectors $\mathbf{v}_i, \mathbf{v}_j$ for $1 \le i < j \le N$. Then every nonzero relation $\sum_{j=1}^N Q_j(P_j(\mathbf{x})) = 0$ of maximum degree $D$ with $\charK(K) = 0$ or $\charK(K) > D$ satisfies Theorem~(thm:main)\,\textup{(a)--(b)}.

The proof of Theorem~(thm:main) proceeds by a four-link algebraic chain: the transcendental-pivot isomorphism decouples $b(\mathbf{x})$ into an independent variable $m$, generic-line specialization reduces multivariate shifts to univariate shifts over $K(u_1, \dots, u_s)$, top-degree weighted peeling feeds a common-ceiling shifted slice into an unconditional Hermite--Hasse test-polynomial bound (Lemmas~(lem:hermite-hasse) and~(lem:weighted), Section~(sec:core)), and steeper-weight feedback closes the induction while Hasse differentiation $D_m^{(u-1)}$ yields the sharp degree profile. Two structural developments then branch from this core: combining Theorem~(thm:main) on small subsets with an independent $\partial_m$ constant-slice $\{0, 1\}$-step span-monotonicity law yields sharp graded Hilbert-function bounds, affine-pencil rigidity, and Weyl-polynomial and recurrence corollaries (Section~(sec:hilbert)); and explicit Frobenius witnesses, power-of-$2$ cascades, and non-pivot counterexamples establish exact sharpness across every threshold (Section~(sec:sharpness)). A streamlined polarized tropical ultrametric theory---yielding maximal-degree rigidity, complete five-way complexity equality for all lengths $\ell \le 5$ in characteristic~$0$, and universal prime-characteristic breakdown---is developed in the companion sequel~\cite{Le26b}.

## Hermite--Hasse shifted sums and proof of Theorem~(thm:main
)

Two structural obstructions govern any proof of Theorem~(thm:main). First, purely local, Wronskian, or pole-free analytic arguments cannot succeed without using polynomial nonnegativity of the $n$-exponents: over $\C(t)$, the rational tuple $(0, t, E/t, t + E/t)$ ($E \neq 0$) satisfies the cubic identity
\[
  (m + t)^3 + (m + E/t)^3 - (m^3 - 3Em) - \bigl((m + t + E/t)^3 - 3E(m + t + E/t)\bigr) = 0
\]
of relation degree $M = 3 > N - 2 = 2$, and substituting $t = e^z$ yields a pole-free entire counterexample $(0, e^z, E e^{-z}, e^z + E e^{-z})$. Second, when peeling the highest $n$-degree $\Delta$ from a polynomial sum, the shifted leading slices $R_u(T + \alpha_u)$ can have different degrees $q_u \le q$ and lowest nonzero exponents $p_u$; the unpadded span bound $\sum_u (q_u - p_u + 1) \ge \max_u q_u + 2$ fails already on the four-term identity
\[
  2T^3 - 3(T + 3)^3 + (T + 9)^3 - 162(T + 4) = 0,
\]
where each summand has $q_u - p_u + 1 = 1$ yet $\sum_u 1 = 4 < 5$. Padding every summand to a common degree ceiling $q$ restores a universal bound, and using Hasse derivatives removes all factorials and admits every field of characteristic~$0$ or characteristic exceeding $q$.

For any field $K$ and integer $s \ge 0$, define the $s$-th *Hasse derivative* $D_x^{(s)} : K[x] \to K[x]$ by
\[
  D_x^{(s)}\Bigl(\sum_{r \ge 0} c_r x^r\Bigr) = \sum_{r \ge s} \binom{r}{s} c_r x^{r - s}.
\]
Expanding $(x + y)^r = \sum_{s=0}^r \binom{r}{s} x^{r-s} y^s$ yields $f(x + y) = \sum_{s \ge 0} (D_x^{(s)} f)(x) y^s$ in $K[x, y]$. It follows immediately that $D_x^{(s)}(f(x + \alpha)) = (D_x^{(s)} f)(x + \alpha)$ for all $\alpha \in K$, and that whenever $f(x) = (x - \alpha)^d h(x)$ with $h \in K[x]$, we have $(D_x^{(s)} f)(\alpha) = 0$ for $0 \le s < d$ and $(D_x^{(d)} f)(\alpha) = h(\alpha)$. For $S \in K[T]$, it is convenient to set $\deg^*(S) = \deg S \in \Z_{\ge 0}$ if $S \neq 0$, and $\deg^*(0) = -1$.

**Lemma (Unconditional Hermite--Hasse shifted-sum degree bound).** 
Let $K$ be a field, let $q \ge 0$ be an integer with $\charK(K) = 0$ or $\charK(K) > q$, let $\alpha_1, \dots, \alpha_r \in K$ ($r \ge 1$) be pairwise distinct, and let $P_1, \dots, P_r \in K[T] \setminus \{0\}$ satisfy $\deg P_u \le q$ with lowest nonzero exponent $p_u = \min \{ k \ge 0 : [T^k] P_u(T) \neq 0 \}$. Then the shifted sum $S(T) = \sum_{u=1}^r P_u(T + \alpha_u) \in K[T]$ satisfies
\begin{equation}
  \deg^*(S) \ge q + 1 - \sum_{u=1}^r (q - p_u + 1).
\end{equation}

**Proof.** 
Set $d_u = q - p_u \in \{0, \dots, q\}$, $m = \sum_{u=1}^r (d_u + 1) \ge 1$, and $L = q - \deg^*(S) \in \{0, \dots, q + 1\}$. We must prove that $L \le m - 1$, which is immediate when $L = 0$. Assume therefore that $1 \le L \le q + 1$, and write $P_u(T) = \sum_{k=p_u}^q c_{u, k} T^k$ with $c_{u, p_u} \neq 0$.

Because $\charK(K) = 0$ or $\charK(K) > q$, every binomial coefficient $\binom{q}{k}$ with $0 \le k \le q$ lies in $K^\times$. Define $\gamma_{u, s} = \binom{q}{q - s}^{-1} c_{u, q - s}$ for $0 \le s \le d_u$, noting that $\gamma_{u, d_u} \neq 0$. For every integer $0 \le t \le L - 1$, we have $\deg^*(S) + 1 \le q - t \le q$, so $[T^{q - t}] S(T) = 0$ and $\binom{q}{q - t} \in K^\times$. Expanding $P_u(T + \alpha_u)$ and using the trinomial identity $\binom{q}{k}\binom{k}{q - t} = \binom{q}{q - t}\binom{t}{q - k}$ for $k \ge q - t$, we substitute $s = q - k$ and note that extending $0 \le s \le \min(d_u, t)$ to $0 \le s \le d_u$ adds only zero terms because $D_x^{(s)}(x^t) = 0$ for $s > t$:
\begin{align*}
  0 = [T^{q - t}] S(T)
  &= \sum_{u=1}^r \sum_{k = \max(p_u, q - t)}^q \gamma_{u, q - k} \binom{q}{k}\binom{k}{q - t} \alpha_u^{k - (q - t)} \\
  &= \binom{q}{q - t} \sum_{u=1}^r \sum_{s=0}^{d_u} \gamma_{u, s} \bigl(D_x^{(s)}(x^t)\bigr)(\alpha_u).
\end{align*}

Dividing by $\binom{q}{q - t} \in K^\times$, we see that the $K$-linear functional
\[
  \Lambda(f) = \sum_{u=1}^r \sum_{s=0}^{d_u} \gamma_{u, s} (D_x^{(s)} f)(\alpha_u)
\]
vanishes on $1, x, \dots, x^{L - 1}$, and hence on every polynomial $f \in K[x]$ of degree at most $L - 1$. On the other hand, the Hermite test polynomial
\[
  f(x) = (x - \alpha_1)^{d_1} \prod_{u=2}^r (x - \alpha_u)^{d_u + 1} \in K[x]
\]
has degree $m - 1$ and satisfies $\Lambda(f) = \gamma_{1, d_1} \prod_{u=2}^r (\alpha_1 - \alpha_u)^{d_u + 1} \neq 0$. Thus $m - 1 \ge L = q - \deg^*(S)$, which rearranges to $\deg^*(S) \ge q + 1 - m$.

To apply Lemma~(lem:hermite-hasse) inductively to a bivariate sum $\sum_{j=1}^N Q_j(y + a_j(n))$, we track the weighted degree of bivariate polynomials. For any integer $\lambda \ge 1$ and nonzero polynomial $F(y, n) = \sum_{a, k \ge 0} c_{a, k} n^a y^k \in K[y, n]$, define
\[
  \wt_\lambda(F) = \max \{ a + k \lambda : c_{a, k} \neq 0 \}
\]
and set $\wt_\lambda(0) = -\infty$. Note that $\wt_\lambda(F + G) \le \max(\wt_\lambda(F), \wt_\lambda(G))$ and $\wt_\lambda(F G) = \wt_\lambda(F) + \wt_\lambda(G)$. Figure~(fig:newton-peeling) illustrates the mechanism of Lemma~(lem:weighted): partitioning the shifts $a_j(n)$ into clusters $C_u$ according to their leading $[n^\Delta]$-coefficients $\alpha_u$ lowers the $n$-degree inside each child cluster sum $S_u$ (of relation degree $M_u$) to at most $\Delta - 1$, where the induction hypothesis at weight $\lambda = \Delta > \Delta - 1$ forces every $\wt_\Delta$-maximal monomial of $S_u$ to have large $y$-exponent $k \ge M_u - |C_u| + 1$. Extracting the top weight-$W_*$ slice (where $W_* = \max_u \wt_\Delta(S_u)$) yields unshifted child slice polynomials $R_u(T)$ whose shifted sum $\sum R_u(T + \alpha_u)$ shares the common degree ceiling $q = \lfloor W_* / \Delta \rfloor$, to which Lemma~(lem:hermite-hasse) applies with zero casework.

\begin{figure}[t]
\centering
\begin{tikzpicture}[x=0.92cm, y=0.88cm, >=Stealth]
  
  \begin{scope}[shift={(0, 0)}]
    \fill[gray!12] (0, 0) -- (0, 3.0) -- (5.4, 0) -- cycle;
    \draw[->] (0, 0) -- (6.0, 0) node[right, font=\footnotesize] {$k$};
    \draw[->] (0, 0) -- (0, 3.7) node[above, font=\footnotesize] {$a$};

    
    \draw[thick] (0, 3.0) -- (5.4, 0);
    \node[anchor=south west, font=\footnotesize] at (0.15, 2.98) {$a + k\Delta = W_*$};
    \node[font=\footnotesize\bfseries, anchor=north east] at (5.9, 3.65) {Child $S_u$ ($u \in U_*$)};

    
    \draw[dotted, thick] (2.7, 0) -- (2.7, 1.50);
    \draw[dotted] (4.95, 0) -- (4.95, 0.25);

    \draw (2.7, 0.08) -- (2.7, -0.08) node[below, font=\footnotesize] {$p_u$};
    \draw (4.95, 0.08) -- (4.95, -0.08) node[below, font=\footnotesize] {$q$};

    
    \fill[black] (2.7, 1.50) circle (2.2pt);
    \fill[black] (3.8, 0.89) circle (2.2pt);
    \fill[black] (4.95, 0.25) circle (2.2pt);

    
    \fill[gray!75] (0.7, 1.8) circle (1.7pt);
    \fill[gray!75] (1.4, 1.0) circle (1.7pt);
    \fill[gray!75] (2.2, 0.7) circle (1.7pt);
    \fill[gray!75] (3.4, 0.4) circle (1.7pt);

    
    \draw[<->, thick] (2.7, 2.25) -- (4.95, 2.25) node[midway, above, font=\footnotesize] {$\operatorname{supp}(R_u) \subseteq [p_u, q]$};
  \end{scope}

  
  \draw[->, thick] (6.35, 1.65) -- (8.35, 1.65)
    node[midway, above=3pt, font=\footnotesize, align=center] {$y \mapsto y + \alpha_u n^\Delta$\\[1pt]and $\textstyle\sum_{u \in U_*}$};

  
  \begin{scope}[shift={(8.9, 0)}]
    \fill[gray!12] (0, 0) -- (0, 3.0) -- (5.4, 0) -- cycle;
    \draw[->] (0, 0) -- (6.0, 0) node[right, font=\footnotesize] {$k$};
    \draw[->] (0, 0) -- (0, 3.7) node[above, font=\footnotesize] {$a$};

    
    \draw[thick] (0, 3.0) -- (5.4, 0);
    \node[anchor=south west, font=\footnotesize] at (0.15, 2.98) {$a + k\Delta = W_*$};
    \node[font=\footnotesize\bfseries, anchor=north east] at (5.9, 3.65) {Sum $S(y, n)$};

    
    \draw[dashed, blue!75!black] (1.05, 2.985) -- (3.76, 0);
    \node[blue!75!black, font=\footnotesize, anchor=south west] at (2.70, 2.18) {slope $-\lambda$ ($\lambda > \Delta$)};
    \draw[->, blue!75!black, thin] (2.72, 2.33) -- (1.65, 2.32);

    
    \draw[dotted, blue!75!black] (2.1, 0) -- (2.1, 1.83);
    \draw[dotted] (4.95, 0) -- (4.95, 0.25);

    \draw[blue!75!black] (2.1, 0.08) -- (2.1, -0.08) node[below, font=\footnotesize] {$k_0 = \deg^*(R_{\mathrm{top}})$};
    \draw (4.95, 0.08) -- (4.95, -0.08) node[below, font=\footnotesize] {$q$};

    
    \fill[black] (0.9, 2.50) circle (2.2pt);
    \fill[blue!75!black] (2.1, 1.83) circle (2.6pt);
    
    \filldraw[fill=white, draw=black, thick] (3.5, 1.06) circle (2.3pt);
    \filldraw[fill=white, draw=black, thick] (4.95, 0.25) circle (2.3pt);

    
    \fill[gray!75] (0.7, 1.7) circle (1.7pt);
    \fill[gray!75] (1.3, 0.9) circle (1.7pt);
    \fill[gray!75] (2.6, 0.6) circle (1.7pt);
  \end{scope}
\end{tikzpicture}
\caption{Weighted top-degree peeling in Lemma~(lem:weighted). Left: inside the top weight-$W_*$ slice $a + k \Delta = W_*$ of each surviving child cluster $S_u$ ($u \in U_*$), the unshifted slice polynomial $R_u(T)$ has support in $[p_u, q]$ with $p_u \ge M_u - |C_u| + 1$ and $q = \lfloor W_* / \Delta \rfloor$. Right: shifting $y \mapsto y + \alpha_u n^\Delta$ and summing over $u \in U_*$ contributes $R_u(T + \alpha_u)$ to $R_{\mathrm{top}}(T) = \sum_{u \in U_*} R_u(T + \alpha_u)$ inside $S(y, n)$, whose support can extend below $p_u$. Monomials at $k > k_0 = \deg^*(R_{\mathrm{top}})$ cancel in $R_{\mathrm{top}}$ (open circles); whenever $k_0 \ge 0$ (guaranteed for $M \ge N - 1$), Lemma~(lem:hermite-hasse) ensures a surviving monomial of $S$ at $k_0 \ge M - N + 1$ (blue dot), and every steeper line of slope $-\lambda$ ($\lambda > \Delta$) isolates the $\wt_\lambda$-maximal monomials of $S$ to $k \ge k_0$.}

\end{figure}

**Lemma (Weighted top-monomial bound).** 
Let $K$ be a field, let $N \ge 1$ be an integer, let $a_1(n), \dots, a_N(n) \in K[n]$ be pairwise distinct polynomials with $a_j(0) = 0$, and let $Q_1(y), \dots, Q_N(y) \in K[y] \setminus \{0\}$ have maximum degree $M = \max_{1 \le j \le N} \deg Q_j \in \Z_{\ge 0}$, where $\charK(K) = 0$ or $\charK(K) > M$. Set
\begin{align*}
  S(y, n) &= \sum_{j=1}^N Q_j\bigl(y + a_j(n)\bigr) \in K[y, n], \\
  \Delta &= \max\bigl(\{0\} \cup \{ \deg_n a_j : 1 \le j \le N,\; a_j \neq 0 \}\bigr).
\end{align*}
Then:

  
- If $S(y, n) = 0$, then $M \le N - 2$.
  
- If $S(y, n) \neq 0$, then for every integer $\lambda > \Delta$, every monomial $n^a y^k$ appearing in $S(y, n)$ with $\wt_\lambda(n^a y^k) = \wt_\lambda(S)$ satisfies $k \ge M - N + 1$.

**Proof.** 
We proceed by induction on $\Delta \ge 0$. When $\Delta = 0$, the conditions $a_j(0) = 0$ and $\deg_n a_j \le 0$ force $a_j = 0$ for every $j$. Pairwise distinctness then forces $N = 1$, so $S(y, n) = Q_1(y) \neq 0$, and for every $\lambda > 0$ the unique $\wt_\lambda$-maximal monomial of $Q_1(y)$ has $y$-exponent $k = M = M - N + 1$.

Assume now that $\Delta \ge 1$ and that the lemma holds for all smaller values of $\Delta$. Partition $\{1, \dots, N\} = C_1 \sqcup \dots \sqcup C_r$ ($r \ge 1$) into nonempty clusters according to the pairwise distinct leading coefficients $\alpha_u = [n^\Delta] a_j(n) \in K$ ($j \in C_u$). For each $u$ and $j \in C_u$, set $a_j^{(u)}(n) = a_j(n) - \alpha_u n^\Delta$, so that $\deg_n a_j^{(u)} \le \Delta - 1$ and $a_j^{(u)}(0) = 0$. Writing $M_u = \max_{j \in C_u} \deg Q_j \le M$ and $S_u(y, n) = \sum_{j \in C_u} Q_j(y + a_j^{(u)}(n))$, we have
\[
  S(y, n) = \sum_{u=1}^r S_u\bigl(y + \alpha_u n^\Delta, n\bigr),
\]
and the induction hypothesis applies to every cluster $C_u$.

Fix an index $u_0$ attaining $M_{u_0} = M$, and let $U_{\mathrm{nz}} = \{ u : S_u \neq 0 \}$. If $U_{\mathrm{nz}} = \emptyset$, then $S = 0$ and part~(a) of the induction hypothesis on $C_{u_0}$ gives $M = M_{u_0} \le |C_{u_0}| - 2 \le N - 2$. Suppose henceforth that $U_{\mathrm{nz}} \neq \emptyset$. For each $u \in U_{\mathrm{nz}}$, set $W_u = \wt_\Delta(S_u) \in \Z_{\ge 0}$. Because $\Delta > \Delta - 1$, part~(b) of the induction hypothesis on $C_u$ at weight $\lambda = \Delta$ shows that every $\wt_\Delta$-maximal monomial $n^a y^k$ of $S_u$ has $k \ge M_u - |C_u| + 1$; since $a \ge 0$, this implies $W_u = a + k \Delta \ge (M_u - |C_u| + 1) \Delta$. On the other hand, $\wt_\Delta(y + a_j^{(u)}(n)) = \Delta$ yields $W_u \le M_u \Delta$.

Let $W_* = \max_{u \in U_{\mathrm{nz}}} W_u$, let $U_* = \{ u \in U_{\mathrm{nz}} : W_u = W_* \} \neq \emptyset$, and set $q = \lfloor W_* / \Delta \rfloor \in \Z_{\ge 0}$. For each $u \in U_*$, the bound $W_* = W_u \le M_u \Delta$ gives $q \le M_u \le M$, and a $\wt_\Delta$-maximal monomial $n^a y^k$ of $S_u$ has $a = W_* - k \Delta \ge 0$ precisely when $k \le q$. Therefore, the top-slice polynomial
\[
  R_u(T) = \sum_{k=0}^q \bigl([n^{W_* - k \Delta} y^k] S_u(y, n)\bigr)\, T^k \in K[T] \setminus \{0\}
\]
satisfies $\deg R_u \le q$ and $p_u = \min \{ k : [T^k] R_u \neq 0 \} \ge M_u - |C_u| + 1$. Because $\wt_\Delta(y + \alpha_u n^\Delta) = \Delta$, substituting $y \mapsto y + \alpha_u n^\Delta$ acts on the weight-$W_*$ slice by shifting $T \mapsto T + \alpha_u$, yielding
\begin{equation}
  S(y, n) = \sum_{b=0}^q \bigl([T^b] R_{\mathrm{top}}(T)\bigr)\, n^{W_* - b \Delta} y^b + E(y, n),
  \qquad R_{\mathrm{top}}(T) = \sum_{u \in U_*} R_u(T + \alpha_u),
\end{equation}
with $\wt_\Delta(E) \le W_* - 1$.

We next bound the total Hermite--Hasse weight $\sum_{u \in U_*} (q - p_u + 1)$. Using $p_u \ge M_u - |C_u| + 1$ and $M_u - q \ge 0$ on $U_*$, we obtain
\[
  \sum_{u \in U_*} (q - p_u + 1) \le \sum_{u \in U_*} \bigl(|C_u| - (M_u - q)\bigr) \le N - (M - q).
\]
To justify the second inequality, observe that if $u_0 \in U_*$ then the single summand $u = u_0$ already contributes $-(M - q)$ while the remaining terms satisfy $M_u - q \ge 0$. If instead $u_0 \notin U_*$, then omitting $C_{u_0}$ from $\sum_{u=1}^r |C_u| = N$ subtracts $|C_{u_0}|$, and we claim that $|C_{u_0}| \ge M - q + 1$: indeed, if $S_{u_0} = 0$ then part~(a) of the induction hypothesis gives $|C_{u_0}| \ge M + 2 \ge M - q + 1$, whereas if $S_{u_0} \neq 0$ then $W_* \ge W_{u_0} + 1 \ge (M - |C_{u_0}| + 1) \Delta + 1$, whence $q = \lfloor W_* / \Delta \rfloor \ge M - |C_{u_0}| + 1$.

Since $\charK(K) = 0$ or $\charK(K) > M \ge q$, bound~(eq:hermite-hasse) of Lemma~(lem:hermite-hasse) applies to $R_{\mathrm{top}}$ in~(eq:top-slice) and yields
\[
  k_0 = \deg^*(R_{\mathrm{top}}) \ge q + 1 - \bigl(N - (M - q)\bigr) = M - N + 1.
\]
If $S = 0$, then $R_{\mathrm{top}} = 0$, so $k_0 = -1$ and therefore $M \le N - 2$, establishing~(a). Assume now that $S \neq 0$ and fix an integer $\lambda > \Delta$. If $k_0 = -1$, then $M - N + 1 \le -1 < 0 \le k$ holds automatically for every monomial $n^a y^k$ of $S$. If $k_0 \ge 0$, then $[n^{W_* - k_0 \Delta} y^{k_0}] S = [T^{k_0}] R_{\mathrm{top}} \neq 0$, so $\wt_\lambda(S) \ge W_* + k_0 (\lambda - \Delta)$. By contrast, every nonzero monomial $n^a y^k$ of $S$ has $a + k \Delta \le W_*$, so whenever $k < k_0$ we have
\[
  a + k \lambda = (a + k \Delta) + k(\lambda - \Delta) \le W_* + k(\lambda - \Delta) < W_* + k_0(\lambda - \Delta) \le \wt_\lambda(S).
\]
Hence every $\wt_\lambda$-maximal monomial of $S$ satisfies $k \ge k_0 \ge M - N + 1$, proving~(b).

We now assemble Theorem~(thm:main) and Corollary~(cor:main).

**Proof (Proof of Theorem~(thm:main)).** 
Because each $c_j$ lies in $K^\times$, the map $\widetilde{Q}_j(t) = Q_j(c_j t)$ is a degree-preserving $K$-linear bijection on $K[t]^N$ satisfying $Q_j(c_j b + a_j) = \widetilde{Q}_j(b + \tilde{a}_j)$. Expanding
\[
  F(m, \mathbf{x}) = \sum_{j=1}^N \widetilde{Q}_j\bigl(m + \tilde{a}_j(\mathbf{x})\bigr) = \sum_{k \ge 0} f_k(\mathbf{x}) m^k \in K[m, \mathbf{x}]
\]
shows that every coefficient $f_k(\mathbf{x})$ belongs to $K[\tilde{a}_1, \dots, \tilde{a}_N] \subseteq K(\tilde{a}_1, \dots, \tilde{a}_N)$. By hypothesis~(H2), $b(\mathbf{x})$ is transcendental over $K(\tilde{a}_1, \dots, \tilde{a}_N)$, so $F(b(\mathbf{x}), \mathbf{x}) = \sum_{k \ge 0} f_k(\mathbf{x}) b(\mathbf{x})^k = 0$ in $K[\mathbf{x}]$ holds if and only if every $f_k(\mathbf{x})$ vanishes, that is, $F(m, \mathbf{x}) = 0$ in $K[m, \mathbf{x}]$. This establishes the relation-space isomorphism and reduces both parts of the theorem to the identity $F(m, \mathbf{x}) = 0$.

For part~(a), we reduce to a univariate shift family over the rational function field $L = K(u_1, \dots, u_s)$, which has $\charK(L) = \charK(K)$. Define $g_j(n) = \tilde{a}_j(u_1 n, \dots, u_s n) \in L[n]$. By hypothesis~(H1), each difference $\tilde{a}_i - \tilde{a}_j$ ($i < j$) possesses a nonzero homogeneous component $H_{e_0}(\mathbf{x})$ of some degree $e_0 \ge 1$, so $[n^{e_0}](g_i - g_j) = H_{e_0}(u_1, \dots, u_s) \in L^\times$ and hence $\deg_n(g_i - g_j) \ge 1$.

Now restrict to the support $I^+ = \{ j : \widetilde{Q}_j \neq 0 \} \neq \emptyset$. For each $j \in I^+$, set $\gamma_j = g_j(0) \in L$, $\hat{a}_j(n) = g_j(n) - \gamma_j \in L[n]$, and $\widehat{Q}_j(y) = \widetilde{Q}_j(y + \gamma_j) \in L[y] \setminus \{0\}$. Then $\{\hat{a}_j\}_{j \in I^+}$ are pairwise distinct with $\hat{a}_j(0) = 0$, satisfy $\max_{j \in I^+} \deg \widehat{Q}_j = D$, and obey $\sum_{j \in I^+} \widehat{Q}_j(m + \hat{a}_j(n)) = 0$ in $L[m, n]$. Lemma~(lem:weighted)\,(a) immediately gives $D \le |I^+| - 2 \le N - 2$.

For part~(b), assume $D \ge 1$ and fix an integer $1 \le u \le D$. Applying the Hasse derivative $D_m^{(u - 1)}$ in $K[\mathbf{x}][m]$ to $\sum_{j=1}^N \widetilde{Q}_j(m + \tilde{a}_j(\mathbf{x})) = 0$ yields
\[
  \sum_{j=1}^N \bigl(D_t^{(u - 1)} \widetilde{Q}_j\bigr)\bigl(m + \tilde{a}_j(\mathbf{x})\bigr) = 0.
\]
Set $J_u = \{ j \in \{1, \dots, N\} : \deg \widetilde{Q}_j \ge u \}$ and pick an index $j_* \in J_u$ with $\deg \widetilde{Q}_{j_*} = D$. Because $\charK(K) = 0$ or $\charK(K) > D$, every binomial coefficient $\binom{\deg \widetilde{Q}_j}{u - 1}$ ($j \in J_u$) lies in $K^\times$, so $\deg(D_t^{(u - 1)} \widetilde{Q}_j) = \deg \widetilde{Q}_j - u + 1 \ge 1$ on $J_u$ (attaining $D - u + 1 \ge 1$ at $j_*$), while $D_t^{(u - 1)} \widetilde{Q}_j = c'_j \in K$ is constant for $j \notin J_u$.

Absorbing the constant $\sum_{j \notin J_u} c'_j$ into $(D_t^{(u - 1)} \widetilde{Q}_{j_*})(t)$ produces a nonzero relation supported on $J_u$ of maximum degree $D - u + 1 \le D$. Applying part~(a) to this relation (whose support is $J_u$) gives $D - u + 1 \le |J_u| - 2$, that is, $|J_u| \ge D - u + 3$. Evaluating at $u = D$ gives $d_{(1)} = d_{(2)} = d_{(3)} = D$, evaluating at $u = D - k + 3$ ($3 \le k \le D + 2$) gives $d_{(k)} \ge D - k + 3$ and $N \ge |J_1| \ge D + 2$, and summing over $1 \le u \le D$ yields
\[
  \sum_{j=1}^N \max(0, \deg Q_j) = \sum_{u=1}^D |J_u| \ge \sum_{u=1}^D (D - u + 3) = \frac{D(D + 5)}{2}. \qedhere
\]

**Proof (Proof of Corollary~(cor:main)).** 
For part~(b), working over the field $L' = K(\mathbf{n})$, the hypothesis $b \in K[\mathbf{m}, \mathbf{n}] \setminus K[\mathbf{n}]$ implies that $\deg_{\mathbf{m}}(b) \ge 1$. Hence the powers $1, b, b^2, \dots$ have strictly increasing $\mathbf{m}$-degrees over $L'$, so $b$ is transcendental over $L' \supseteq K(\tilde{a}_1, \dots, \tilde{a}_N)$, and Theorem~(thm:main) applies verbatim. Part~(a) is the specialization $q = 1$, $b(m) = m$, $c_j = 1$, $N = \ell + 1$, and $a_0 = 0$ (passing to $K = \Q$ when $a_j \in \Z[t]$).

For part~(c), embed $K$ into $L = K(u_1, \dots, u_r)$ and make the substitution $\mathbf{x} = \mathbf{u} m + \mathbf{n} \in L[m, n_1, \dots, n_r]^r$. Then $P_j(\mathbf{u} m + \mathbf{n}) = c_j m + a_j(\mathbf{n})$, where $c_j = \mathbf{v}_j \cdot \mathbf{u} \in L^\times$ (since $\mathbf{v}_j \neq \mathbf{0}$) and $a_j(\mathbf{n}) = \mathbf{v}_j \cdot \mathbf{n} + \gamma_j \in L[\mathbf{n}]$. For every pair $i < j$, $K$-linear independence of $\mathbf{v}_i$ and $\mathbf{v}_j$ ensures that $(\mathbf{v}_j \cdot \mathbf{u}) \mathbf{v}_i - (\mathbf{v}_i \cdot \mathbf{u}) \mathbf{v}_j$ is nonzero in $K[\mathbf{u}]^r$, so $a_i/c_i - a_j/c_j \notin L$. Applying part~(b) over $L$ completes the proof.

## Graded span monotonicity, affine-pencil rigidity, and Weyl systems

Theorem~(thm:main) settles the vanishing threshold $k \ge N - 1$ for algebraic relations, but working with characteristic factors and Weyl-polynomial spaces requires controlling the full graded filtration of relations of degree at most $k$ for every $k \ge 0$. For a finite subset $A$ of a commutative $K$-algebra $R$, consider the filtered spans $\widetilde{V}_t(A) = \Span_K\{(m + a)^s : a \in A,\; 0 \le s \le t\} \subseteq R[m]$ (with $\widetilde{V}_{-1}(A) = \{0\}$). A natural way to lower-bound the $k$-th graded quotient $\widetilde{V}_k(A)/\widetilde{V}_{k-1}(A)$ is to pass to a subset $S \subseteq A$ of size $\min(|A|, k + 1)$, on which Theorem~(thm:main) already precludes all degree-$k$ relations, and then restore the remaining elements of $A \setminus S$ one by one. Because enlarging a filtered subspace also enlarges the denominator $\widetilde{V}_{k-1}(A)$, the graded quotient dimension $\dim_K(\widetilde{V}_k(A) / \widetilde{V}_{k-1}(A))$ can ordinarily decrease when a new shift is adjoined (as indeed occurs at $\charK(K) = k$ in Proposition~(prop:sharpness)\,(a)(ii)). Remarkably, over *any* commutative $K$-algebra with $\charK(K) = 0$ or $\charK(K) > k$, the formal derivative $\partial_m$ identifies each graded quotient dimension with the constant slice $\widetilde{V}_k(A) \cap R$, forcing the graded dimension to increase by $0$ or $1$.

**Lemma (Universal $\{0, 1\}$-step monotonicity of graded span dimension).** 
Let $K$ be a field, let $R$ be a commutative $K$-algebra, and let $k \ge 0$ be an integer with $\charK(K) = 0$ or $\charK(K) > k$. For any finite subset $A \subseteq R$, set $\widetilde{V}_{-1}(A) = \{0\}$ and
\[
  \widetilde{V}_t(A) = \Span_K \bigl\{ (m + a)^s : a \in A,\; 0 \le s \le t \bigr\} \subseteq R[m] \qquad (t \ge 0).
\]
Then for every finite subset $A \subseteq R$ and every $b \in R$,
\begin{equation}
  0 \le \dim_K \frac{\widetilde{V}_k(A \cup \{b\})}{\widetilde{V}_{k-1}(A \cup \{b\})} - \dim_K \frac{\widetilde{V}_k(A)}{\widetilde{V}_{k-1}(A)} \le 1.
\end{equation}
In particular, $\dim_K(\widetilde{V}_k(A)/\widetilde{V}_{k-1}(A)) \le \dim_K(\widetilde{V}_k(B)/\widetilde{V}_{k-1}(B))$ whenever $A \subseteq B \subseteq R$ are finite.

**Proof.** 
We first establish the constant-slice identity $\dim_K(\widetilde{V}_k(A)/\widetilde{V}_{k-1}(A)) = \dim_K(\widetilde{V}_k(A) \cap R)$ for every finite $A \subseteq R$. When $k = 0$, this is immediate from $\widetilde{V}_0(A) \subseteq R$ and $\widetilde{V}_{-1}(A) = \{0\}$. When $k \ge 1$, every integer $1 \le s \le k$ lies in $K^\times$, so the formal derivative $\partial_m(\sum r_i m^i) = \sum_{i \ge 1} i r_i m^{i - 1}$ on $R[m]$ maps $\widetilde{V}_k(A)$ surjectively onto $\widetilde{V}_{k-1}(A)$ via $(m + a)^{s-1} = \partial_m(s^{-1}(m + a)^s)$ with kernel $\widetilde{V}_k(A) \cap R$; rank-nullity therefore gives $\dim_K(\widetilde{V}_k(A)/\widetilde{V}_{k-1}(A)) = \dim_K(\widetilde{V}_k(A) \cap R)$.

Applying this identity to $A$ and $A \cup \{b\}$, the lower bound $0$ in~(eq:monotonicity) follows immediately from $\widetilde{V}_k(A) \cap R \subseteq \widetilde{V}_k(A \cup \{b\}) \cap R$. For the upper bound~$1$, the decomposition $\widetilde{V}_k(A \cup \{b\}) = \widetilde{V}_k(A) + \widetilde{V}_{k-1}(A \cup \{b\}) + K \cdot (m + b)^k$ and the inclusion $\widetilde{V}_{k-1}(A) \subseteq \widetilde{V}_k(A) \cap \widetilde{V}_{k-1}(A \cup \{b\})$ yield
\[
  \dim_K \frac{\widetilde{V}_k(A \cup \{b\})}{\widetilde{V}_{k-1}(A \cup \{b\})}
  \le \dim_K \frac{\widetilde{V}_k(A)}{\widetilde{V}_k(A) \cap \widetilde{V}_{k-1}(A \cup \{b\})} + 1
  \le \dim_K \frac{\widetilde{V}_k(A)}{\widetilde{V}_{k-1}(A)} + 1. \qedhere
\]

Combining Lemma~(lem:monotonicity) with Theorem~(thm:main) yields sharp bounds on every graded layer of the relation space and characterizes equality completely.

**Theorem (Sharp graded Hilbert function, relation dimension, and affine-pencil rigidity).** 
Let $K$ be a field, let $s \ge 1$, $N \ge 1$, and $k \ge 0$ satisfy $\charK(K) = 0$ or $\charK(K) > k$, and let $P_j(\mathbf{x}) = c_j b(\mathbf{x}) + a_j(\mathbf{x}) \in K[x_1, \dots, x_s]$ ($c_j \in K^\times$) satisfy hypotheses~\textup{(H1)--(H2)} of Theorem~(thm:main) when $N \ge 2$ (or $P_1(\mathbf{x}) \notin K$ when $N = 1$). Set $V^*_{\le -1} = \{0\}$,
\[
  V^*_{\le t} = \Bigl\{ (Q_1, \dots, Q_N) \in \bigl(K[y]_{\le t}\bigr)^N : \sum_{j=1}^N Q_j\bigl(P_j(\mathbf{x})\bigr) = 0 \Bigr\} \qquad (t \ge 0),
\]
$\cC = V^*_{\le 0}$, $r_t = \dim_K(V^*_{\le t} / V^*_{\le t-1})$, and $\widetilde{V}_t = \Span_K \{ P_j(\mathbf{x})^u : 1 \le j \le N,\; 0 \le u \le t \}$ (with $\widetilde{V}_{-1} = \{0\}$). Then:

  
- $\dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \ge \min(N, k + 1)$ and $r_k = N - \dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \le \max(0, N - 1 - k)$.
  
- We have $\dim_K \widetilde{V}_k \ge 1 + \sum_{t=1}^k \min(N, t + 1)$ and
  \begin{equation}
    \dim_K(V^*_{\le k} / \cC) \le \sum_{t=1}^k \max(0, N - 1 - t) \le \binom{N - 1}{2}.
  \end{equation}
  In particular, when $\charK(K) = 0$, the full relation space $V^* = \bigcup_{t \ge 0} V^*_{\le t} = V^*_{\le \max(0, N - 2)}$ satisfies $\dim_K(V^* / \cC) \le \binom{N - 1}{2}$ and $\dim_K V^* \le \binom{N}{2}$. Parts~\textup{(a)} and~\textup{(b)} also hold for pairwise non-parallel affine-linear forms $P_j(\mathbf{x}) = \mathbf{v}_j \cdot \mathbf{x} + \gamma_j$ in $r \ge 2$ variables.
  
- Every $k$-dependent inequality in~\textup{(a)} and~\textup{(b)} holds with simultaneous equality whenever the normalized shifts $\tilde{a}_j(\mathbf{x}) = a_j(\mathbf{x})/c_j$ form a *one-dimensional affine pencil*
  \[
    \tilde{a}_j(\mathbf{x}) = a_0(\mathbf{x}) + \alpha_j P(\mathbf{x}) + \beta_j \qquad (1 \le j \le N),
  \]
  where $a_0, P \in K[\mathbf{x}]$ with $P \notin K$, $\alpha_1, \dots, \alpha_N \in K$ are pairwise distinct, and $\beta_1, \dots, \beta_N \in K$ (giving equality in $\dim_K(V^*_{\le k} / \cC) \le \binom{N - 1}{2}$ for $k \ge N - 2$, and in the full-space bounds when $\charK(K) = 0$). Conversely, when $N \ge 3$ and $\charK(K) = 0$ or $\charK(K) > N - 2$, equality $\dim_K(V^*_{\le N - 2} / \cC) = \binom{N - 1}{2}$ (equivalently, $r_1 = N - 2$) holds if and only if $(\tilde{a}_1, \dots, \tilde{a}_N)$ is such a one-dimensional affine pencil.

**Proof.** 
When $N = 1$ and $P_1(\mathbf{x}) \notin K$, the powers $1, P_1(\mathbf{x}), \dots, P_1(\mathbf{x})^t$ have strictly increasing total degrees in $K[\mathbf{x}]$ and are therefore $K$-linearly independent; hence $\dim_K(\widetilde{V}_t / \widetilde{V}_{t-1}) = 1 = \min(1, t + 1)$, $V^*_{\le t} = \{0\}$, and $r_t = 0$ for every $t \ge 0$, verifying parts~(a)--(c) immediately.

Assume now that $N \ge 2$. By the degree-preserving relation-space isomorphism $\widetilde{Q}_j(t) = Q_j(c_j t)$ of Theorem~(thm:main) (together with rank-nullity $\dim_K V^*_{\le t} + \dim_K \widetilde{V}_t = N(t + 1)$, which gives $r_t + \dim_K(\widetilde{V}_t / \widetilde{V}_{t-1}) = N$), we may replace $P_j(\mathbf{x})$ by $m + \tilde{a}_j(\mathbf{x})$ inside $R[m]$, where $R = K[x_1, \dots, x_s]$ and $A = \{ \tilde{a}_1, \dots, \tilde{a}_N \}$. For pairwise non-parallel affine-linear forms in $r \ge 2$ variables, the injective substitution $\mathbf{x} \mapsto \mathbf{u} m + \mathbf{n}$ from the proof of Corollary~(cor:main)\,(c) preserves $V^*_{\le t}$ and $\widetilde{V}_t$ over $L = K(\mathbf{u})$, so parts~(a) and~(b) transfer verbatim.

For part~(a), choose a subset $S \subseteq A$ of cardinality $q = \min(N, k + 1) \ge 1$. If $q = 1$, then $\dim_K(\widetilde{V}_k(S)/\widetilde{V}_{k-1}(S)) = 1 = q$. If $q \ge 2$ (so $k \ge 1$), then Theorem~(thm:main)\,(a) applied to $S$ shows that no nonzero relation supported on $S$ has degree $k > q - 2$, whence $r_k(S) = 0$ and $\dim_K(\widetilde{V}_k(S)/\widetilde{V}_{k-1}(S)) = q$. Iterating~(eq:monotonicity) of Lemma~(lem:monotonicity) from $S$ to $A$ in $R$ gives $\dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \ge q = \min(N, k + 1)$ and therefore $r_k = N - \dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \le \max(0, N - 1 - k)$.

Part~(b) follows by summing part~(a) over $0 \le t \le k$, using $\dim_K \widetilde{V}_0 = 1$, $\dim_K \cC = N - 1$, and (when $\charK(K) = 0$) the vanishing $r_t = 0$ for all $t \ge \max(1, N - 1)$.

For part~(c), suppose first that $\tilde{a}_j = a_0 + \alpha_j P + \beta_j$ is a one-dimensional affine pencil. Shifting $m \mapsto m - a_0(\mathbf{x})$ and $\widetilde{Q}_j(t) \mapsto \widetilde{Q}_j(t - \beta_j)$ reduces to $\tilde{a}_j = \alpha_j P$. Because $P \notin K$, the substitution $u \mapsto P(\mathbf{x})$ embeds $K[m, u] \hookrightarrow K[m, \mathbf{x}]$. For each $0 \le t \le k$, the polynomials
\[
  (m + \alpha_j u)^t = \sum_{i=0}^t \binom{t}{i} \alpha_j^i u^i m^{t - i} \qquad (1 \le j \le N)
\]
have Vandermonde coefficient matrix scaled by $\tbinom{t}{i} \in K^\times$, so their span modulo $\widetilde{V}_{t-1}$ has dimension $\min(N, t + 1)$. This yields simultaneous equality in every $k$-dependent bound of parts~(a) and~(b), and hence equality in $\dim_K(V^*_{\le k} / \cC) \le \tbinom{N - 1}{2}$ for $k \ge N - 2$ as well as in the full-space bounds when $\charK(K) = 0$.

Conversely, assume $N \ge 3$, $\charK(K) = 0$ or $\charK(K) > N - 2$, and equality holds in~(eq:hilbert-bound) at $k = N - 2$, so $\dim_K(V^*_{\le N - 2}/\cC) = \binom{N - 1}{2}$. Because $r_t \le N - 1 - t$ for all $1 \le t \le N - 2$, equality in the sum forces $r_1 = N - 2$, and hence $\dim_K(\widetilde{V}_1 / \widetilde{V}_0) = 2$. Writing
\[
  \widetilde{V}_1 / \widetilde{V}_0 = K \cdot (m + \tilde{a}_1) \oplus \Span_K \bigl\{ \tilde{a}_j - \tilde{a}_1 \bmod K : 2 \le j \le N \bigr\},
\]
we see that the second summand is one-dimensional and spanned by $P = \tilde{a}_2 - \tilde{a}_1 \notin K$. Thus every $\tilde{a}_j$ takes the form $\tilde{a}_1 + \alpha_j P + \beta_j$ with $\alpha_j, \beta_j \in K$, and hypothesis~(H1) ensures that $\alpha_1, \dots, \alpha_N$ are pairwise distinct.

We now record the dynamical consequences of Theorem~(thm:main) and Theorem~(thm:hilbert) on Weyl systems. For a tuple $\vec{a} = (a_1, \dots, a_\ell)$ of essentially distinct polynomials in $\Z[n_1, \dots, n_r]$ (with $a_0 = 0$) and a position $0 \le i \le \ell$, the *position-wise Weyl complexity* $\cW_i(\vec{a})$ (Kuca~\cite[Definition~1.6]{Kuc23}) is the smallest $k \ge 0$ such that the $k$-step nilfactor $\cZ_k(T)$ is characteristic at position $i$ across all connected Weyl systems $(X, \mu, T)$ (for weak averages, and for $L^2$ averages when $1 \le i \le \ell$), with global Weyl complexity $\cW(\vec{a}) = \max_{0 \le i \le \ell} \cW_i(\vec{a})$.

In the notation of Bergelson--Leibman--Lesigne~\cite{BLL07} and Hern\'andez~\cite{Her25}, the global Weyl complexity $W(P)$ of a univariate family $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ ($p_j(0) = 0$) is shifted by~$1$, satisfying $W(P) = \cW(\vec{a}) + 1$, and is governed by the $k \ell \times k$ block lower-triangular polynomial matrix $\Lambda_k(P)$~\cite[Section~4]{BLL07}, \cite[Definition~3.3]{Her25} whose $(s, r)$-block ($1 \le r \le s \le k$) is the column $\bigl(\tbinom{p_1(n)}{s - r + 1}, \dots, \tbinom{p_\ell(n)}{s - r + 1}\bigr)^T$ and whose $(s, r)$-block is~$0$ for $s < r$. As we verify in Corollary~(cor:weyl)\,(b), the Chu--Vandermonde expansion identifies $\Rspan(\Lambda_k(P))^\perp$ directly with $V^*_{\le k} / \cC$, transferring Theorem~(thm:hilbert) to the $k$-Weyl polynomial spaces $\ws_k(P)$ and Weyl recurrence.

**Corollary (Multivariate Weyl complexity, Weyl-polynomial growth, and $\ell$-step stabilization).** 
\leavevmode

  
- Let $r, \ell \ge 1$ and let $a_1, \dots, a_\ell \in \Z[n_1, \dots, n_r]$ be essentially distinct (with $a_0 = 0$; we do not require $a_j(\mathbf{0}) = 0$). Define the position-wise algebraic complexity
  \[
    \cA_i(\vec{a}) = \max \Bigl( \{0\} \cup \Bigl\{ \deg Q_i : (Q_0, \dots, Q_\ell) \in \Q[t]^{\ell + 1},\; \sum_{j=0}^\ell Q_j\bigl(m + a_j(\mathbf{n})\bigr) = 0 \Bigr\} \Bigr).
  \]
  Then $\cW_i(\vec{a}) = \cA_i(\vec{a}) \le \ell - 1$ for every $0 \le i \le \ell$ across all connected Weyl systems (for weak F\o lner-box averages, and also for $L^2$ averages when $1 \le i \le \ell$). Moreover, whenever $\cA(\vec{a}) = \max_i \cA_i(\vec{a}) \ge 1$, this maximum is attained at least three times in $\{0, \dots, \ell\}$.
  
- Let $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ ($\ell \ge 1$) be essentially distinct with $p_j(0) = 0$, let $\Lambda_k(P)$ and $\ws_k(P) \subseteq \R[n]$ denote the polynomial matrix and $k$-Weyl polynomial space of Bergelson--Leibman--Lesigne~\cite[Section~4]{BLL07} and Hern\'andez~\cite[Definitions~3.3 and~3.6]{Her25}, with $\Rspan(\Lambda_k(P)) = \Span_{\R} \{ \Lambda_k(P)(n)\mathbf{u} : n \in \R,\; \mathbf{u} \in \R^k \} \subseteq \R^{k\ell}$, and let $V^*_{\le k}$, $\cC$, and $r_k$ be formed as in Theorem~(thm:hilbert) over $K = \R$ for the $(\ell + 1)$-tuple $(m, m + p_1(n), \dots, m + p_\ell(n))$ (so $N = \ell + 1$). Then $\Rspan(\Lambda_k(P))^\perp \cong V^*_{\le k} / \cC$ for every $k \ge 1$, whence
  \[
    \begin{aligned}
      \dim_{\R} \ws_k(P) &= \dim_{\R} \Rspan(\Lambda_k(P)) - \dim_{\R} \Rspan(\Lambda_{k-1}(P)) \\
      &= \ell - r_k \ge \min(\ell, k).
    \end{aligned}
  \]
  In particular, $W(P) \le \ell$ (confirming the conjecture of Bergelson, Leibman, and Lesigne~\cite{BLL07} recalled by Hern\'andez~\cite[Section~3]{Her25}, equivalent to $\cW(\vec{a}) \le \ell - 1$ also proved by Gupta~\cite{Gup26}), and $\ws_k(P) = \ws_\ell(P)$ has dimension $\ell$ for all $k \ge \ell$.
  
- For every $\ell \ge 1$ and every essentially distinct $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ with $p_j(0) = 0$, a subset $R \subseteq \N$ is a set of $P$-measurable (equivalently, $P$-topological) recurrence for all Weyl systems if and only if it is a set of $P$-recurrence for $\ell$-step Weyl systems.

**Proof.** 
For part~(a), Theorem~(thm:main)\,(a)--(b) gives $\cA_i(\vec{a}) \le \ell - 1$ and ensures that at least three positions attain $\cA(\vec{a})$ whenever $\cA(\vec{a}) \ge 1$. To prove $\cW_i(\vec{a}) \le \cA_i(\vec{a})$ on an arbitrary connected Weyl system $(\T^D, \mu, T)$ ($T x = (I + N) x + b$, $N^d = 0$), apply Hern\'andez's factorization lemma~\cite[Lemma~2.6]{Her25} to obtain an ergodic measure-preserving factor map $\psi(y) = B y + a : ((\T^d)^s, S) \to (\T^D, T)$ from a product of $s$ standard Weyl systems
\[
  S_{\beta_u}(x_1, \dots, x_d) = (x_1 + \beta_u,\; x_2 + x_1,\; \dots,\; x_d + x_{d-1})
\]
with $1, \beta_1, \dots, \beta_s$ linearly independent over $\Q$ and $B\bigl((\{0\}^{\min(k, d)} \times \T^{\max(0, d - k)})^s\bigr) = \im_{\T^D}(N^k)$, which intertwines conditional expectations onto $\cZ_k$.

By Fej\'er approximation, it suffices to test product characters $f_j = \bigotimes_{u=1}^s e(v^{j, u} \cdot x^{(u)})$ ($v^{j, u} \in \Z^d$, $0 \le j \le \ell$). For every $1 \le j \le \ell$ and $1 \le u \le s$, define $Q_{j, u}(t) = \sum_{q=1}^d v_q^{j, u} \tbinom{t}{q}$; then $f_i \perp L^2(\cZ_k(S))$ means that $\deg Q_{i, u_*} > k$ for some $u_* \in \{1, \dots, s\}$ (for $i = 0$ in the weak setting, likewise $v_q^{0, u_*} \neq 0$ for some $q > k$). Using $(S_{\beta_u}^a x)_q = \sum_{p=1}^q \tbinom{a}{q - p} x_p + \tbinom{a}{q} \beta_u$, the phase of $\prod_{j=1}^\ell S^{a_j(\mathbf{n})} f_j$ has spatial frequency polynomials
\[
  w_p^{(u)}(\mathbf{n}) = \sum_{j=1}^\ell \sum_{q=p}^d v_q^{j, u} \binom{a_j(\mathbf{n})}{q - p}
\]
and rotation phase $\sum_{u=1}^s \beta_u \Psi_0^{(u)}(\mathbf{n})$, where $\Psi_0^{(u)}(\mathbf{n}) = \sum_{j=1}^\ell Q_{j, u}(a_j(\mathbf{n}))$.

On F\o lner boxes $I_M \subset \Z^r$, Parseval's identity and Schwartz--Zippel kill the $L^2$ average unless every $w_p^{(u)}(\mathbf{n})$ is constant, and kill the weak integral against $f_0$ unless every $w_p^{(u)}(\mathbf{n}) + v_p^{0, u}$ vanishes identically. In either case, multivariate Weyl equidistribution kills the remaining phase unless every $\Psi_0^{(u)}(\mathbf{n})$ equals a constant $c_u \in \Q$.

Whenever these constancy conditions hold, the Chu--Vandermonde identity $\tbinom{m + a}{q} = \sum_{p=0}^q \tbinom{m}{p} \tbinom{a}{q - p}$ yields
\[
  Q_{0, u_*}(m) + \sum_{j=1}^\ell Q_{j, u_*}\bigl(m + a_j(\mathbf{n})\bigr) = 0,
  \qquad Q_{0, u_*}(t) = -c_{u_*} - \sum_{p=1}^d w_p^{(u_*)} \binom{t}{p}
\]
(where $-w_p^{(u_*)} = v_p^{0, u_*}$ in the weak setting) with $\deg Q_{i, u_*} > k$, which is impossible for $k \ge \cA_i(\vec{a})$.

For the converse inequality $\cW_i(\vec{a}) \ge \cA_i(\vec{a})$, assume $\cA_i(\vec{a}) \ge 1$ and take a relation of degree $d$ attaining $\deg Q_i = \cA_i(\vec{a})$. Scaling to clear denominators in the binomial-basis expansion $Q_j(t) = c_j + \sum_{q=1}^d v_q^j \tbinom{t}{q}$ produces integer frequency vectors $v^0, \dots, v^\ell \in \Z^d$ and a constant $c = -\sum_{j=0}^\ell c_j$. On a standard Weyl system $(\T^d, S_\beta)$ ($\beta \in \R \setminus \Q$), the characters $f_j(x) = e(v^j \cdot x)$ satisfy $f_i \perp L^2(\cZ_{\cA_i - 1})$ and
\[
  \int f_0 \prod_{j=1}^\ell S_\beta^{a_j(\mathbf{n})} f_j \, d\mu = e(\beta c) \qquad (\mathbf{n} \in \Z^r),
\]
a constant of modulus~$1$ independent of $\mathbf{n}$. Consequently, the F\o lner-box average of this integral has modulus~$1$, and by Cauchy--Schwarz (together with $|f_j| = 1$) the $L^2$ norm of $\frac{1}{|I_M|} \sum_{\mathbf{n} \in I_M} \prod_{j=1}^\ell S_\beta^{a_j(\mathbf{n})} f_j$ equals~$1$.

For parts~(b) and~(c), write $\mathbf{v} = (v_1, \dots, v_k) \in (\R^\ell)^k$ with $v_s = (b_{1, s}, \dots, b_{\ell, s}) \in \R^\ell$, set $b_{j, 0} = 0$, and define $Q_j(t) = \sum_{s=1}^k b_{j, s} \tbinom{t}{s}$ for $1 \le j \le \ell$. Expanding by Chu--Vandermonde gives
\[
  \sum_{j=1}^\ell Q_j\bigl(m + p_j(n)\bigr) = \sum_{i=0}^{k-1} \binom{m}{i} \biggl( \sum_{j=1}^\ell b_{j, i} + \bigl(\mathbf{v}^T \Lambda_k(P)(n)\bigr)_{i + 1} \biggr) + \binom{m}{k} \sum_{j=1}^\ell b_{j, k}.
\]
Hence $\mathbf{v} \in \Rspan(\Lambda_k(P))^\perp$ if and only if $\sum_{j=1}^\ell Q_j(m + p_j(n))$ is independent of $n$, which (since $p_j(0) = 0$) holds if and only if it equals $-Q_0(m)$ for $Q_0(t) = -\sum_{j=1}^\ell Q_j(t)$. Because every coset of $V^*_{\le k} / \cC$ has a unique representative satisfying $Q_1(0) = \dots = Q_\ell(0) = 0$, this produces a linear isomorphism $\Rspan(\Lambda_k(P))^\perp \xrightarrow{\sim} V^*_{\le k} / \cC$ of dimension $\sum_{t=1}^k r_t$. Subtracting dimensions at $k$ and $k - 1$ (via Hern\'andez~\cite[Proposition~3.4 and Definition~3.6]{Her25}) gives
\[
  \dim_{\R} \ws_k(P) = \dim_{\R} \Rspan(\Lambda_k(P)) - \dim_{\R} \Rspan(\Lambda_{k-1}(P)) = \ell - r_k \ge \min(\ell, k)
\]
by Theorem~(thm:hilbert)\,(a) with $N = \ell + 1$. In particular, $r_k = 0$ for all $k \ge \ell$, so $W(P) \le \ell$ and $\ws_k(P) = \ws_\ell(P)$ of dimension $\ell$ for all $k \ge \ell$ by Hern\'andez~\cite[Proposition~3.9]{Her25}. Applying Hern\'andez~\cite[Theorems~A and~B]{Her25} inductively for $s \ge \ell \ge W(P)$ yields part~(c).

## Sharpness of thresholds and non-pivot counterexamples

Every hypothesis in Theorems~(thm:main) and~(thm:hilbert) and Lemma~(lem:monotonicity) is sharp, and leaving the transcendental-pivot class breaks all uniform bounds. In the integer cascade attaining the full degree profile~(eq:degree-profile) of Theorem~(thm:main)\,(b), cancelling the leading remainder $c_{k, k}(n) m^k$ via $(m + c_{k, k}(n))^{k + 1} - m^{k + 1}$ squares $c_{k, k}$ into the $m^{k - 1}$-coefficient, doubling the shift degree at every step.

**Proposition (Sharpness of characteristic, degree-profile, and transcendental-pivot thresholds).** 
\leavevmode

  
- For every prime $p \ge 2$ and field $K$ of characteristic~$p$:
  

    
- At $N = 3$ ($\ell = 2$), the shifts $(a_0, a_1, a_2) = (0, n, n^p)$ satisfy $(-m^p + m) + (m + n)^p - (m + n^p) = 0$ of degree $D = p > 1 = N - 2$.
    
- In $R = \F_p[n]$ at $k = p$, adjoining $b = n^p$ to $A = \{0, n, n^{p^2}\}$ strictly decreases $\dim_{\F_p}(\widetilde{V}_p / \widetilde{V}_{p - 1})$ from $3$ to $2$.
  

  
- For every integer $D \ge 1$, there exist $\ell = D + 1$ essentially distinct polynomials $a_1, \dots, a_{D + 1} \in \Z[n]$ of degrees $(1, 1, 2, 4, \dots, 2^{D - 1})$ and nonzero polynomials $Q_0, \dots, Q_{D + 1} \in \Z[t]$ with
  \[
    (\deg Q_0, \dots, \deg Q_{D + 1}) = (D, D, D, D - 1, D - 2, \dots, 1)
  \]
  (attaining $\sum_{j=0}^{D+1} \deg Q_j = D(D + 5)/2$) such that $Q_0(m) + \sum_{j=1}^{D+1} Q_j(m + a_j(n)) = 0$ in $\Z[m, n]$.
  
- Over $\Z[m, n]$ (and over any field $K$ of characteristic~$0$):
  

    
- At $N = 3$, the pairwise algebraically independent homogeneous forms $P_1 = m$, $P_2 = m + n$, and $P_3 = (m + n)^D - m^D$ satisfy $-P_1^D + P_2^D - P_3 = 0$ of unbounded degree $D \ge 2$.
    
- For linear-in-$m$ forms $P_j(m, n) = c_j(n) m + a_j(n)$ with $n$-dependent slopes, Euler's quartic polynomials
    \begin{align*}
      c_1(n) &= n^7 + n^5 - 2 n^3 + 3 n^2 + n, \\
      c_2(n) &= n^6 - 3 n^5 - 2 n^4 + n^2 + 1, \\
      c_3(n) &= n^7 + n^5 - 2 n^3 - 3 n^2 + n, \\
      c_4(n) &= n^6 + 3 n^5 - 2 n^4 + n^2 + 1
    \end{align*}
    satisfy $(c_1 m)^4 + (c_2 m)^4 - (c_3 m)^4 - (c_4 m)^4 = 0$, giving $N = 4$ and $D = 4 > N - 1 > N - 2$.
  

**Proof.** 
Parts~(a)(i), (c)(i), and~(c)(ii) are direct polynomial identities. For part~(a)(ii), Frobenius linearity in $\F_p[m, n]$ gives $(m + a)^p = m^p + a^p$, so $\widetilde{V}_p(A) = \widetilde{V}_{p - 1}(A) + \Span_{\F_p}\{m^p, n^p, n^{p^3}\}$. Because the $m^0$-monomials of $\widetilde{V}_{p - 1}(A)$ have $n$-exponents in $\{0, \dots, p - 1\} \cup \{s p^2 : 1 \le s \le p - 1\}$, the three monomials $m^p, n^p, n^{p^3}$ are linearly independent modulo $\widetilde{V}_{p - 1}(A)$, giving dimension~$3$. Adjoining $b = n^p$ puts $n^p = (m + n^p) - m \in \widetilde{V}_1(A \cup \{b\}) \subseteq \widetilde{V}_{p - 1}(A \cup \{b\})$ while $(m + n^p)^p = m^p + n^{p^2} \in \widetilde{V}_p(A)$, collapsing the quotient to $\Span_{\F_p}\{m^p, n^{p^3}\}$ of dimension~$2$.

For part~(b), the case $D = 1$ uses $m - 2(m + n) + (m + 2n) = 0$. For $D \ge 2$, we initialize at $k = D - 2$ with $(a_0, a_1, a_2) = (0, n, 2n)$, $(Q_0, Q_1, Q_2) = (t^D, -2t^D, t^D)$, and
\[
  E_{D - 2}(m, n) = m^D - 2(m + n)^D + (m + 2n)^D = \sum_{r=0}^{D - 2} c_{D - 2, r}(n) m^r,
\]
where $c_{D - 2, r}(n) = \binom{D}{r}(2^{D - r} - 2) n^{D - r}$ satisfies $c_{D - 2, r}(0) = 0$, $\delta_{D - 2} = \deg_n c_{D - 2, D - 2} = 2$, and $\deg_n c_{D - 2, r} = D - r < 2^{(D - 2) - r} \delta_{D - 2}$ for $0 \le r < D - 2$.

We now step inductively downward for $k = D - 2, \dots, 0$. Suppose $\sum_{j=0}^{D - k} Q_j(m + a_j(n)) = E_k(m, n) = \sum_{r=0}^k c_{k, r}(n) m^r$ satisfies $\delta_k = \deg_n c_{k, k} = 2^{D - 1 - k}$ and $\deg_n c_{k, r} < 2^{k - r} \delta_k$ for all $0 \le r < k$. Set $a_{D + 1 - k}(n) = c_{k, k}(n)$, scale $Q_0, \dots, Q_{D - k}$ by $k + 1$, add $t^{k + 1}$ to $Q_0$ (preserving $\deg Q_0 = D$ because $k + 1 \le D - 1$), and set $Q_{D + 1 - k}(t) = -t^{k + 1}$. The updated sum is
\begin{equation}
  E_{k - 1}(m, n) = (k + 1) E_k(m, n) - \Bigl(\bigl(m + c_{k, k}(n)\bigr)^{k + 1} - m^{k + 1}\Bigr) = \sum_{r=0}^{k - 1} c_{k - 1, r}(n) m^r.
\end{equation}
When $k = 0$, the right-hand side of~(eq:cascade-step) vanishes identically. When $k \ge 1$, the term $-\binom{k + 1}{k - 1} c_{k, k}^2$ dominates $c_{k - 1, k - 1}$, giving $\delta_{k - 1} = 2 \delta_k = 2^{D - k}$; for every $0 \le r < k - 1$, both
\begin{align*}
  \deg_n c_{k, r} &< 2^{k - r} \delta_k = 2^{(k - 1) - r} \delta_{k - 1}, \\
  \deg_n\bigl(c_{k, k}^{k + 1 - r}\bigr) &= \frac{(k - 1 - r) + 2}{2}\, \delta_{k - 1} < 2^{(k - 1) - r} \delta_{k - 1}
\end{align*}
hold, preserving the invariant.

At termination ($k = 0$), the relation $\sum_{j=0}^{D + 1} Q_j(m + a_j(n)) = 0$ holds in $\Z[m, n]$. Because $a_1 = n$, $a_2 = 2n$, and $\deg a_3 < \dots < \deg a_{D + 1}$ are strictly increasing powers of~$2$, the shifts $a_1, \dots, a_{D + 1}$ are essentially distinct and the degrees of $Q_0, \dots, Q_{D + 1}$ match $(D, D, D, {D - 1}, \dots, 1)$.

## Verification and Acknowledgments

The language models Gemini 4 Carbon and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25361647>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000302`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000302&version=1>).

## References

- **[BLL07]** V.~Bergelson, A.~Leibman, and E.~Lesigne,
*Complexities of finite families of polynomials, Weyl systems, and constructions in combinatorial number theory*,
J. Anal. Math. **103** (2007), 47--92.

- **[Fr08]** N.~Frantzikinakis,
*Multiple ergodic averages for three polynomials and applications*,
Trans. Amer. Math. Soc. **360** (2008), no.~10, 5435--5475.

- **[Fr16]** N.~Frantzikinakis,
*Some open problems on multiple ergodic averages*,
Bull. Hellenic Math. Soc. **60** (2016), 41--90, [arXiv:1103.3808](https://arxiv.org/abs/1103.3808).

- **[GW10]** W.~T.~Gowers and J.~Wolf,
*The true complexity of a system of linear equations*,
Proc. Lond. Math. Soc. (3) **100** (2010), no.~1, 155--176.

- **[Gup26]** A.~Gupta,
*What polynomial progressions see: Polarization and true complexity*,
Zenodo preprint (2026), [doi:10.5281/zenodo.25208353](https://doi.org/10.5281/zenodo.25208353).

- **[Her25]** F.~Hern\'andez,
*Multiple polynomial recurrence in Weyl systems*,
[arXiv:2504.19899](https://arxiv.org/abs/2504.19899) (2025).

- **[Kuc23]** B.~Kuca,
*On several notions of complexity of polynomial progressions*,
Ergodic Theory Dynam. Systems **43** (2023), no.~4, 1269--1323, [arXiv:2104.07339](https://arxiv.org/abs/2104.07339).

- **[Kuc26]** B.~Kuca,
*Joint ergodicity --- 40 years on*,
[arXiv:2603.18974](https://arxiv.org/abs/2603.18974) (2026).

- **[Le26b]** L.~V.~H.~Le,
*Complexity equality for short polynomial progressions and prime-characteristic breakdown*,
Zenodo preprint (2026), [doi:10.5281/zenodo.25431903](https://doi.org/10.5281/zenodo.25431903); Hexagon [2612.04620](https://hexagonmath.org/2612.04620).

- **[L10]** A.~Leibman,
*Orbit of the diagonal in the power of a nilmanifold*,
Trans. Amer. Math. Soc. **362** (2010), no.~3, 1619--1658.

- **[McClendon]** D.~M.~McClendon,
*On the maximal Weyl complexity of families of four polynomials*,
preprint (2009), <https://mcclendonmath.com/papers/fourpolynomials.pdf>.
