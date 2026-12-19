# Algebraic Complexity, Sharp Degree Profiles, Hilbert-Function Rigidity, and Ultrametric Bounds for Polynomial Progressions

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kuca-2603-18974-alg-complexity>
- **Source problem:** arXiv:2603.18974
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25361647>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove that any $\ell \ge 1$ essentially distinct integer polynomials have algebraic complexity at most $\ell - 1$ by a matrix-free, factorial-free Hasse-derivative argument, and establish four structural refinements. First, over any field $K$ of characteristic~$0$ or exceeding the relation degree~$D$, any nontrivial relation $\sum_{j=1}^N Q_j(c_j b(\mathbf{x}) + a_j(\mathbf{x})) = 0$ on $N \ge 2$ transcendental-pivot forms (or pairwise non-parallel affine-linear forms in at least two variables) obeys $D \le |\{j : Q_j \neq 0\}| - 2 \le N - 2$ and a sharp degree-profile law with $\sum_{j=1}^N \max(0, \deg Q_j) \ge D(D + 5)/2$, attained over $\Z[t]$ by power-of-$2$ cascades. Second, universal $\{0, 1\}$-step graded span monotonicity yields sharp Hilbert-function bounds, affine-pencil rigidity for the $\binom{N - 1}{2}$ relation-dimension ceiling, and uniform $\ell$-step Weyl recurrence stabilization. Third, ultrametric degree-tree invariants refine position-wise algebraic, polarized, true, and Host--Kra complexity. Finally, we prove threshold sharpness and the sharp bound $D \le 2$ for three linear-in-$m$ variable-slope forms.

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

Our first main theorem gives a completely self-contained, zero-casework, matrix-free, factorial-free proof of the algebraic complexity bound in full transcendental-pivot generality over arbitrary fields of large or zero characteristic, coupled with a sharp lower bound on the entire degree profile of any nontrivial relation.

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

Theorem~(thm:main) immediately settles Kuca's Problem~34, extends to mixed-pivot progressions, and applies to arbitrary systems of pairwise non-parallel affine-linear forms in at least two variables.

**Corollary (Resolution of Kuca's Problem~34~\cite{Kuc26}, mixed pivots, and affine-linear forms).** 
\leavevmode

  
- For every integer $\ell \ge 1$ and any $\ell$ essentially distinct polynomials $a_1, \dots, a_\ell \in \Z[t]$ (or in $K[n_1, \dots, n_r]$ over any field $K$ of characteristic~$0$), every nonzero relation of the form~(eq:alg-rel) (with $a_0 = 0$) satisfies $\max_{0 \le j \le \ell} \deg Q_j \le \ell - 1$ as well as the degree-profile bounds~(eq:degree-profile) of Theorem~(thm:main)\,(b). In particular, the algebraic complexity and (by Kuca~\cite[Theorem~1.18]{Kuc23} and Corollary~(cor:weyl)\,(a)) the Weyl complexity of $a_1, \dots, a_\ell$---both globally and at every position $0 \le i \le \ell$---are at most $\ell - 1$.

  
- Let $K$ be a field, let $N \ge 2$, let $\mathbf{m} = (m_1, \dots, m_q)$ ($q \ge 1$) and $\mathbf{n} = (n_1, \dots, n_r)$ ($r \ge 1$) be disjoint variable tuples, let $c_1, \dots, c_N \in K^\times$, let $a_1, \dots, a_N \in K[\mathbf{n}]$ satisfy $a_i/c_i - a_j/c_j \notin K$ for $i < j$, and let $b(\mathbf{m}, \mathbf{n}) \in K[\mathbf{m}, \mathbf{n}] \setminus K[\mathbf{n}]$. Then all conclusions of Theorem~(thm:main) hold for $P_j(\mathbf{m}, \mathbf{n}) = c_j b(\mathbf{m}, \mathbf{n}) + a_j(\mathbf{n})$.

  
- Let $K$ be a field, let $r \ge 2$ and $N \ge 2$, and let $P_j(\mathbf{x}) = \mathbf{v}_j \cdot \mathbf{x} + \gamma_j \in K[x_1, \dots, x_r]$ ($\mathbf{v}_j \in K^r \setminus \{\mathbf{0}\}$, $\gamma_j \in K$) have pairwise $K$-linearly independent direction vectors $\mathbf{v}_i, \mathbf{v}_j$ for $1 \le i < j \le N$. Then every nonzero relation $\sum_{j=1}^N Q_j(P_j(\mathbf{x})) = 0$ of maximum degree $D$ with $\charK(K) = 0$ or $\charK(K) > D$ satisfies Theorem~(thm:main)\,(a)--(b).

The proof of Theorem~(thm:main) proceeds by a four-link algebraic chain: the transcendental-pivot isomorphism decouples $b(\mathbf{x})$ into an independent variable $m$, generic-line specialization reduces multivariate shifts to univariate shifts over $K(u_1, \dots, u_s)$, top-degree weighted peeling feeds a common-ceiling shifted slice into an unconditional Hermite--Hasse test-polynomial bound (Lemmas~(lem:hermite-hasse) and~(lem:weighted), Section~(sec:core)), and steeper-weight feedback closes the induction while Hasse differentiation $D_m^{(u-1)}$ yields the sharp degree profile. Three structural developments then branch from this core: combining Theorem~(thm:main) on small subsets with an independent Hasse-derivative $\{0, 1\}$-step span-monotonicity law yields sharp graded Hilbert-function bounds, affine-pencil rigidity, and Weyl-polynomial and recurrence corollaries (Section~(sec:hilbert)); refining the weighted peeling of Lemma~(lem:weighted) across exact child degrees in the ultrametric degree tree gives position-wise bounds upgraded by tensor functionals to polarized, true, and Host--Kra complexity (Section~(sec:ultrametric)); and explicit Frobenius witnesses, power-of-$2$ cascades, and polynomial-Fermat obstructions establish exact sharpness across all thresholds and map the bivariate non-separation boundary (Section~(sec:sharpness)).

## Hermite--Hasse shifted sums and proof of Theorem~(thm:main
)

Two structural obstructions govern any proof of Theorem~(thm:main). First, purely local, Wronskian, or pole-free analytic arguments cannot succeed without using polynomial nonnegativity of the $n$-exponents: over $\C(t)$, the rational tuple $(0, t, E/t, t + E/t)$ ($E \neq 0$) satisfies the cubic identity
\[
  (m + t)^3 + (m + E/t)^3 - (m^3 - 3Em) - \bigl((m + t + E/t)^3 - 3E(m + t + E/t)\bigr) = 0
\]
of relation degree $M = 3 > N - 2 = 2$, and substituting $t = e^z$ yields a pole-free entire counterexample $(0, e^z, E e^{-z}, e^z + E e^{-z})$. Second, when peeling the highest $n$-degree $D$ from a polynomial sum, the shifted leading slices $R_u(T + \alpha_u)$ can have different degrees $D_u \le q$ and lowest nonzero exponents $p_u$; the unpadded span bound $\sum_u (D_u - p_u + 1) \ge \max_u D_u + 2$ fails already on the four-term identity
\[
  2T^3 - 3(T + 3)^3 + (T + 9)^3 - 162(T + 4) = 0,
\]
where each summand has $D_u - p_u + 1 = 1$ yet $\sum_u 1 = 4 < 5$. Padding every summand to a common degree ceiling $q$ restores a universal bound, and using Hasse derivatives removes all factorials and admits every field of characteristic~$0$ or characteristic exceeding $q$.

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
and set $\wt_\lambda(0) = -\infty$. Note that $\wt_\lambda(F + G) \le \max(\wt_\lambda(F), \wt_\lambda(G))$ and $\wt_\lambda(F G) = \wt_\lambda(F) + \wt_\lambda(G)$. Figure~(fig:newton-peeling) illustrates the mechanism of the next lemma: partitioning the shifts $a_j(n)$ by their leading $[n^D]$-coefficients lowers the degree inside each child cluster to at most $D - 1$, where the induction hypothesis at weight $\lambda = D > D - 1$ forces every $\wt_D$-maximal monomial of $S_u$ to have large $y$-exponent $k \ge M_u - |C_u| + 1$. Extracting the top weight-$W_*$ slice yields shifted polynomials $R_u(T + \alpha_u)$ of common degree ceiling $q = \lfloor W_* / D \rfloor$, to which Lemma~(lem:hermite-hasse) applies with zero casework.

\begin{figure}[t]
\centering
\begin{tikzpicture}[x=1.08cm, y=0.95cm, >=Stealth]
  
  \fill[gray!12] (0, 0) -- (0, 3.6) -- (7.2, 0) -- cycle;

  
  \draw[->] (0, 0) -- (8.5, 0) node[right, font=\small] {$y$-exponent $k$};
  \draw[->] (0, 0) -- (0, 4.3) node[above, font=\small] {$n$-exponent $a$};

  
  \draw[thick] (0, 3.6) -- (7.2, 0);
  \node[anchor=south west, font=\small] at (0.2, 3.55) {$a + k D = W_*$};

  
  \draw[dashed, blue!75!black] (2.9, 2.85) -- (5.75, 0);
  \node[blue!75!black, font=\small, anchor=south west] at (4.5, 1.82) {slope $-\lambda$ ($\lambda > D$)};
  \draw[->, blue!75!black, thin] (4.5, 1.92) -- (3.95, 1.80);

  
  \draw[dotted, thick] (1.5, 0) -- (1.5, 2.85);
  \draw[dotted, blue!75!black] (4.3, 0) -- (4.3, 1.45);
  \draw[dotted] (6.6, 0) -- (6.6, 0.3);

  
  \draw (1.5, 0.08) -- (1.5, -0.08) node[below, font=\small] {$p_u \ge M_u - |C_u| + 1$};
  \draw[blue!75!black] (4.3, 0.08) -- (4.3, -0.08) node[below, font=\small] {$k_0 = \deg^*(R_{\mathrm{top}})$};
  \draw (6.6, 0.08) -- (6.6, -0.08) node[below, font=\small] {$q = \lfloor W_* / D \rfloor$};

  
  \fill[black] (1.5, 2.85) circle (2.2pt);
  \fill[black] (2.9, 2.15) circle (2.2pt);
  \fill[blue!75!black] (4.3, 1.45) circle (2.7pt);
  
  \filldraw[fill=white, draw=black, thick] (5.5, 0.85) circle (2.4pt);
  \filldraw[fill=white, draw=black, thick] (6.6, 0.3) circle (2.4pt);

  
  \fill[gray!75] (0.8, 2.0) circle (1.8pt);
  \fill[gray!75] (1.3, 1.1) circle (1.8pt);
  \fill[gray!75] (2.6, 1.0) circle (1.8pt);
  \fill[gray!75] (3.6, 0.6) circle (1.8pt);

  
  \draw[<->, thick] (1.5, 3.2) -- (6.6, 3.2) node[midway, above, font=\small] {support of $R_u(T)$};
\end{tikzpicture}
\caption{Weighted top-degree peeling in Lemma~(lem:weighted). Inside the top weight-$W_*$ slice $a + k D = W_*$, each surviving child cluster $u \in U_*$ contributes a polynomial $R_u(T)$ supported in $[p_u, q]$. Monomials at $k > k_0 = \deg^*(R_{\mathrm{top}})$ cancel in $R_{\mathrm{top}}$ (open circles), while Lemma~(lem:hermite-hasse) guarantees a surviving monomial at $k_0 \ge M - N + 1$ (blue dot); every steeper line of slope $-\lambda$ ($\lambda > D$) therefore isolates the $\wt_\lambda$-maximal monomials of $S$ to $k \ge k_0$.}

\end{figure}

**Lemma (Weighted top-monomial bound).** 
Let $K$ be a field, let $N \ge 1$ be an integer, let $a_1(n), \dots, a_N(n) \in K[n]$ be pairwise distinct polynomials with $a_j(0) = 0$, and let $Q_1(y), \dots, Q_N(y) \in K[y] \setminus \{0\}$ have maximum degree $M = \max_{1 \le j \le N} \deg Q_j \in \Z_{\ge 0}$, where $\charK(K) = 0$ or $\charK(K) > M$. Set
\begin{align*}
  S(y, n) &= \sum_{j=1}^N Q_j\bigl(y + a_j(n)\bigr) \in K[y, n], \\
  D &= \max\bigl(\{0\} \cup \{ \deg_n a_j : 1 \le j \le N,\; a_j \neq 0 \}\bigr).
\end{align*}
Then:

  
- If $S(y, n) = 0$, then $M \le N - 2$.
  
- If $S(y, n) \neq 0$, then for every integer $\lambda > D$, every monomial $n^a y^k$ appearing in $S(y, n)$ with $\wt_\lambda(n^a y^k) = \wt_\lambda(S)$ satisfies $k \ge M - N + 1$.

**Proof.** 
We proceed by induction on $D \ge 0$. When $D = 0$, the conditions $a_j(0) = 0$ and $\deg_n a_j \le 0$ force $a_j = 0$ for every $j$. Pairwise distinctness then forces $N = 1$, so $S(y, n) = Q_1(y) \neq 0$, and for every $\lambda > 0$ the unique $\wt_\lambda$-maximal monomial of $Q_1(y)$ has $y$-exponent $k = M = M - N + 1$.

Assume now that $D \ge 1$ and that the lemma holds for all smaller values of $D$. Partition $\{1, \dots, N\} = C_1 \sqcup \dots \sqcup C_r$ ($r \ge 1$) into nonempty clusters according to the pairwise distinct leading coefficients $\alpha_u = [n^D] a_j(n) \in K$ ($j \in C_u$). For each $u$ and $j \in C_u$, set $a_j^{(u)}(n) = a_j(n) - \alpha_u n^D$, so that $\deg_n a_j^{(u)} \le D - 1$ and $a_j^{(u)}(0) = 0$. Writing $M_u = \max_{j \in C_u} \deg Q_j \le M$ and $S_u(y, n) = \sum_{j \in C_u} Q_j(y + a_j^{(u)}(n))$, we have
\[
  S(y, n) = \sum_{u=1}^r S_u\bigl(y + \alpha_u n^D, n\bigr),
\]
and the induction hypothesis applies to every cluster $C_u$.

Fix an index $u_0$ attaining $M_{u_0} = M$, and let $U_{\mathrm{nz}} = \{ u : S_u \neq 0 \}$. If $U_{\mathrm{nz}} = \emptyset$, then $S = 0$ and part~(a) of the induction hypothesis on $C_{u_0}$ gives $M = M_{u_0} \le |C_{u_0}| - 2 \le N - 2$. Suppose henceforth that $U_{\mathrm{nz}} \neq \emptyset$. For each $u \in U_{\mathrm{nz}}$, set $W_u = \wt_D(S_u) \in \Z_{\ge 0}$. Because $D > D - 1$, part~(b) of the induction hypothesis on $C_u$ at weight $\lambda = D$ shows that every $\wt_D$-maximal monomial $n^a y^k$ of $S_u$ has $k \ge M_u - |C_u| + 1$; since $a \ge 0$, this implies $W_u = a + k D \ge (M_u - |C_u| + 1) D$. On the other hand, $\wt_D(y + a_j^{(u)}(n)) = D$ yields $W_u \le M_u D$.

Let $W_* = \max_{u \in U_{\mathrm{nz}}} W_u$, let $U_* = \{ u \in U_{\mathrm{nz}} : W_u = W_* \} \neq \emptyset$, and set $q = \lfloor W_* / D \rfloor \in \Z_{\ge 0}$. For each $u \in U_*$, the bound $W_* = W_u \le M_u D$ gives $q \le M_u \le M$, and a $\wt_D$-maximal monomial $n^a y^k$ of $S_u$ has $a = W_* - k D \ge 0$ precisely when $k \le q$. Therefore, the top-slice polynomial
\[
  R_u(T) = \sum_{k=0}^q \bigl([n^{W_* - k D} y^k] S_u(y, n)\bigr)\, T^k \in K[T] \setminus \{0\}
\]
satisfies $\deg R_u \le q$ and $p_u = \min \{ k : [T^k] R_u \neq 0 \} \ge M_u - |C_u| + 1$. Because $\wt_D(y + \alpha_u n^D) = D$, substituting $y \mapsto y + \alpha_u n^D$ acts on the weight-$W_*$ slice by shifting $T \mapsto T + \alpha_u$, yielding
\begin{equation}
  S(y, n) = \sum_{b=0}^q \bigl([T^b] R_{\mathrm{top}}(T)\bigr)\, n^{W_* - b D} y^b + E(y, n),
  \qquad R_{\mathrm{top}}(T) = \sum_{u \in U_*} R_u(T + \alpha_u),
\end{equation}
with $\wt_D(E) \le W_* - 1$.

We next bound the total Hermite--Hasse weight $\sum_{u \in U_*} (q - p_u + 1)$. Using $p_u \ge M_u - |C_u| + 1$ and $M_u - q \ge 0$ on $U_*$, we obtain
\[
  \sum_{u \in U_*} (q - p_u + 1) \le \sum_{u \in U_*} \bigl(|C_u| - (M_u - q)\bigr) \le N - (M - q).
\]
To justify the second inequality, observe that if $u_0 \in U_*$ then the single summand $u = u_0$ already contributes $-(M - q)$ while the remaining terms satisfy $M_u - q \ge 0$. If instead $u_0 \notin U_*$, then omitting $C_{u_0}$ from $\sum_{u=1}^r |C_u| = N$ subtracts $|C_{u_0}|$, and we claim that $|C_{u_0}| \ge M - q + 1$: indeed, if $S_{u_0} = 0$ then part~(a) of the induction hypothesis gives $|C_{u_0}| \ge M + 2 \ge M - q + 1$, whereas if $S_{u_0} \neq 0$ then $W_* \ge W_{u_0} + 1 \ge (M - |C_{u_0}| + 1) D + 1$, whence $q = \lfloor W_* / D \rfloor \ge M - |C_{u_0}| + 1$.

Since $\charK(K) = 0$ or $\charK(K) > M \ge q$, Lemma~(lem:hermite-hasse)~(eq:hermite-hasse) applies to $R_{\mathrm{top}}$ in~(eq:top-slice) and yields
\[
  k_0 = \deg^*(R_{\mathrm{top}}) \ge q + 1 - \bigl(N - (M - q)\bigr) = M - N + 1.
\]
If $S = 0$, then $R_{\mathrm{top}} = 0$, so $k_0 = -1$ and therefore $M \le N - 2$, establishing~(a). Assume now that $S \neq 0$ and fix an integer $\lambda > D$. If $k_0 = -1$, then $M - N + 1 \le -1 < 0 \le k$ holds automatically for every monomial $n^a y^k$ of $S$. If $k_0 \ge 0$, then $[n^{W_* - k_0 D} y^{k_0}] S = [T^{k_0}] R_{\mathrm{top}} \neq 0$, so $\wt_\lambda(S) \ge W_* + k_0 (\lambda - D)$. By contrast, every nonzero monomial $n^a y^k$ of $S$ has $a + k D \le W_*$, so whenever $k < k_0$ we have
\[
  a + k \lambda = (a + k D) + k(\lambda - D) \le W_* + k(\lambda - D) < W_* + k_0(\lambda - D) \le \wt_\lambda(S).
\]
Consequently, every $\wt_\lambda$-maximal monomial of $S$ satisfies $k \ge k_0 \ge M - N + 1$, proving~(b).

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

Theorem~(thm:main) settles the vanishing threshold $k \ge N - 1$ for algebraic relations, but working with characteristic factors and Weyl-polynomial spaces requires controlling the full graded filtration of relations of degree at most $k$ for every $k \ge 0$. A natural way to lower-bound the $k$-th graded layer of the span $\widetilde{V}_k(A)$ is to pass to a subset $S \subseteq A$ of size $\min(N, k + 1)$, on which Theorem~(thm:main) already precludes all degree-$k$ relations, and then restore the remaining elements of $A \setminus S$ one by one. Because enlarging a filtered subspace also enlarges the denominator $\widetilde{V}_{k-1}$, the graded quotient dimension $\dim_K(\widetilde{V}_k / \widetilde{V}_{k-1})$ can ordinarily decrease when a new shift is adjoined (as indeed occurs at $\charK(K) = k$ in Proposition~(prop:sharpness)\,(a)(ii)). Remarkably, over *any* nonzero commutative $K$-algebra with $\charK(K) = 0$ or $\charK(K) > k$, Hasse derivatives trap the new overlap inside a single degree layer, forcing the graded dimension to increase by $0$ or $1$.

**Lemma (Universal $\{0, 1\}$-step monotonicity of graded span dimension).** 
Let $K$ be a field, let $R$ be a nonzero commutative $K$-algebra, and let $k \ge 0$ be an integer with $\charK(K) = 0$ or $\charK(K) > k$. For any finite subset $A \subseteq R$, set $\widetilde{V}_{-1}(A) = \{0\}$ and
\[
  \widetilde{V}_t(A) = \Span_K \bigl\{ (m + a)^s : a \in A,\; 0 \le s \le t \bigr\} \subseteq R[m] \qquad (t \ge 0).
\]
Then for every finite subset $A \subseteq R$ and every $b \in R$,
\begin{equation}
  0 \le \dim_K \frac{\widetilde{V}_k(A \cup \{b\})}{\widetilde{V}_{k-1}(A \cup \{b\})} - \dim_K \frac{\widetilde{V}_k(A)}{\widetilde{V}_{k-1}(A)} \le 1.
\end{equation}
In particular, $\dim_K(\widetilde{V}_k(A)/\widetilde{V}_{k-1}(A)) \le \dim_K(\widetilde{V}_k(B)/\widetilde{V}_{k-1}(B))$ whenever $A \subseteq B \subseteq R$ are finite.

**Proof.** 
Define $U_{-1} = \{0\}$ and $U_t = \{ Q(m + b) : Q \in K[x]_{\le t} \} \subseteq R[m]$ for $t \ge 0$. Because $1_R \neq 0$, a polynomial $Q \in K[x]$ of degree $d$ satisfies $[m^d] Q(m + b) = ([x^d] Q) \cdot 1_R \neq 0$, so $\dim_K U_t = t + 1$ for every $t \ge -1$. Since $\widetilde{V}_t(A \cup \{b\}) = \widetilde{V}_t(A) + U_t$, taking the difference of $\dim(X + Y) = \dim X + \dim Y - \dim(X \cap Y)$ between $t = k$ and $t = k - 1$ gives
\[
  \dim_K \frac{\widetilde{V}_k(A \cup \{b\})}{\widetilde{V}_{k-1}(A \cup \{b\})} - \dim_K \frac{\widetilde{V}_k(A)}{\widetilde{V}_{k-1}(A)} = 1 - \dim_K \frac{W}{W'},
\]
where $W = U_k \cap \widetilde{V}_k(A)$ and $W' = U_{k-1} \cap \widetilde{V}_{k-1}(A) \subseteq W$.

It remains to verify that $\dim_K(W / W') \le 1$. Assume $W \neq \{0\}$ and let
\[
  d = \max \bigl\{ \deg Q : Q \in K[x]_{\le k} \setminus \{0\},\; Q(m + b) \in \widetilde{V}_k(A) \bigr\} \in \{0, \dots, k\},
\]
so that $W \subseteq U_d$. When $d = 0$, we have $U_{-1} = \{0\} \subseteq W' \subseteq W \subseteq U_0$, giving $\dim_K(W / W') \le 1$ immediately.

When $1 \le d \le k$, choose $Q_* \in K[x]$ of degree $d$ with $Q_*(m + b) \in \widetilde{V}_k(A)$ and extend the Hasse derivatives $D_m^{(s)}(\sum r_i m^i) = \sum_{i \ge s} \binom{i}{s} r_i m^{i - s}$ to $R[m]$. Because $D_m^{(s)}(Q(m + c)) = (D_x^{(s)} Q)(m + c)$ for every $c \in R$, we obtain $D_m^{(s)}(\widetilde{V}_k(A)) \subseteq \widetilde{V}_{k - s}(A) \subseteq \widetilde{V}_{k - 1}(A)$ for every $1 \le s \le d$, and thus $(D_x^{(s)} Q_*)(m + b) \in \widetilde{V}_{k - 1}(A)$.

Since $\charK(K) = 0$ or $\charK(K) > k \ge d$, each binomial coefficient $\binom{d}{s}$ ($1 \le s \le d$) is nonzero in $K$, so $\deg(D_x^{(s)} Q_*) = d - s$. Hence $\{ D_x^{(s)} Q_* : 1 \le s \le d \}$ spans $K[x]_{\le d - 1}$, yielding $U_{d - 1} \subseteq U_{k - 1} \cap \widetilde{V}_{k - 1}(A) = W' \subseteq W \subseteq U_d$ and therefore $\dim_K(W / W') \le \dim_K(U_d / U_{d - 1}) = 1$.

Combining Lemma~(lem:monotonicity) with Theorem~(thm:main) yields sharp bounds on every graded layer of the relation space and characterizes equality completely.

**Theorem (Sharp graded Hilbert function, relation dimension, and affine-pencil rigidity).** 
Let $K$ be a field, let $s \ge 1$, $N \ge 1$, and $k \ge 0$ satisfy $\charK(K) = 0$ or $\charK(K) > k$, and let $P_j(\mathbf{x}) = c_j b(\mathbf{x}) + a_j(\mathbf{x}) \in K[x_1, \dots, x_s]$ ($c_j \in K^\times$) satisfy hypotheses~\textup{(H1)--(H2)} of Theorem~(thm:main) when $N \ge 2$ (or $P_1(\mathbf{x}) \notin K$ when $N = 1$). Set $V^*_{\le -1} = \{0\}$,
\[
  V^*_{\le t} = \Bigl\{ (Q_1, \dots, Q_N) \in \bigl(K[x]_{\le t}\bigr)^N : \sum_{j=1}^N Q_j\bigl(P_j(\mathbf{x})\bigr) = 0 \Bigr\} \qquad (t \ge 0),
\]
$\cC = V^*_{\le 0}$, $r_t = \dim_K(V^*_{\le t} / V^*_{\le t-1})$, and $\widetilde{V}_t = \Span_K \{ P_j(\mathbf{x})^u : 1 \le j \le N,\; 0 \le u \le t \}$ (with $\widetilde{V}_{-1} = \{0\}$). Then:

  
- $\dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \ge \min(N, k + 1)$ and $r_k = N - \dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \le \max(0, N - 1 - k)$.
  
- We have $\dim_K \widetilde{V}_k \ge 1 + \sum_{t=1}^k \min(N, t + 1)$ and
  \begin{equation}
    \dim_K(V^*_{\le k} / \cC) \le \sum_{t=1}^k \max(0, N - 1 - t) \le \binom{N - 1}{2}.
  \end{equation}
  In particular, when $\charK(K) = 0$, the full relation space $V^* = \bigcup_{t \ge 0} V^*_{\le t} = V^*_{\le \max(0, N - 2)}$ satisfies $\dim_K(V^* / \cC) \le \binom{N - 1}{2}$ and $\dim_K V^* \le \binom{N}{2}$. Parts~\textup{(a)} and~\textup{(b)} also hold for pairwise non-parallel affine-linear forms $P_j(\mathbf{x}) = \mathbf{v}_j \cdot \mathbf{x} + \gamma_j$ in $r \ge 2$ variables.
  
- Every inequality in~\textup{(a)} and~\textup{(b)} holds with simultaneous equality whenever the normalized shifts $\tilde{a}_j(\mathbf{x}) = a_j(\mathbf{x})/c_j$ form a *one-dimensional affine pencil*
  \[
    \tilde{a}_j(\mathbf{x}) = a_0(\mathbf{x}) + \alpha_j P(\mathbf{x}) + \beta_j \qquad (1 \le j \le N),
  \]
  where $a_0, P \in K[\mathbf{x}]$ with $P \notin K$, $\alpha_1, \dots, \alpha_N \in K$ are pairwise distinct, and $\beta_1, \dots, \beta_N \in K$. Conversely, when $N \ge 3$ and $\charK(K) = 0$ or $\charK(K) > N - 2$, equality $\dim_K(V^*_{\le N - 2} / \cC) = \binom{N - 1}{2}$ (equivalently, $r_1 = N - 2$) holds if and only if $(\tilde{a}_1, \dots, \tilde{a}_N)$ is such a one-dimensional affine pencil.

**Proof.** 
When $N = 1$ and $P_1(\mathbf{x}) \notin K$, the powers $1, P_1(\mathbf{x}), \dots, P_1(\mathbf{x})^t$ have strictly increasing total degrees in $K[\mathbf{x}]$ and are therefore $K$-linearly independent; hence $\dim_K(\widetilde{V}_t / \widetilde{V}_{t-1}) = 1 = \min(1, t + 1)$, $V^*_{\le t} = \{0\}$, and $r_t = 0$ for every $t \ge 0$, verifying parts~(a)--(c) immediately.

Assume now that $N \ge 2$. By the degree-preserving relation-space isomorphism $\widetilde{Q}_j(t) = Q_j(c_j t)$ of Theorem~(thm:main) (together with rank-nullity $\dim_K V^*_{\le t} + \dim_K \widetilde{V}_t = N(t + 1)$, which gives $r_t + \dim_K(\widetilde{V}_t / \widetilde{V}_{t-1}) = N$), we may replace $P_j(\mathbf{x})$ by $m + \tilde{a}_j(\mathbf{x})$ inside $R[m]$, where $R = K[x_1, \dots, x_s]$ and $A = \{ \tilde{a}_1, \dots, \tilde{a}_N \}$. For pairwise non-parallel affine-linear forms in $r \ge 2$ variables, the injective substitution $\mathbf{x} \mapsto \mathbf{u} m + \mathbf{n}$ from the proof of Corollary~(cor:main)\,(c) preserves $V^*_{\le t}$ and $\widetilde{V}_t$ over $L = K(\mathbf{u})$, so parts~(a) and~(b) transfer verbatim.

For part~(a), choose a subset $S \subseteq A$ of cardinality $q = \min(N, k + 1) \ge 1$. If $q = 1$, then $\dim_K(\widetilde{V}_k(S)/\widetilde{V}_{k-1}(S)) = 1 = q$. If $q \ge 2$ (so $k \ge 1$), then Theorem~(thm:main)\,(a) applied to $S$ shows that no nonzero relation supported on $S$ has degree $k > q - 2$, whence $r_k(S) = 0$ and $\dim_K(\widetilde{V}_k(S)/\widetilde{V}_{k-1}(S)) = q$. Iterating~(eq:monotonicity) of Lemma~(lem:monotonicity) from $S$ to $A$ in $R$ gives $\dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \ge q = \min(N, k + 1)$ and therefore $r_k = N - \dim_K(\widetilde{V}_k / \widetilde{V}_{k-1}) \le \max(0, N - 1 - k)$.

Part~(b) follows by summing part~(a) over $0 \le t \le k$, using $\dim_K \widetilde{V}_0 = 1$, $\dim_K \cC = N - 1$, and (when $\charK(K) = 0$) the vanishing $r_t = 0$ for all $t \ge \max(1, N - 1)$.

For part~(c), suppose first that $\tilde{a}_j = a_0 + \alpha_j P + \beta_j$ is a one-dimensional affine pencil. Shifting $m \mapsto m - a_0(\mathbf{x})$ and $\widetilde{Q}_j(t) \mapsto \widetilde{Q}_j(t - \beta_j)$ reduces to $\tilde{a}_j = \alpha_j P$. Because $P \notin K$, the substitution $u \mapsto P(\mathbf{x})$ embeds $K[m, u] \hookrightarrow K[m, \mathbf{x}]$. For each $0 \le t \le k$, the polynomials $(m + \alpha_j u)^t = \sum_{i=0}^t \binom{t}{i} \alpha_j^i u^i m^{t - i}$ ($1 \le j \le N$) have Vandermonde coefficient matrix scaled by $\binom{t}{i} \in K^\times$, so their span modulo $\widetilde{V}_{t-1}$ has dimension $\min(N, t + 1)$, yielding simultaneous equality throughout parts~(a) and~(b).

Conversely, assume $N \ge 3$, $\charK(K) = 0$ or $\charK(K) > N - 2$, and equality holds in~(eq:hilbert-bound) at $k = N - 2$, so $\dim_K(V^*_{\le N - 2}/\cC) = \binom{N - 1}{2}$. Because $r_t \le N - 1 - t$ for all $1 \le t \le N - 2$, equality in the sum forces $r_1 = N - 2$, and hence $\dim_K(\widetilde{V}_1 / \widetilde{V}_0) = 2$. Writing
\[
  \widetilde{V}_1 / \widetilde{V}_0 = K \cdot (m + \tilde{a}_1) \oplus \Span_K \bigl\{ \tilde{a}_j - \tilde{a}_1 \bmod K : 2 \le j \le N \bigr\},
\]
we see that the second summand is one-dimensional and spanned by $P = \tilde{a}_2 - \tilde{a}_1 \notin K$. Thus every $\tilde{a}_j$ takes the form $\tilde{a}_1 + \alpha_j P + \beta_j$ with $\alpha_j, \beta_j \in K$, and hypothesis~(H1) ensures that $\alpha_1, \dots, \alpha_N$ are pairwise distinct.

We now record the dynamical consequences of Theorem~(thm:main) and Theorem~(thm:hilbert) on Weyl systems. For a tuple $\vec{a} = (a_1, \dots, a_\ell)$ of essentially distinct polynomials in $\Z[n_1, \dots, n_r]$ (with $a_0 = 0$) and a position $0 \le i \le \ell$, the *position-wise Weyl complexity* $\cW_i(\vec{a})$ (Kuca~\cite[Definition~1.6]{Kuc23}) is the smallest $k \ge 0$ such that the $k$-step nilfactor $\cZ_k(T)$ is characteristic at position $i$ across all connected Weyl systems $(X, \mu, T)$ (for weak averages, and for $L^2$ averages when $1 \le i \le \ell$), with global Weyl complexity $\cW(\vec{a}) = \max_{0 \le i \le \ell} \cW_i(\vec{a})$. In the notation of Bergelson--Leibman--Lesigne~\cite{BLL07} and Hern\'andez~\cite{Her25}, the global Weyl complexity $W(P)$ of a univariate family $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ ($p_j(0) = 0$) is shifted by~$1$, satisfying $W(P) = \cW(\vec{a}) + 1$, and is governed by the $k \ell \times k$ block lower-triangular polynomial matrix $\Lambda_k(P)$~\cite[Section~4]{BLL07}, \cite[Definition~3.3]{Her25} whose $(s, r)$-block ($1 \le r \le s \le k$) is the column $\bigl(\binom{p_1(n)}{s - r + 1}, \dots, \binom{p_\ell(n)}{s - r + 1}\bigr)^T$ and whose $(s, r)$-block is~$0$ for $s < r$. As we verify below, the Chu--Vandermonde expansion identifies $\Rspan(\Lambda_k(P))^\perp$ directly with $V^*_{\le k} / \cC$, transferring Theorem~(thm:hilbert) to the $k$-Weyl polynomial spaces $\ws_k(P)$ and Weyl recurrence.

**Corollary (Multivariate Weyl complexity, Weyl-polynomial growth, and $\ell$-step stabilization).** 
\leavevmode

  
- Let $r, \ell \ge 1$ and let $a_1, \dots, a_\ell \in \Z[n_1, \dots, n_r]$ be essentially distinct (with $a_0 = 0$; we do not require $a_j(\mathbf{0}) = 0$). Define the position-wise algebraic complexity
  \[
    \cA_i(\vec{a}) = \max \Bigl( \{0\} \cup \Bigl\{ \deg Q_i : (Q_0, \dots, Q_\ell) \in \Q[t]^{\ell + 1},\; \sum_{j=0}^\ell Q_j\bigl(m + a_j(\mathbf{n})\bigr) = 0 \Bigr\} \Bigr).
  \]
  Then $\cW_i(\vec{a}) = \cA_i(\vec{a}) \le \ell - 1$ for every $0 \le i \le \ell$ across all connected Weyl systems (for weak F\o lner-box averages, and also for $L^2$ averages when $1 \le i \le \ell$). Moreover, whenever $\cA(\vec{a}) = \max_i \cA_i(\vec{a}) \ge 1$, this maximum is attained at least three times in $\{0, \dots, \ell\}$.
  
- Let $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ ($\ell \ge 1$) be essentially distinct with $p_j(0) = 0$, let $\Lambda_k(P)$ and $\ws_k(P) \subseteq \R[n]$ denote the polynomial matrix and $k$-Weyl polynomial space of Bergelson--Leibman--Lesigne~\cite[Section~4]{BLL07} and Hern\'andez~\cite[Definitions~3.3 and~3.6]{Her25}, with $\Rspan(\Lambda_k(P)) = \Span_{\R} \{ \Lambda_k(P)(n)\mathbf{u} : n \in \R,\; \mathbf{u} \in \R^k \} \subseteq \R^{k\ell}$, and let $V^*_{\le k}$, $\cC$, and $r_k$ be formed as in Theorem~(thm:hilbert) over $K = \R$ for the $(\ell + 1)$-tuple $(m, m + p_1(n), \dots, m + p_\ell(n))$ (so $N = \ell + 1$). Then $\Rspan(\Lambda_k(P))^\perp \cong V^*_{\le k} / \cC$ for every $k \ge 1$, whence
  \[
    \dim_{\R} \ws_k(P) = \dim_{\R} \Rspan(\Lambda_k(P)) - \dim_{\R} \Rspan(\Lambda_{k-1}(P)) = \ell - r_k \ge \min(\ell, k).
  \]
  In particular, $W(P) \le \ell$ (confirming the conjecture of Bergelson, Leibman, and Lesigne~\cite{BLL07} recalled by Hern\'andez~\cite[Section~3]{Her25}, equivalent to $\cW(\vec{a}) \le \ell - 1$ also proved by Gupta~\cite{Gup26}), and $\ws_k(P) = \ws_\ell(P)$ has dimension $\ell$ for all $k \ge \ell$.
  
- For every $\ell \ge 1$ and every essentially distinct $P = \{p_1, \dots, p_\ell\} \subset \Z[n]$ with $p_j(0) = 0$, a subset $R \subseteq \N$ is a set of $P$-measurable (equivalently, $P$-topological) recurrence for all Weyl systems if and only if it is a set of $P$-recurrence for $\ell$-step Weyl systems.

**Proof.** 
For part~(a), Theorem~(thm:main)\,(a)--(b) gives $\cA_i(\vec{a}) \le \ell - 1$ and ensures that at least three positions attain $\cA(\vec{a})$ whenever $\cA(\vec{a}) \ge 1$. To prove $\cW_i(\vec{a}) \le \cA_i(\vec{a})$ on an arbitrary connected Weyl system $(\T^D, \mu, T)$ ($T x = (I + N) x + b$, $N^d = 0$), apply Hern\'andez's factorization lemma~\cite[Lemma~2.6]{Her25} to obtain an ergodic measure-preserving factor map $\psi(y) = B y + a : ((\T^d)^s, S) \to (\T^D, T)$ from a product of $s$ standard Weyl systems
\[
  S_{\beta_u}(x_1, \dots, x_d) = (x_1 + \beta_u,\; x_2 + x_1,\; \dots,\; x_d + x_{d-1})
\]
with $1, \beta_1, \dots, \beta_s$ linearly independent over $\Q$ and $B(\{0\}^{s \min(k, d)} \times \T^{s \max(0, d - k)}) = \im_{\T^D}(N^k)$, which intertwines conditional expectations onto $\cZ_k$.

By Fej\'er approximation, it suffices to test product characters $f_j = \bigotimes_{u=1}^s e(v^{j, u} \cdot x^{(u)})$ ($v^{j, u} \in \Z^d$, $0 \le j \le \ell$). For every $1 \le j \le \ell$ and $1 \le u \le s$, define $Q_{j, u}(t) = \sum_{q=1}^d v_q^{j, u} \binom{t}{q}$; then $f_i \perp L^2(\cZ_k(S))$ means that $\deg Q_{i, u_*} > k$ for some $u_* \in \{1, \dots, s\}$ (for $i = 0$ in the weak setting, likewise $v_q^{0, u_*} \neq 0$ for some $q > k$). Using $(S_{\beta_u}^a x)_q = \sum_{p=1}^q \binom{a}{q - p} x_p + \binom{a}{q} \beta_u$, the phase of $\prod_{j=1}^\ell S^{a_j(\mathbf{n})} f_j$ has spatial frequency polynomials
\[
  w_p^{(u)}(\mathbf{n}) = \sum_{j=1}^\ell \sum_{q=p}^d v_q^{j, u} \binom{a_j(\mathbf{n})}{q - p}
\]
and rotation phase $\sum_{u=1}^s \beta_u \Psi_0^{(u)}(\mathbf{n})$, where $\Psi_0^{(u)}(\mathbf{n}) = \sum_{j=1}^\ell Q_{j, u}(a_j(\mathbf{n}))$. On F\o lner boxes $I_M \subset \Z^r$, Parseval's identity and Schwartz--Zippel kill the $L^2$ average unless every $w_p^{(u)}(\mathbf{n})$ is constant, and kill the weak integral against $f_0$ unless every $w_p^{(u)}(\mathbf{n}) + v_p^{0, u}$ vanishes identically; in either case, multivariate Weyl equidistribution kills the remaining phase unless every $\Psi_0^{(u)}(\mathbf{n})$ equals a constant $c_u \in \Q$. Whenever these conditions hold, the Chu--Vandermonde identity $\binom{m + a}{q} = \sum_{p=0}^q \binom{m}{p} \binom{a}{q - p}$ yields
\[
  Q_{0, u_*}(m) + \sum_{j=1}^\ell Q_{j, u_*}\bigl(m + a_j(\mathbf{n})\bigr) = 0,
  \qquad Q_{0, u_*}(t) = -c_{u_*} - \sum_{p=1}^d w_p^{(u_*)} \binom{t}{p}
\]
(where $-w_p^{(u_*)} = v_p^{0, u_*}$ in the weak setting) with $\deg Q_{i, u_*} > k$, which is impossible for $k \ge \cA_i(\vec{a})$.

For the converse inequality $\cW_i(\vec{a}) \ge \cA_i(\vec{a})$, assume $\cA_i(\vec{a}) \ge 1$ and take a relation of degree $d$ attaining $\deg Q_i = \cA_i(\vec{a})$. Clearing denominators in the binomial-basis expansion of $Q_0, \dots, Q_\ell$ produces integer frequency vectors $v^0, \dots, v^\ell \in \Z^d$ whose characters $f_j(x) = e(v^j \cdot x)$ on a standard Weyl system $(\T^d, S_\beta)$ ($\beta \in \R \setminus \Q$) satisfy $f_i \perp L^2(\cZ_{\cA_i - 1})$ and $\bigl|\int f_0 \prod_{j=1}^\ell S_\beta^{a_j(\mathbf{n})} f_j \, d\mu\bigr| = 1$ for all $\mathbf{n} \in \Z^r$.

For parts~(b) and~(c), write $\mathbf{v} = (v_1, \dots, v_k) \in (\R^\ell)^k$ with $v_s = (b_{1, s}, \dots, b_{\ell, s}) \in \R^\ell$, set $b_{j, 0} = 0$, and define $Q_j(t) = \sum_{s=1}^k b_{j, s} \binom{t}{s}$ for $1 \le j \le \ell$. Expanding by Chu--Vandermonde gives
\[
  \sum_{j=1}^\ell Q_j\bigl(m + p_j(n)\bigr) = \sum_{i=0}^{k-1} \binom{m}{i} \biggl( \sum_{j=1}^\ell b_{j, i} + \bigl(\mathbf{v}^T \Lambda_k(P)(n)\bigr)_{i + 1} \biggr) + \binom{m}{k} \sum_{j=1}^\ell b_{j, k}.
\]
Hence $\mathbf{v} \in \Rspan(\Lambda_k(P))^\perp$ if and only if $\sum_{j=1}^\ell Q_j(m + p_j(n))$ is independent of $n$, which (since $p_j(0) = 0$) holds if and only if it equals $-Q_0(m)$ for $Q_0(t) = -\sum_{j=1}^\ell Q_j(t)$. Because every coset of $V^*_{\le k} / \cC$ has a unique representative satisfying $Q_1(0) = \dots = Q_\ell(0) = 0$, this produces a linear isomorphism $\Rspan(\Lambda_k(P))^\perp \xrightarrow{\sim} V^*_{\le k} / \cC$ of dimension $\sum_{t=1}^k r_t$. Subtracting dimensions at $k$ and $k - 1$ (via Hern\'andez~\cite[Proposition~3.4 and Definition~3.6]{Her25}) gives
\[
  \dim_{\R} \ws_k(P) = \dim_{\R} \Rspan(\Lambda_k(P)) - \dim_{\R} \Rspan(\Lambda_{k-1}(P)) = \ell - r_k \ge \min(\ell, k)
\]
by Theorem~(thm:hilbert)\,(a) with $N = \ell + 1$. In particular, $r_k = 0$ for all $k \ge \ell$, so $W(P) \le \ell$ and $\ws_k(P) = \ws_\ell(P)$ of dimension $\ell$ for all $k \ge \ell$ by Hern\'andez~\cite[Proposition~3.9]{Her25}. Applying Hern\'andez~\cite[Theorems~A and~B]{Her25} inductively for $s \ge \ell \ge W(P)$ yields part~(c).

## Ultrametric degree-tree bounds and polarized complexity

The uniform bound $M \le N - 2$ of Theorem~(thm:main) discards the relative degrees of the shifts $a_1, \dots, a_N$, relying only on the coarse inequality $W_u \le M_u D$ at each peeling step of degree $D$. When the pairwise difference degrees $\delta(i, j) = \deg_{\mathbf{n}}(a_i - a_j)$ vary across scales, each child cluster $C_u$ has its own splitting degree $d_u < D$. On a top weight-$W_*$ slice with maximum child degree $\widetilde{D}$ and $n$-degree excess $\delta_* = W_* - \widetilde{D} D \ge 0$, the smaller scale $d_u$ (relative to $D$) restricts how wide the $y$-exponent support $\widetilde{D} - k_{\min, u}$ of $C_u$ can be, while a positive excess $\delta_*$ further shrinks that child width via $(\widetilde{D} - k_{\min, u}) D \le \kappa(C_u) d_u - \delta_*$ even as it permits $\deg Q_i$ to rise above $\widetilde{D}$ by $\lfloor (\Delta_i(C) + \delta_*)/D \rfloor$. Tracking this trade-off across the ultrametric hierarchy yields purely combinatorial position-wise upper bounds $\cB_i(a_1, \dots, a_N) \le N - 2$ that depend solely on the ultrametric degree tree and beat $N - 2$ strictly on generic inhomogeneous families.

Let $a_1, \dots, a_N \in K[n_1, \dots, n_r]$ ($N \ge 1$) have pairwise nonconstant differences. The function $\delta(i, j) = \deg_{\mathbf{n}}(a_i - a_j) \ge 1$ ($i \neq j$, $\delta(i, i) = 0$) satisfies the ultrametric inequality $\delta(i, k) \le \max(\delta(i, j), \delta(j, k))$ and determines the *ultrametric degree tree* $\cT(a_1, \dots, a_N)$: its leaves are singletons $\{i\}$ with $d_{\{i\}} = 0$, and every internal node (cluster) $C$ with $|C| \ge 2$ has splitting degree $d_C = \max_{i \neq j \in C} \delta(i, j) \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_{C_u} < d_C$) given by the equivalence classes of the relation $\delta(i, j) < d_C$.

At each node $C$ and leaf $i \in C$, the recursion below tracks three nonnegative integers: $\cB_i(C)$ bounds $\deg Q_i$ when the centered cluster sum $\widetilde{S}_C$ vanishes; $\kappa_i(C)$ bounds the drop from $\deg Q_i$ to the maximal top-weight $y$-exponent when $\widetilde{S}_C \neq 0$; and $\Delta_i(C)$ bounds the cumulative weight deficit below $(\deg Q_i) d_C$ once $\deg Q_i > \cB_i(C)$. Inside a cluster $C$ of splitting degree $D$, the quantities $h_u(\delta)$ and $g_u(\delta, \widetilde{D})$ record the two upper bounds on child slice width $\widetilde{D} - k_{\min, u}$ forced by $\wt_{d_u}(\widetilde{S}_{C_u}) \le M_{C_u} d_u$; the sets $U(\delta)$ and $U(\delta, \widetilde{D})$ track which children can reach top weight $W_* = \widetilde{D} D + \delta$; the condition $\widetilde{D} + 2 \le \sum_{u \in U(\delta, \widetilde{D})} (g_u(\delta, \widetilde{D}) + 1)$ is Lemma~(lem:hermite-hasse)'s vanishing threshold; and $\kappa_i^{\mathrm{dir}}(C)$ is the unconditioned $\delta = 0$ bound (which already drops $\cB_3$ to $0$ on $(0, n, 2n, n^3)$ because $h_1(0) = \lfloor 2/3 \rfloor = 0$ gives $\kappa_3^{\mathrm{dir}} = 1$).

**Definition (Recursive ultrametric tree capacities).** 
On every node $C$ of $\cT(a_1, \dots, a_N)$ and every leaf $i \in C$, we define nonnegative integers $\cB_i(C)$, $\kappa_i(C)$, and $\Delta_i(C)$ recursively from the leaves upward. At each leaf $\{i\}$, set $\cB_i(\{i\}) = \kappa_i(\{i\}) = \Delta_i(\{i\}) = 0$. For a cluster $C$ with $|C| \ge 2$, splitting degree $D = d_C \ge 1$, and children $C_1, \dots, C_r$ ($r \ge 2$, $d_u = d_{C_u} < D$), put
\[
  \cB(C_u) = \max_{j \in C_u} \cB_j(C_u), \qquad
  \kappa(C_u) = \max_{j \in C_u} \kappa_j(C_u),
\]
$\Delta_j(C) = \Delta_j(C_u) + \kappa_j(C_u)(D - d_u)$ for $j \in C_u$, and $\Delta_u^* = \max_{j \in C_u} \Delta_j(C)$. For integers $\delta \ge 0$ and $\widetilde{D} \ge 0$, define
\[
  h_u(\delta) = \left\lfloor \frac{\kappa(C_u) d_u - \delta}{D} \right\rfloor,
\]
\[
  g_u(\delta, \widetilde{D}) = \min\!\left( h_u(\delta),\; \left\lfloor \frac{\max\bigl(\cB(C_u) - \widetilde{D},\; \lfloor (\Delta_u^* + \delta)/D \rfloor\bigr)\, d_u - \delta}{D - d_u} \right\rfloor \right),
\]
and set $U(\delta) = \{ u : h_u(\delta) \ge 0 \}$ and $U(\delta, \widetilde{D}) = \{ u : g_u(\delta, \widetilde{D}) \ge 0 \}$. For each $u_0 \in \{1, \dots, r\}$ and $i \in C_{u_0}$, put $\kappa_i^{\mathrm{dir}}(C) = \kappa_i(C_{u_0}) + \sum_{v \neq u_0} (h_v(0) + 1)$, and define
\begin{align*}
  \cB_i(C) &= \min\!\Biggl( \kappa_i^{\mathrm{dir}}(C) - 1,\; \max\!\Biggl( \cB_i(C_{u_0}), \\
  &\qquad\qquad \max_{\substack{\delta \ge 0,\; 0 \le \widetilde{D} \le |C| - 2,\; |U(\delta, \widetilde{D})| \ge 2 \\ \widetilde{D} + 2 \le \sum_{u \in U(\delta, \widetilde{D})} (g_u(\delta, \widetilde{D}) + 1)}} \Bigl( \widetilde{D} + \left\lfloor \frac{\Delta_i(C) + \delta - \mathbf{1}_{u_0 \notin U(\delta, \widetilde{D})}}{D} \right\rfloor \Bigr) \Biggr) \Biggr),
\end{align*}
and
\begin{align*}
  \kappa_i(C) &= \min\!\Biggl( \kappa_i^{\mathrm{dir}}(C),\; \max\!\Biggl( \cB_i(C),\; \kappa_i(C_{u_0}),\; \max_{u_1 \neq u_0} \left\lfloor \frac{\Delta_i(C) + \kappa(C_{u_1}) d_{u_1} - 1}{D} \right\rfloor, \\
  &\qquad\qquad \max_{\substack{\delta \ge 0 \\ |U(\delta)| \ge 2}} \Bigl( \left\lfloor \frac{\Delta_i(C) + \delta - \mathbf{1}_{u_0 \notin U(\delta)}}{D} \right\rfloor + \sum_{u \in U(\delta)} \bigl(h_u(\delta) + 1\bigr) - 1 \Bigr) \Biggr) \Biggr).
\end{align*}
Finally, set $\cB_i(a_1, \dots, a_N) = \cB_i(\{1, \dots, N\})$ and $\cB(a_1, \dots, a_N) = \max_{1 \le i \le N} \cB_i(a_1, \dots, a_N)$.

An immediate induction on $|C|$ verifies that $h_u(0) + 1 \le |C_u|$, $\kappa_i^{\mathrm{dir}}(C) \le |C| - 1$, and $0 \le \cB_i(C) \le \kappa_i(C) \le |C| - 1$, with $\cB_i(C) \le |C| - 2$ whenever $|C| \ge 2$.

**Theorem (Ultrametric degree-tree and position-wise algebraic complexity bound).** 
Let $K$ be a field, let $N \ge 2$, and let $a_1, \dots, a_N \in K[n_1, \dots, n_r]$ have pairwise nonconstant differences. If $Q_1, \dots, Q_N \in K[t]$ are not all zero, have maximum degree $D_Q = \max_{Q_j \neq 0} \deg Q_j$ with $\charK(K) = 0$ or $\charK(K) > D_Q$, and satisfy $\sum_{j=1}^N Q_j(m + a_j(\mathbf{n})) = 0$ in $K[m, \mathbf{n}]$, then
\begin{equation}
  \deg Q_i \le \cB_i(a_1, \dots, a_N) \le \cB(a_1, \dots, a_N) \le N - 2 \qquad (1 \le i \le N).
\end{equation}

**Proof.** 
Embedding $K$ into $L = K(u_1, \dots, u_r)$ and setting $\tilde{a}_j(n) = a_j(u_1 n, \dots, u_r n) \in L[n]$ preserves every pairwise difference degree $\delta(i, j)$, and hence preserves the entire ultrametric tree $\cT$. For each node $C$ of $\cT$, fix a representative $j_0 \in C$, define $p_C(n) = \sum_{t > d_C} ([n^t] \tilde{a}_{j_0}) n^t$ if $|C| \ge 2$ and $p_{\{j_0\}} = \tilde{a}_{j_0}$, put $b_j(n) = \tilde{a}_j(n) - p_C(n)$ (so $\deg_n b_j \le d_C$), and form the centered cluster sum
\[
  \widetilde{S}_C(y, n) = \sum_{j \in C} Q_j\bigl(y + b_j(n)\bigr) \in L[y, n].
\]
Write $m_j = \deg Q_j$, $M_C = \max_{j \in C} m_j$, and for nonzero $F \in L[y, n]$ and $d \ge 0$, let $k_{\max}(F; d)$ denote the largest $y$-exponent $k$ such that $[n^a y^k] F \neq 0$ and $a + k d = \wt_d(F)$ for some $a \ge 0$ (extending $\wt_0(F) = \deg_n F$ on $L[y]$ so $k_{\max}(Q(y); 0) = \deg Q$). We prove by strong induction on $|C| \ge 1$ (assuming $\charK(L) = 0$ or $\charK(L) > M_C$) that every $i \in C$ obeys three invariants:
\begin{align}
  \text{if } \widetilde{S}_C = 0, &\quad\text{then } m_i \le \cB_i(C);  \\
  \text{if } \widetilde{S}_C \neq 0, &\quad\text{then } k_{\max}(\widetilde{S}_C; d_C) \ge m_i - \kappa_i(C);  \\
  \text{if } m_i > \cB_i(C), &\quad\text{then } \widetilde{S}_C \neq 0 \text{ and } \wt_{d_C}(\widetilde{S}_C) \ge m_i d_C - \Delta_i(C). 
\end{align}
When $|C| = 1$, we have $d_C = 0$ and $\widetilde{S}_{\{i\}} = Q_i(y)$, so~(eq:inv-1)--(eq:inv-3) hold trivially.

Assume $|C| \ge 2$ with splitting degree $D = d_C \ge 1$ and children $C_1, \dots, C_r$ ($r \ge 2$, $d_u < D$) indexed by pairwise distinct $\alpha_u = [n^D] b_j \in L$, and fix $i \in C_{u_0}$ with $m_i \ge 0$. For each $u$ and $j \in C_u$, writing $b_j^{(u)} = \tilde{a}_j - p_{C_u}$ for the child-centered shift gives $b_j = b_j^{(u)} + \alpha_u n^D + q_u(n)$ for a polynomial $q_u \in L[n]$ of degree less than $D$ independent of $j \in C_u$, whence
\[
  \widetilde{S}_C(y, n) = \sum_{u=1}^r \widetilde{S}_{C_u}\bigl(y + \alpha_u n^D + q_u(n), n\bigr).
\]
Set $U_{\mathrm{nz}} = \{ u : \widetilde{S}_{C_u} \neq 0 \}$. If $U_{\mathrm{nz}} = \emptyset$, then $\widetilde{S}_C = 0$ and~(eq:inv-1) on $C_{u_0}$ yields $m_i \le \cB_i(C_{u_0}) \le \cB_i(C)$. Suppose henceforth that $U_{\mathrm{nz}} \neq \emptyset$. For each $u \in U_{\mathrm{nz}}$, define $W_u = \wt_D(\widetilde{S}_{C_u})$,
\[
  R_u(T) = \sum_{\substack{k \ge 0 \\ W_u - k D \ge 0}} \bigl([n^{W_u - k D} y^k] \widetilde{S}_{C_u}\bigr)\, T^k \in L[T] \setminus \{0\},
\]
$k_{\min, u} = \min \{ k : [T^k] R_u \neq 0 \}$, and $D_u = \deg R_u \le M_{C_u}$. Put $W_* = \max_{u \in U_{\mathrm{nz}}} W_u$, $U_* = \{ u \in U_{\mathrm{nz}} : W_u = W_* \}$, $\widetilde{D} = \max_{u \in U_*} D_u$, $\delta_* = W_* - \widetilde{D} D \ge 0$, $R_{\mathrm{top}}(T) = \sum_{u \in U_*} R_u(T + \alpha_u)$, and $q = \deg^*(R_{\mathrm{top}})$. Because $\wt_D(q_u(n)) < D$, we have
\[
  \widetilde{S}_C(y, n) = \sum_{b=0}^{\widetilde{D}} \bigl([T^b] R_{\mathrm{top}}(T)\bigr)\, n^{W_* - b D} y^b + E_C(y, n), \qquad \wt_D(E_C) \le W_* - 1.
\]

We next extract three child-level bounds from the induction hypothesis on each $u \in U_{\mathrm{nz}}$ using $D > d_u$ and $\wt_{d_u}(\widetilde{S}_{C_u}) \le M_{C_u} d_u$. First, any monomial $n^a y^k$ maximizing $a + k D$ cannot lie below the maximal $y$-exponent maximizing $a + k d_u$, so $k_{\min, u} \ge k_{\max}(\widetilde{S}_{C_u}; d_u) \ge m_j - \kappa_j(C_u)$ for every $j \in C_u$. Second, for $k \in \{k_{\min, u}, D_u\}$, the monomial $n^{W_u - k D} y^k$ satisfies $(W_u - k D) + k d_u \le M_{C_u} d_u$, giving
\[
  W_u \le (M_{C_u} - k) d_u + k D \qquad (k \in \{k_{\min, u}, D_u\}).
\]
Third, whenever $j \in C_u$ satisfies $m_j > \cB_j(C_u)$, invariants~(eq:inv-2) and~(eq:inv-3) on $C_u$ give $u \in U_{\mathrm{nz}}$ and a monomial of $\widetilde{S}_{C_u}$ attaining $\wt_{d_u}(\widetilde{S}_{C_u}) \ge m_j d_u - \Delta_j(C_u)$ at $y$-exponent $k_{\max} \ge m_j - \kappa_j(C_u)$, whose $D$-weight is at least
\[
  W_u \ge \bigl(m_j d_u - \Delta_j(C_u)\bigr) + \bigl(m_j - \kappa_j(C_u)\bigr)(D - d_u) = m_j D - \Delta_j(C).
\]

Now specialize to $u \in U_*$, where $W_u = \widetilde{D} D + \delta_*$. Because $M_{C_u} - k_{\min, u} \le \kappa(C_u)$, the second child bound at $k = k_{\min, u}$ yields $(\widetilde{D} - k_{\min, u}) D \le \kappa(C_u) d_u - \delta_*$, that is, $\widetilde{D} - k_{\min, u} \le h_u(\delta_*)$. Rewriting the same bound as
\[
  (\widetilde{D} - k_{\min, u})(D - d_u) \le (M_{C_u} - \widetilde{D}) d_u - \delta_*
\]
and applying the third child bound to an index $j_u \in C_u$ with $m_{j_u} = M_{C_u}$ gives $M_{C_u} - \widetilde{D} \le \max\bigl(\cB(C_u) - \widetilde{D},\; \lfloor (\Delta_u^* + \delta_*)/D \rfloor\bigr)$, whence
\[
  0 \le \widetilde{D} - k_{\min, u} \le g_u(\delta_*, \widetilde{D}) \le h_u(\delta_*) \le h_u(0)
\]
and therefore $U_* \subseteq U(\delta_*, \widetilde{D}) \subseteq U(\delta_*)$.

We verify the direct bound $m_i - q \le \kappa_i^{\mathrm{dir}}(C)$. If $u_0 \notin U_{\mathrm{nz}}$, then~(eq:inv-1) on $C_{u_0}$ yields $m_i \le \cB_i(C_{u_0}) \le \kappa_i(C_{u_0}) \le \kappa_i^{\mathrm{dir}}(C) - 1 \le \kappa_i^{\mathrm{dir}}(C) + q$. If $u_0 \in U_{\mathrm{nz}}$, pick $u_1 = u_0$ when $u_0 \in U_*$, and pick any $u_1 \in U_*$ when $u_0 \notin U_*$; in the latter case,
\[
  \bigl(m_i - \kappa_i(C_{u_0})\bigr) D \le W_{u_0} < W_{u_1} \le \kappa(C_{u_1}) d_{u_1} + k_{\min, u_1} D
\]
forces $k_{\min, u_1} \ge m_i - \kappa_i(C_{u_0}) - h_{u_1}(0)$. Applying Lemma~(lem:hermite-hasse)~(eq:hermite-hasse) to $R_{\mathrm{top}}$ at ceiling $\widetilde{D} \le M_C$ gives
\[
  q \ge \widetilde{D} + 1 - \sum_{u \in U_*} (\widetilde{D} - k_{\min, u} + 1) \ge k_{\min, u_1} - \sum_{u \in U_* \setminus \{u_1\}} \bigl(h_u(0) + 1\bigr) \ge m_i - \kappa_i^{\mathrm{dir}}(C).
\]

To finish~(eq:inv-1), suppose $R_{\mathrm{top}} = 0$ (so $q = -1$). Then $m_i \le \kappa_i^{\mathrm{dir}}(C) - 1$ and $|U(\delta_*, \widetilde{D})| \ge |U_*| \ge 2$. Lemma~(lem:hermite-hasse)~(eq:hermite-hasse) at ceiling $\widetilde{D}$ yields
\[
  \widetilde{D} + 2 \le \sum_{u \in U_*} (\widetilde{D} - k_{\min, u} + 1) \le \sum_{u \in U(\delta_*, \widetilde{D})} \bigl(g_u(\delta_*, \widetilde{D}) + 1\bigr) \le |C|,
\]
so $\widetilde{D} \le |C| - 2$. Moreover, if $m_i > \cB_i(C_{u_0})$, then the third child bound gives $m_i D - \Delta_i(C) \le W_{u_0} \le \widetilde{D} D + \delta_* - \mathbf{1}_{u_0 \notin U(\delta_*, \widetilde{D})}$, whence
\[
  m_i \le \widetilde{D} + \left\lfloor \frac{\Delta_i(C) + \delta_* - \mathbf{1}_{u_0 \notin U(\delta_*, \widetilde{D})}}{D} \right\rfloor.
\]
Combining both branches gives $m_i \le \cB_i(C)$, proving~(eq:inv-1).

Finally, we verify~(eq:inv-2) and~(eq:inv-3). If $m_i \le \cB_i(C)$ and $\widetilde{S}_C \neq 0$, then $k_{\max}(\widetilde{S}_C; D) \ge 0 \ge m_i - \kappa_i(C)$ automatically. Assume instead that $m_i > \cB_i(C)$. By the preceding paragraph, $R_{\mathrm{top}} \neq 0$, so $0 \le q \le \widetilde{D}$, $\widetilde{S}_C \neq 0$, $\wt_D(\widetilde{S}_C) = W_* \ge W_{u_0} \ge m_i D - \Delta_i(C)$ (proving~(eq:inv-3)), and $k_{\max}(\widetilde{S}_C; D) = q$.

To bound $m_i - q$, separate $q = \widetilde{D}$ from $q < \widetilde{D}$. When $q = \widetilde{D}$, either $u_0 \in U_*$ (giving $q \ge k_{\min, u_0} \ge m_i - \kappa_i(C_{u_0})$) or $u_0 \notin U_*$; picking $u_1 \in U_*$ with $D_{u_1} = q$ in the latter case yields $m_i D - \Delta_i(C) \le W_{u_0} < W_{u_1} \le \kappa(C_{u_1}) d_{u_1} + q D$, whence
\[
  m_i - q \le \left\lfloor \frac{\Delta_i(C) + \kappa(C_{u_1}) d_{u_1} - 1}{D} \right\rfloor.
\]
When $q < \widetilde{D}$, we have $|U(\delta_*)| \ge |U_*| \ge 2$ and Lemma~(lem:hermite-hasse)~(eq:hermite-hasse) at ceiling $\widetilde{D}$ gives $\widetilde{D} - q \le \sum_{u \in U(\delta_*)} (h_u(\delta_*) + 1) - 1$; adding this to
\[
  m_i - \widetilde{D} \le \left\lfloor \frac{\Delta_i(C) + \delta_* - \mathbf{1}_{u_0 \notin U(\delta_*)}}{D} \right\rfloor
\]
yields $m_i - q \le \kappa_i(C)$, completing~(eq:inv-2).

At the root $C = \{1, \dots, N\}$, substituting $m = y - p_C(n)$ yields $\widetilde{S}_C = 0$, so~(eq:inv-1) proves the theorem.

Because polarized complexity can strictly exceed scalar algebraic complexity (Gupta~\cite[Theorem~1.4]{Gup26}), a polarized relation across $h$ independent samples cannot be bounded directly by $\cB_i$ alone. Adapting Gupta's tensor-functional subset-partition mechanism~\cite[Corollary~2.2]{Gup26}, we instead rule out a monomial $U_1^{r_1} \cdots U_h^{r_h}$ in $R_i$ by partitioning the remaining $N - 1$ shifts across the $h$ samples as $S_1 \sqcup \dots \sqcup S_h$: whenever $\cB_i(\{a_j : j \in S_l \cup \{i\}\}) \le r_l - 1$ for every $l$, Theorem~(thm:tree) furnishes a linear functional $\phi_l$ separating $P_i^{r_l}$ from the shifts in $S_l$, and the tensor functional $\phi_1 \otimes \cdots \otimes \phi_h$ annihilates every position $j \neq i$ while surviving on $R_i$.

**Theorem (Tensor-functional subset-partition upgrade to polarized complexity).** 
Let $K$ be a field of characteristic~$0$, let $a_1, \dots, a_N \in K[n_1, \dots, n_r]$ ($N \ge 2$) have pairwise nonconstant differences, and put $P_j(m, \mathbf{n}) = m + a_j(\mathbf{n})$. Fix $i \in \{1, \dots, N\}$ and define (with $\cB_i(\{a_i\}) = 0$)
\begin{multline*}
  \cB_i^{\mathrm{part}}(a_1, \dots, a_N)
  = \max \Biggl( \{0\} \cup \Biggl\{ \sum_{l=1}^h r_l : 1 \le h \le N - 1,\; r_1, \dots, r_h \in \Z_{\ge 1}, \\
  \text{and no partition } S_1 \sqcup \dots \sqcup S_h = \{1, \dots, N\} \setminus \{i\} \text{ satisfies} \\
  \cB_i\bigl(\{a_j : j \in S_l \cup \{i\}\}\bigr) \le r_l - 1 \text{ for all } 1 \le l \le h \Biggr\} \Biggr).
\end{multline*}

  
- For every integer $h \ge 1$, every polarized relation
  \begin{equation}
    \sum_{j=1}^N R_j\bigl(P_j(\mathbf{z}_1), \dots, P_j(\mathbf{z}_h)\bigr) = 0 \qquad \text{in } K[\mathbf{z}_1, \dots, \mathbf{z}_h],
  \end{equation}
  where $\mathbf{z}_l = (m_l, \mathbf{n}_l)$ are independent tuples of variables and $R_j \in (U_1 \cdots U_h)\allowbreak K[U_1, \dots, U_h]$, satisfies
  \[
    \deg_{\mathrm{tot}} R_i \le \cB_i^{\mathrm{part}}(a_1, \dots, a_N) \le N - 2,
  \]
  where $\deg_{\mathrm{tot}} R_i$ denotes the total degree of $R_i$ in $U_1, \dots, U_h$ (with $\deg_{\mathrm{tot}} 0 = -\infty$).
  
- Consequently, for every integer $\ell \ge 1$, every integral polynomial progression $\vec{P}(m, n) = (m, m + a_1(n), \dots, m + a_\ell(n))$ with $a_0 = 0, a_1, \dots, a_\ell \in \Q[n]$ pairwise distinct, $a_j(\Z) \subseteq \Z$, and $a_j(0) = 0$, and every position $0 \le i \le \ell$, setting $\cB_i(\vec{P}) = \cB_i(0, a_1, \dots, a_\ell)$ and $\cB_i^{\mathrm{part}}(\vec{P}) = \cB_i^{\mathrm{part}}(0, a_1, \dots, a_\ell)$, the prime-field Gowers-norm true complexity $\cT_i(\vec{P})$, totally ergodic Host--Kra complexity $\HK_i(\vec{P})$, and polarized complexity $\Pi_i(\vec{P})$ satisfy
  \begin{align*}
    \cW_i(\vec{P}) &= \cA_i(\vec{P}) \le \cB_i(\vec{P}) \le \ell - 1, \\
    \cT_i(\vec{P}) &= \HK_i(\vec{P}) = \Pi_i(\vec{P}) \le \cB_i^{\mathrm{part}}(\vec{P}) \le \ell - 1.
  \end{align*}

**Proof.** 
To see that $\cB_i^{\mathrm{part}} \le N - 2$, observe that whenever positive integers $r_1, \dots, r_h$ satisfy $\sum_{l=1}^h r_l \ge N - 1$, we can partition the $(N - 1)$-element set $\{1, \dots, N\} \setminus \{i\}$ into disjoint subsets $S_1 \sqcup \dots \sqcup S_h$ of sizes $|S_l| \le r_l$. By~(eq:tree-bound) of Theorem~(thm:tree), $\cB_i(\{a_j : j \in S_l \cup \{i\}\}) \le \max(0, |S_l| - 1) \le r_l - 1$ for every $l$, so no tuple with $\sum_{l=1}^h r_l \ge N - 1$ enters the maximum.

Now suppose that $R_i$ in~(eq:polarized-rel) contains a nonzero monomial $c U_1^{r_1} \cdots U_h^{r_h}$ with $c \in K^\times$ and $r_l \ge 1$, and put $B = \max_{j, l} \deg_{U_l} R_j$. Assume for contradiction that there exists a partition $\{1, \dots, N\} \setminus \{i\} = S_1 \sqcup \dots \sqcup S_h$ with $\cB_i(\{a_j : j \in S_l \cup \{i\}\}) \le r_l - 1$ for all $1 \le l \le h$. Inside the finite-dimensional space $V = \Span_K \{ P_j(\mathbf{z})^k : 1 \le j \le N,\; 0 \le k \le B \} \subseteq K[m, \mathbf{n}]$, consider for each $1 \le l \le h$ the vector $v_l = P_i(\mathbf{z})^{r_l}$ and the subspace
\[
  W_l = \Span_K\Bigl( \{1\} \cup \bigl\{ P_i(\mathbf{z})^k : 1 \le k \le B,\; k \neq r_l \bigr\} \cup \bigl\{ P_j(\mathbf{z})^k : j \in S_l,\; 1 \le k \le B \bigr\} \Bigr).
\]
We claim that $v_l \notin W_l$ for every $1 \le l \le h$. Indeed, if $v_l \in W_l$, moving all terms to one side produces a scalar relation $\sum_{j \in S_l \cup \{i\}} Q_j(P_j(\mathbf{z})) = 0$ with $[t^{r_l}] Q_i = 1$, hence $\deg Q_i \ge r_l \ge 1$. This is impossible when $S_l = \emptyset$ (as $P_i$ is nonconstant) and contradicts Theorem~(thm:tree)~(eq:tree-bound) on $S_l \cup \{i\}$ when $S_l \neq \emptyset$.

Therefore, there exist $K$-linear functionals $\phi_l : V \to K$ satisfying $\phi_l(v_l) = 1$ and $\phi_l(W_l) = \{0\}$. Under the identification $K[\mathbf{z}_1, \dots, \mathbf{z}_h] \cong \bigotimes_{l=1}^h K[\mathbf{z}_l]$, the tensor functional $\Phi = \phi_1 \otimes \cdots \otimes \phi_h$ annihilates $R_j(P_j(\mathbf{z}_1), \dots, P_j(\mathbf{z}_h))$ for every $j \neq i$ (because $j \in S_{l_*}$ for some $l_*$, and $\phi_{l_*}(P_j^e) = 0$ for all $0 \le e \le B$) while mapping $R_i(P_i(\mathbf{z}_1), \dots, P_i(\mathbf{z}_h))$ to $c \neq 0$, a contradiction. This proves~(a), and~(b) follows immediately from~(a), Theorem~(thm:tree), Kuca~\cite[Theorem~1.18]{Kuc23}, and Gupta~\cite[Theorem~1.2]{Gup26}.

Evaluating Definition~(def:tree) and Theorem~(thm:polarized) on concrete ultrametric degree trees immediately yields closed-form strict improvements over $\ell - 1$ on inhomogeneous families, including families whose complexity drops to~$1$ and therefore triggers Kuca's counting and popular-difference theorems.

**Corollary (Closed-form ultrametric families and dynamical consequences).** 
\leavevmode

  
- Let $\ell \ge 1$ and let $a_0, a_1, \dots, a_\ell \in K[n_1, \dots, n_r]$ satisfy $\deg a_0 < \deg a_1 < \cdots < \deg a_\ell$ with $\deg a_1 \ge 1$ (for example, $a_0 = 0$ and $1 \le \deg a_1 < \cdots < \deg a_\ell$). Then $\cB_i = \cB_i^{\mathrm{part}} = 0$ for every $0 \le i \le \ell$. In particular, for integral univariate progressions in $\Z[n]$ with $a_0 = 0$ and $a_j(0) = 0$, we have $\cW_i = \cA_i = \Pi_i = \cT_i = \HK_i = 0$ at every position.
  
- For any integral progression $\vec{P} = (m, m + a_1(n), \dots, m + a_4(n))$ of the form
  \[
    (a_1, a_2, a_3, a_4) = \bigl(n^d + r_1(n),\; 2n^d + r_2(n),\; n^e + r_3(n),\; 2n^e + r_4(n)\bigr)
  \]
  with $1 \le d < e < 2d$, $\deg r_{1, 2} < d$, $\deg r_{3, 4} < e$, and $r_j(0) = 0$ (for instance Kuca's $(0, n^2, 2n^2, n^3, 2n^3)$), we have $\cB_i(\vec{P}) = \cB_i^{\mathrm{part}}(\vec{P}) = 1$ for all $0 \le i \le 4$ (improving on $\ell - 1 = 3$). Consequently, $\cW_i = \cA_i = \Pi_i = \cT_i = \HK_i \le 1$, which triggers the $\Z/N\Z$ and totally ergodic counting, lower-bound, and popular-difference theorems of Kuca~\cite[Corollaries~1.14--1.15 and Theorem~1.16]{Kuc23}.
  
- Definition~(def:tree) and Theorem~(thm:polarized) yield exact position-wise complexities $\cT_i = \HK_i = \Pi_i = \cA_i = \cB_i = \cB_i^{\mathrm{part}}$ equal to $(2, 2, 2, 1)$ on $(0, n, 2n, n^2)$, $(1, 1, 1, 0)$ on $(0, n, 2n, n^3)$, and $(3, 3, 3, 3, 1)$ on $(0, n, 2n, 3n, n^3)$ (showing that $U^2$ and $\cZ_1$ control the $n^3$ position). Moreover, for every integral progression with pairwise distinct shifts of the form
  \[
    (0,\; n,\; 2n,\; n^3 + r_3(n),\; n^3 + n + r_4(n),\; n^3 + 2n + r_5(n))
  \]
  satisfying $\deg r_j \le 2$, $r_j(\Z) \subseteq \Z$, and $r_j(0) = 0$, we have $\cT_i = \HK_i = \Pi_i \le \cB_i^{\mathrm{part}} \le 2$ (compared with $\ell - 1 = 4$) at every position $0 \le i \le 5$.

**Proof.** 
For part~(a), inducting up the caterpillar clusters $C^{(k)} = \{0, \dots, k\}$ of splitting degree $e_k = \deg a_k$ gives $h_1(0) = \lfloor \kappa(C^{(k-1)}) e_{k-1} / e_k \rfloor = 0 = h_2(0)$, $\Delta_j(C^{(k)}) \le e_k - e_1 < e_k$, $\cB_j(C^{(k)}) = 0$, and $\kappa_j(C^{(k)}) \le 1$ for every $k \ge 1$. Since every subset also has pairwise distinct degrees (and shifting all polynomials by $-a_i$ preserves $\cT$), we have $\cB_i^{\mathrm{part}} = 0$.

For part~(b), the root at $D = e$ has children $C_1 = \{0, 1, 2\}$ ($d_1 = d$, $\cB(C_1) = 1$, $\kappa(C_1) = 2$, $\Delta_1^* = 2(e - d) < e$) and singletons $C_2 = \{3\}$, $C_3 = \{4\}$ ($d_2 = d_3 = 0$). Because $C_2$ and $C_3$ are singletons, $h_2(\delta) = h_3(\delta) = \lfloor -\delta/e \rfloor < 0$ for every $\delta \ge 1$, so $|U(\delta, \widetilde{D})| \le 1 < 2$ and no $\delta \ge 1$ enters the maximum in Definition~(def:tree).

Consequently, only $\delta = 0$ survives. Since $\lfloor \Delta_1^* / e \rfloor = 0$, any $\widetilde{D} \ge 1$ satisfies $\cB(C_1) - \widetilde{D} \le 0$ and therefore forces $g_1(0, \widetilde{D}) = g_2(0, \widetilde{D}) = g_3(0, \widetilde{D}) = 0$, giving $\widetilde{D} + 2 \le 3$, that is, $\widetilde{D} \le 1$. Because $\lfloor \Delta_i / e \rfloor = 0$ and $\kappa_i^{\mathrm{dir}} \ge 3$ for every $i$, this yields $\cB_i(\vec{P}) = 1$ for all $0 \le i \le 4$.

To prove $\cB_i^{\mathrm{part}}(\vec{P}) = 1$ in part~(b), we exhibit for each $i$ a two-part partition of $\{0, 1, 2, 3, 4\} \setminus \{i\}$ with $\cB_i = 0$ on both parts, ruling out every $h \ge 2$ tuple. When $i \in \{0, 1, 2\}$, pair each element of $\{0, 1, 2\} \setminus \{i\}$ with one element of $\{3, 4\}$: after subtracting $a_i$, each resulting triple has pairwise distinct degrees $(-\infty, d, e)$, so $\cB_i = 0$ on both parts by part~(a).

When $i \in \{3, 4\}$, take instead the $3 + 1$ partition $\{0, 1, 2\} \sqcup (\{3, 4\} \setminus \{i\})$. Here $\cB_i(\{3, 4\}) = 0$, while on $\{0, 1, 2, i\}$ (children $C_1 = \{0, 1, 2\}$ and $\{i\}$ at degree $e$) the same singleton exclusion forces $\delta = 0$, and for every $\widetilde{D} \ge 1$ we obtain $\sum_{u \in U(0, \widetilde{D})} (g_u(0, \widetilde{D}) + 1) \le 2 < \widetilde{D} + 2$, leaving only $\widetilde{D} = 0$ and yielding $\cB_i(\{0, 1, 2, i\}) = 0$.

For the first three families in part~(c), the explicit algebraic relations
\begin{align*}
  (m^2 + 2m) - 2(m + n)^2 + (m + 2n)^2 - 2(m + n^2) &= 0, \\
  m - 2(m + n) + (m + 2n) &= 0, \\
  (m^3 - 6m) - 3(m + n)^3 + 3(m + 2n)^3 - (m + 3n)^3 + 6(m + n^3) &= 0
\end{align*}
give lower bounds on $\cA_i$ matching $(2, 2, 2, 1)$, $(1, 1, 1, 0)$, and $(3, 3, 3, 3, 1)$, respectively. Matching upper bounds on $\cB_i$ and $\cB_i^{\mathrm{part}}$ follow directly from Definition~(def:tree) and Theorem~(thm:polarized): at $a_3 = n^2$ in $(0, n, 2n, n^2)$, $h_1(0) = 1$ gives $\kappa_3^{\mathrm{dir}} = 2$ and $\{0, 1, 2\} = \{0, 1\} \sqcup \{2\}$ kills $h \ge 2$; on $(0, n, 2n, n^3)$, $h_1(0) = 0$ gives $\cB_3 = 0$ and $\cB_i \le 1$ ($i \le 2$), while splitting $\{0, 1, 2, 3\} \setminus \{i\}$ into a distinct-degree pair plus a singleton kills $h \ge 2$; and at $a_4 = n^3$ in $(0, n, 2n, 3n, n^3)$, $h_1(0) = 1$ gives $\kappa_4^{\mathrm{dir}} = 2$ and $\{0, 1, 2, 3\} = \{0, 1\} \sqcup \{2, 3\}$ kills $h \ge 2$.

Finally, we verify $\cB_i \le 2$ on the $6$-term perturbation family in part~(c). At root degree $D = 3$, the children are $C_1 = \{0, 1, 2\}$ ($d_1 = 1$, $\cB(C_1) = 1$, $\kappa(C_1) = 2$, $\Delta_1^* = 4$) and $C_2 = \{3, 4, 5\}$ ($d_2 \in \{1, 2\}$, $\cB(C_2) \le 1$, $\kappa(C_2) \le 2$), giving $h_1(0) = \lfloor 2/3 \rfloor = 0$ and $h_2(0) = \lfloor \kappa(C_2) d_2 / 3 \rfloor \le 1$. If $i \in C_2$, then $\kappa_i^{\mathrm{dir}} = \kappa_i(C_2) + (h_1(0) + 1) \le 3$, so $\cB_i \le 2$; if $i \in C_1$ and $h_2(0) = 0$, then $\kappa_i^{\mathrm{dir}} = 3$, again giving $\cB_i \le 2$.

In the remaining case $i \in C_1$ with $h_2(0) = 1$ (so $d_2 = 2$, $\kappa(C_2) = 2$, $\cB(C_2) = 1$, $\Delta_2^* = 2$), the condition $|U(\delta, \widetilde{D})| \ge 2$ forces $h_1(\delta) \ge 0$, hence $\delta \in \{0, 1, 2\}$. Checking each value: at $\delta = 0$, $g_1(0, \widetilde{D}) = g_2(0, \widetilde{D}) = 0$ for $\widetilde{D} \ge 1$ force $\widetilde{D} = 0$ (candidate $\lfloor 4/3 \rfloor = 1$); at $\delta = 1$, $g_1(1, \widetilde{D}) = 0$ and $g_2(1, \widetilde{D}) \le 1$ force $\widetilde{D} \le 1$ (candidate at most $1 + \lfloor 5/3 \rfloor = 2$); and at $\delta = 2$, $h_1(2) = h_2(2) = 0$ force $\widetilde{D} = 0$ (candidate $\lfloor 6/3 \rfloor = 2$). Thus $\cB_i \le 2$ for every $0 \le i \le 5$.

To upgrade to $\cB_i^{\mathrm{part}} \le 2$, let $C_{u_0}$ be the child containing $i$ and $C_{u_1}$ the other child. Partitioning the $5$ indices of $(C_{u_0} \setminus \{i\}) \cup C_{u_1}$ into three subsets $S_1, S_2, S_3$ each taking at most one index from $C_{u_0} \setminus \{i\}$ and at most one from $C_{u_1}$ gives $\cB_i(S_l \cup \{i\}) = 0$ by part~(a), ruling out every $h \ge 3$ tuple.

For $h = 2$ with $r_1 + r_2 \ge 3$ (say $r_1 \ge 2$, $r_2 \ge 1$), take $S_2$ to be one such pair, giving $\cB_i(S_2 \cup \{i\}) = 0$. The complementary set $S_1 \cup \{i\}$ has two indices from $C_{u_0}$ and two from $C_{u_1}$, so its root at $D = 3$ has two $2$-element children of degrees at most~$2$; hence each child has $\kappa = 1$, $h_{\text{other}}(0) = 0$, and $\kappa_i^{\mathrm{dir}} = 2$, yielding $\cB_i(S_1 \cup \{i\}) \le 1 \le r_1 - 1$. Thus $\cB_i^{\mathrm{part}} \le 2$ for every $0 \le i \le 5$.

## Sharpness of thresholds and the bivariate non-separation boundary

Every hypothesis in Theorems~(thm:main) and~(thm:hilbert) and Lemma~(lem:monotonicity) is sharp, and leaving the transcendental-pivot class breaks all uniform bounds at $N = 3$. Two mechanisms underlie the positive constructions and obstructions below: in the integer cascade attaining the full degree profile~(eq:degree-profile) of Theorem~(thm:main)\,(b), cancelling the leading remainder $c_{k, k}(n) m^k$ via $(m + c_{k, k}(n))^{k + 1} - m^{k + 1}$ squares $c_{k, k}$ into the $m^{k - 1}$-coefficient, doubling the shift degree at every step; and for $N = 3$ variable-slope linear-in-$m$ forms $c_j(n) m + a_j(n)$, relations of degree $D \ge 3$ are blocked either by the polynomial Fermat equation $f_1^D + f_2^D + f_3^D = 0$ (ruled out by a Wronskian degree count, whereas $D = 2$ permits Pythagorean triples and $N = 4$ permits Euler's quartic) or by matching the three top $b$-coefficients, which locks the coefficients to the contradiction $1/6 = 1/8$.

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
      c_1(n) &= n^7 + n^5 - 2 n^3 + 3 n^2 + n, & c_2(n) &= n^6 - 3 n^5 - 2 n^4 + n^2 + 1, \\
      c_3(n) &= n^7 + n^5 - 2 n^3 - 3 n^2 + n, & c_4(n) &= n^6 + 3 n^5 - 2 n^4 + n^2 + 1
    \end{align*}
    satisfy $(c_1 m)^4 + (c_2 m)^4 - (c_3 m)^4 - (c_4 m)^4 = 0$, giving $N = 4$ and $D = 4 > N - 1 > N - 2$.
    
- By contrast, for $N = 3$ linear-in-$m$ forms $P_j(m, n) = c_j(n) m + a_j(n) \in K[m, n]$ ($c_j \neq 0$, $\charK(K) = 0$) satisfying $P_i - \lambda P_j \notin K$ for all $i \neq j$ and $\lambda \in K^\times$, every nonzero relation $\sum_{j=1}^3 Q_j(P_j(m, n)) = 0$ obeys the sharp bound $\max_{Q_j \neq 0} \deg Q_j \le 2$, attained by $-m^2 + (m + n)^2 - (2 n m + n^2) = 0$ and $((n^2 - 1) m)^2 + (2 n m)^2 - ((n^2 + 1) m)^2 = 0$.
  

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

At termination ($k = 0$), the relation $\sum_{j=0}^{D + 1} Q_j(m + a_j(n)) = 0$ holds in $\Z[m, n]$. Because $a_1 = n$, $a_2 = 2n$, and $\deg a_3 < \dots < \deg a_{D + 1}$ are strictly increasing powers of~$2$, the shifts $a_1, \dots, a_{D + 1}$ are essentially distinct and the degrees of $Q_0, \dots, Q_{D + 1}$ match $(D, D, D, D - 1, \dots, 1)$.

For part~(c)(iii), pass to an algebraic closure $\bar{K}$ (which preserves $P_i - \lambda P_j \notin \bar{K}$ for $\lambda \in \bar{K}^\times$) and assume for contradiction that $D = \max_{Q_j \neq 0} \deg Q_j \ge 3$. Putting $q_j = [t^D] Q_j \in \bar{K}$ and extracting $[m^D]$ gives $\sum_{j=1}^3 q_j c_j(n)^D = 0$.

If $q_1 q_2 q_3 \neq 0$, divide $q_j^{1/D} c_j$ by $g = \gcd(c_1, c_2, c_3)$ to obtain coprime polynomials $f_1, f_2, f_3 \in \bar{K}[n]$ with $f_1^D + f_2^D + f_3^D = 0$. If not all $f_j$ are constant, then their Wronskian
\[
  W = f_1^D (f_2^D)' - (f_1^D)' f_2^D = (f_1^D)' f_3^D - f_1^D (f_3^D)' = f_2^D (f_3^D)' - (f_2^D)' f_3^D
\]
is nonzero and divisible by $(f_1 f_2 f_3)^{D - 1}$, forcing
\[
  (D - 1) \sum_{j=1}^3 \deg f_j \le \deg W \le D\Bigl(\sum_{j=1}^3 \deg f_j - \max_j \deg f_j\Bigr) - 1,
\]
or equivalently $D \max_j \deg f_j \le \sum_{j=1}^3 \deg f_j - 1$, which is impossible for $D \ge 3$. Hence $c_j = \lambda_j g(n)$ with $\lambda_j \in \bar{K}^\times$, where Corollary~(cor:main)\,(b) with $b = g(n) m$ forces $D \le 1$, a contradiction.

If instead one leading coefficient vanishes, assume without loss of generality that $q_1, q_2 \neq 0$ and $\deg Q_3 \le D - 1$. Then $c_2 = \lambda c_1$ for some $\lambda \in \bar{K}^\times$. Rescaling $Q_1$ and $\widetilde{Q}_2(t) = Q_2(\lambda t)$ so that $[t^D] Q_1 = 1 = -[t^D] \widetilde{Q}_2$, and setting $b = c_1(n) m + a_2(n)/\lambda$, $a = a_1 - a_2/\lambda \notin \bar{K}$, $\gamma = c_3 / c_1 \in \bar{K}(n)^\times$, and $r_0 = a_3 - \gamma a_2/\lambda \in \bar{K}(n)$, we obtain
\[
  Q_1\bigl(b + a(n)\bigr) + \widetilde{Q}_2(b) = -Q_3\bigl(\gamma(n) b + r_0(n)\bigr) \qquad \text{in } \bar{K}(n)[b],
\]
where $\delta = \deg_n a \ge 1$. For any nonzero rational function $p/q \in \bar{K}(n)^\times$ ($p, q \in \bar{K}[n] \setminus \{0\}$), write $\deg_n(p/q) = \deg_n p - \deg_n q$ and $\lt(p/q) = \lt(p)/\lt(q) \in \bar{K}[n, n^{-1}]$, where $\lt(p)$ is the leading $n$-monomial of $p$. Since $[b^{D - 1}]$ on the left equals $D a(n)$ plus a constant in $\bar{K}$ and is therefore nonzero, we must have $\deg Q_3 = D - 1$. Completing the $(D - 1)$-th power writes $Q_3(t) = c (t - \tau)^{D - 1} + \sum_{k=0}^{D - 3} e_k (t - \tau)^k$ with $c \in \bar{K}^\times$; setting $r = r_0 - \tau$ and comparing leading $n$-monomials in the coefficients of $b^{D - 1}$ and $b^{D - 2}$ yields
\[
  -c \lt(\gamma)^{D - 1} = D \lt(a), \qquad -c (D - 1) \lt(\gamma)^{D - 2} \lt(r) = \binom{D}{2} \lt(a)^2,
\]
so $\deg_n \gamma = \frac{\delta}{D - 1} > 0$, $\lt(r) / \lt(\gamma) = \frac{1}{2} \lt(a)$, and $\deg_n r = \frac{D}{D - 1} \delta > 0$. Comparing leading $n$-monomials in $[b^{D - 3}]$ then forces
\[
  \binom{D}{3} \lt(a)^3 = -c \binom{D - 1}{2} \lt(\gamma)^{D - 3} \lt(r)^2 = \frac{D(D - 1)(D - 2)}{8} \lt(a)^3,
\]
yielding $\frac{1}{6} = \frac{1}{8}$, a contradiction.

## Verification and Acknowledgments

The language models Gemini 4 Carbon and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25361647>.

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

- **[L10]** A.~Leibman,
*Orbit of the diagonal in the power of a nilmanifold*,
Trans. Amer. Math. Soc. **362** (2010), no.~3, 1619--1658.

- **[McClendon]** D.~M.~McClendon,
*On the maximal Weyl complexity of families of four polynomials*,
preprint, <http://www.mcclendonmath.com/papers/fourpolynomials.pdf>.
