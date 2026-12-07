# Sharp affine-subspace statistics at every even count

Ting-Wei Chao

## Result

Choose an affine $d$-flat $F$ uniformly among the distinct affine $d$-dimensional subspaces of $\mathbb F_2^n$. Let $s=j2^k$, with $1\le k\le d\le n$ and $j$ a positive odd integer at most $2^{d-k}$. The maximum, over all point sets $A\subseteq\mathbb F_2^n$, of $\Pr[|A\cap F|=s]$ is exactly

$$
\frac{\prod_{i=k+1}^{d}(1-2^{-i})}
     {\prod_{i=0}^{d-k-1}(1-2^{i-n})}.
$$

A union of $j$ distinct parallel flats of codimension $d-k$ attains the maximum. The formula holds at each finite ambient dimension. For fixed $d,s$, the denominator tends to one as $n$ grows, giving the numerator as the limiting extremal probability.

The same fraction bounds the probability that the sum of **any integer weight** on $F$ has exact two-adic valuation $k$. One event here includes all odd integer multiples of $2^k$, positive and negative. A zero sum has infinite valuation.

## Understanding the proof

I’m interested in a more intuitive explanation of why unions of parallel flats attain the maximum. If you’d like to explore this question together or share an idea for a simpler proof, please email me at [twchao@mit.edu](mailto:twchao@mit.edu).

## Source and scope

The compared Lean theorem includes the two finite formulas in Theorem 1.1 of the companion paper. Equation (1) bounds the signed-weight valuation event. Equation (2) gives the exact maximum for each positive even intersection count. [Read *Sharp affine-subspace statistics at every even count* (PDF)](sharp-affine-subspace-statistics-at-every-even-count.pdf)

For each admissible $j$, `AffineEvenCounts.sharp_affine_statistics` also proves that there exist a surjective linear map $L\colon\mathbb F_2^n\to\mathbb F_2^{d-k}$ and a $j$-element set $T$ such that $A=L^{-1}(T)$ attains the maximum. Each fiber is a coset of $\ker L$, so this witness is a union of exactly $j$ distinct parallel flats of codimension $d-k$. The paper separately classifies all maximizing sets for $n\ge d+2$ in Theorem 1.2. [Lean statement](Lean/Challenge.lean#L65) · [Lean proof](Lean/Solution.lean#L142)

## Earlier results

Noga Alon, Maria Axenovich and John Goldwasser studied the same counting question for coordinate subcubes, obtained by fixing $n-d$ coordinates. For even $s=j2^k\le 2^{d-1}$ with $j$ odd, they gave $\prod_{i=k+1}^{d}(1-2^{-i})$ as a lower bound for the limiting maximum. In the affine problem the sample includes $d$-flats in every direction. [Alon–Axenovich–Goldwasser, Theorem 2, October 2024](https://arxiv.org/html/2410.20498v1#S1)

Zixuan Xu introduced the affine-flat statistic and computed the finite probability achieved by a union of $j$ parallel flats. Xu proved optimality at the half-size count $s=2^{d-1}$ for $d>1$, where the limiting maximum is $1-2^{-d}$, and conjectured that the construction is asymptotically optimal for each fixed $k\ge1$ as $d$ grows. [Xu, construction](https://arxiv.org/html/2604.13402v1#S2.SS1) · [Lemma 3.1](https://arxiv.org/html/2604.13402v1#S3.SS1) · [Conjecture 5.1](https://arxiv.org/html/2604.13402v1#S5.SS1)

Ting-Wei Chao, Zixuan Xu and Dmitrii Zakharov obtained the limiting estimate $\lambda^*(d,j2^k)=1-(1-2^{-(d-k)})2^{-k}+O(2^{-3k/2})$ for sufficiently large $k$. Theorem 1.1 of the companion paper proves that Xu’s construction attains the exact maximum for every positive even count and every finite $n\ge d$. [Chao–Xu–Zakharov, Proposition 1.1 and Theorem 1.2, July 2026](https://arxiv.org/html/2607.25920v1#S1)

## Formalization

All Lean sources are in the [Lean folder](Lean/). The finite normalization comes from sampling independent affine equations, and the lower bound comes from transverse intersections with parallel flats. For the upper bound, signed sums on affine flats give cube differences of a circle-valued polynomial. The proof uses a derivative induction for valuations at least two. At valuation one it uses the additional symmetry of that polynomial, estimates for binary cubics and quartics, and kernel-checked finite calculations on three and four binary coordinates. Some intermediate cubic estimates use alternative arguments developed during formalization.

The project pins Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). With Lean's toolchain manager installed, build from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
```

Palomar calls the file containing the statement to be audited the **Challenge**, and the file supplying its proof the **Solution**. Comparator checks that the proof establishes the stated theorem using its seven definitions. The Solution uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The manual **Palomar preflight** workflow runs the pinned registry pipeline on a pushed commit. [Comparator configuration](comparator.json) · [Palomar submission guide](https://palomar-registry.org/how-to-submit)

## Declaration of AI use

ChatGPT 6 Pro developed the mathematical arguments in this paper. Codex wrote the Lean statements and proofs. The author takes responsibility for this work.

## License

The original Lean source and project documentation are licensed under Creative Commons Attribution–NonCommercial–ShareAlike 4.0 International. Attribute the project to Ting-Wei Chao. The source manuscripts and third-party packages retain their respective licenses. [License text](LICENSE)
