# Sharp affine-subspace statistics at every even count

ChatGPT 6 Pro developed the mathematical arguments in the source manuscripts. Ting-Wei Chao is the credited manuscript author, directed the Lean formalization, and is its responsible maintainer. Codex wrote the Lean statements and proofs.

## Result

Choose an affine $d$-flat $F$ uniformly among the distinct affine $d$-dimensional subspaces of $\mathbb F_2^n$. Let $s=j2^k$, with $1\le k\le d\le n$ and $j$ a positive odd integer at most $2^{d-k}$. The maximum, over all point sets $A\subseteq\mathbb F_2^n$, of $\Pr[|A\cap F|=s]$ is exactly

$$
\frac{\prod_{i=k+1}^{d}(1-2^{-i})}
     {\prod_{i=0}^{d-k-1}(1-2^{i-n})}.
$$

A union of $j$ distinct parallel flats of codimension $d-k$ attains the maximum. The formula holds at each finite ambient dimension. For fixed $d,s$, the denominator tends to one as $n$ grows, giving the numerator as the limiting extremal probability.

The same fraction bounds the probability that the sum of **any integer weight** on $F$ has exact two-adic valuation $k$. One event here includes all odd integer multiples of $2^k$, positive and negative. A zero sum has infinite valuation.

## Source and scope

The three statements in [Challenge.lean](Challenge.lean) come from two manuscripts by Ting-Wei Chao.

| Source | Statement | Proved declaration in `AffineSixteen` |
|---|---|---|
| Ting-Wei Chao, *Sharp affine-subspace statistics at every even count*, Theorem 1.1(1), p. 1 | Signed-weight valuation bound | `signed_valuation_upper_bound` |
| Same manuscript, Theorem 1.1(2), p. 2 | Exact finite maximum and attainment at every positive even count | `even_count_exact` |
| Ting-Wei Chao, *Affine intersections divisible by sixteen*, Theorem 1.1 | Finite upper bound for a count divisible by sixteen, in the note's codimension-product form | `affine_intersection_upper_bound` |

Theorem 1.2 of *Sharp affine-subspace statistics at every even count* classifies all extremizers when $n\ge d+2$. That classification is outside the three recorded statements. The limiting formula above follows from the finite maximum.

## Earlier results

Zixuan Xu introduced the affine-flat statistic and determined the order of the deficit for even counts in the large-$d$ regime. Xu's Lemma 3.1 already gives the exact finite answer for the half-size count $s=2^{d-1}$ when $d>1$, and Theorem 1.4 gives its limit $1-2^{-d}$. [Xu, Theorems 1.1 and 1.4 and Lemma 3.1, April 2026](https://arxiv.org/html/2604.13402v1#S1)

Ting-Wei Chao, Zixuan Xu and Dmitrii Zakharov counted the flats transverse to the parallel-flat construction. For sufficiently large $k$ they obtained the limiting estimate $\lambda^*(d,j2^k)=1-(1-2^{-(d-k)})2^{-k}+O(2^{-3k/2})$. The all-even theorem gives a matching finite upper bound for that construction at every $n\ge d$ and every $k\ge1$. It determines the exact individual-count statistic throughout the even range. [Chao–Xu–Zakharov, Proposition 1.1, Theorem 1.2 and §2.1, July 2026](https://arxiv.org/html/2607.25920v1#S1)

## Formalization

[Solution.lean](Solution.lean) contains the three public proofs. The finite normalization comes from sampling independent affine equations, and the lower bound comes from transverse intersections with parallel flats. For the upper bound, signed sums on affine flats give cube differences of a circle-valued polynomial. The proof uses a derivative induction for valuations at least two. At valuation one it uses the additional symmetry of that polynomial, estimates for binary cubics and quartics, and kernel-checked finite calculations on at most four binary coordinates for the relevant small-coordinate cases. Some intermediate cubic estimates use alternative arguments developed during formalization.

The project pins Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). With Lean's toolchain manager installed, build from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
```

[comparator.json](comparator.json) names the three theorems and seven definitions. Each theorem in the independent Challenge has an intentional proof placeholder. The Solution proofs use ordinary Lean foundations, permitting `propext`, `Classical.choice` and `Quot.sound`. The manual **Palomar preflight** workflow runs the pinned registry pipeline on a pushed commit. [Palomar submission guide](https://palomar-registry.org/how-to-submit)

## License

The original Lean source and project documentation are licensed under Creative Commons Attribution–NonCommercial–ShareAlike 4.0 International. Attribute the project to Ting-Wei Chao. The source manuscripts and third-party packages retain their respective licenses. [License text](LICENSE)
