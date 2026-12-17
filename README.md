# From Kuramoto oscillators to correlation matrices

Why would the number **0.692907706369586…** also appear in an algorithm that rounds incomplete correlation matrices?

This repository proposes a correspondence between two problems on the same graph. It predicts that the minimum-degree threshold for eliminating nonsynchronous local energy minima is exactly the threshold for eliminating fractional attracting fixed points in correlation rounding.

**[Read the seven-page proof](paper/Graph_Elliptope_Theorem.pdf)** · [Lean lemmas](lean/) · [Symbolic checks](checks/) · [Shareable figure](figures/Threshold_Tweet.png)

> **Verification status.** This is a proposed proof prepared with assistance from OpenAI Codex. Independent review is welcome. Lean checks two parts of the argument. The complete classification and its analytical steps remain a written proof. The sharp numerical corollary uses the external Kuramoto results listed below.

![The same minimum-degree threshold enforces synchrony and leaves only plus or minus one correlations at attracting fixed points.](figures/Threshold_Tweet.png)

## The rounding problem

Let $G=(V,E)$ be a finite simple graph on $n\ge 2$ labeled vertices. Keep only the correlations on its edges. They are feasible when they extend to a real positive semidefinite matrix with unit diagonal. This convex set is the graph elliptope

$$
K=\{ (C_{ij})_{ij\in E} : C=C^\top\succeq 0,\ C_{ii}=1 \}.
$$

Starting at $x\in K$, repeatedly choose any maximizer

$$
x_{k+1}\in\operatorname*{argmax}_{y\in K}\langle x_k,y\rangle.
$$

A fixed point **attracts** if every sufficiently close feasible start converges to it for every way of resolving ties. A **cut** is a vector with entries $s_i s_j$ for signs $s_i\in\{-1,1\}$. Felzenszwalb, Klivans and Paul proved that exactly the cuts attract on complete graphs. What happens when some pairs are missing?

## Proposed theorem

Write $\delta$ for the minimum degree. If $(\delta+1)/n\ge 11/16$, every attracting fixed point has a **unique correlation matrix completion of rank at most two**. All such points are given by

$$
x_{ij}=s_i s_j\cos\left(\frac{\theta_i-\theta_j}{2}\right)
$$

where $\theta$ is a strict local minimum, modulo common rotations and reflections, of the homogeneous Kuramoto energy

$$
V_G(\theta)=\sum_{\{i,j\}\in E}\left(1-\cos(\theta_i-\theta_j)\right).
$$

Each orbit gives exactly $2^{n-1}$ distinct attracting points. Different orbits give disjoint sets. The synchronized orbit gives precisely the cuts.

The proof has three main steps. Attraction is equivalent to strict local maximality of squared norm on the graph elliptope. Two estimates on the Gram factors force every local maximum into a plane. A transverse second-variation bound shows that planar maxima persist when all higher-dimensional perturbations are allowed. Only then does angle doubling identify the circle energy.

## Sharp numerical corollary

Using the strict lower examples and the upper theorem of K. P. O’Keeffe, the proposed classification gives

$$
\sup_{G\text{ admitting a noncut attractor}}\frac{\delta(G)}{|V(G)|-1}
=\frac{4+2q}{7+q}
=0.692907706369586363651332687948269763\ldots
$$

Here $q$ is the unique positive root of

$$
9q^8+72q^7+288q^6+448q^5+470q^4+88q^3-208q^2-128q-15=0.
$$

The fraction $11/16$ is a sufficient condition for the correspondence. The larger algebraic number is the sharp worst-case threshold for excluding fractional attractors. Above it all attracting fixed points are cuts. For every smaller proposed guarantee there are arbitrarily large counterexamples. This statement concerns local attraction. Convergence from an arbitrary initialization is a separate question.

## Reproduce the checks

Use Python 3.10 or newer and Lean 4.24.0. The Lean files import only `Std`. An [elan](https://github.com/leanprover/elan) installation can read the pinned [lean-toolchain](lean-toolchain).

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make check
```

The equivalent commands without Make are

```sh
lean -DwarningAsError=true lean/RankCertificates.lean
lean -DwarningAsError=true lean/SignPatterns.lean
python checks/threshold.py
python checks/check_rank_reduction.py
```

| File | What it checks |
| --- | --- |
| [RankCertificates.lean](lean/RankCertificates.lean) | Sections 6–7. Given the scalar inequalities derived in the paper, the rank-three and higher-rank cases each lead to a contradiction. |
| [SignPatterns.lean](lean/SignPatterns.lean) | Section 10. Assuming the nonzero-edge graph is connected, there are exactly $2^{n-1}$ distinct edge sign patterns after identifying a common vertex sign flip. |
| [threshold.py](checks/threshold.py) | Isolates the root with rational arithmetic, certifies 36 decimal places of the threshold and checks the seven limiting degrees. |
| [check_rank_reduction.py](checks/check_rank_reduction.py) | Checks the symmetric-basis calculation in dimensions 2–7, symbolic moment and rank bounds, and the transverse second variation. |

The Lean files print their axiom dependencies. The analytical derivation of the bounds, the rank-to-plane reduction as a whole, the projection to edge correlations, and the stability arguments remain open to independent checking. This repository does not rerun the external Kuramoto certificates.

## Supporting material

- [Earlier six-page note](notes/Correlation_Threshold.pdf) includes a five-cycle example and applications to nematic directors and noiseless chordal rotation averaging. Use the [main paper](paper/Graph_Elliptope_Theorem.pdf) for the full classification.
- [Seven-cluster illustration](figures/seven-clusters.html) can be downloaded and opened locally. It illustrates the limiting graph construction used for the lower bound.
- [Two circles and twenty tosses](notes/Two_Circles_and_Twenty_Tosses.pdf) and [its code](checks/verify_692907.py) record earlier constructions derived from the polynomial. They are separate from the graph theorem. Run `make extras` to check them.
- [Vector figure](figures/Threshold_Tweet.pdf) and [rendering sources](source/README.md) accompany the PDFs and PNG.

## Sources and provenance

The starting question was inspired by [Steven Strogatz’s post](https://x.com/stevenstrogatz/status/2133345851695096128).

- P. Felzenszwalb, C. Klivans and A. Paul, [Iterated Linear Optimization](https://cs.brown.edu/people/pfelzens/papers/iterated.pdf), Definition 6 and Theorem 20.
- L. Eriksson, [The Jordan–Dyson Synchronization Dichotomy](https://airr.science/papers/ARR-2026-6YSRCP21FJ9MQ8WP/), especially Open Problem 7.1. The present argument concerns lines.
- K. P. O’Keeffe, [Beyond 11/16](https://arxiv.org/abs/2610.21271v2), Theorem 1 on strict nonsynchronous examples, and [The critical connectivity of Kuramoto networks](https://arxiv.org/abs/2612.25900v1), Theorem 1(a) on the matching upper bound.
- T.-C. Huang, [A formally verified proof of the critical connectivity of Kuramoto networks](https://github.com/tch-netizen/kuramoto-critical-connectivity). This separate project covers the Kuramoto problem. Its Lean proof applies to the circle threshold. The graph-elliptope extension is proposed here.

Please report any gap with the section number and the specific inference in question.
