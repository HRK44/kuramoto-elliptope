# The Kuramoto–Elliptope Theorem

Why would the number **0.692907706369586…** also appear in an algorithm that rounds incomplete correlation matrices?

On a sufficiently dense graph, each strict local minimum of the Kuramoto energy, up to rotation and reflection, gives exactly $2^{n-1}$ attracting fixed points of a correlation rounding algorithm. The correspondence works in both directions. This transfers a sharp minimum-degree threshold from one problem to the other.

**[Read the seven-page proof](paper/Graph_Elliptope_Theorem.pdf)** · **[Theorem 1 in Lean](Elliptope/EdgeClassification.lean)** · [Verify the proof](#verify-the-proof) · [Shareable figure](figures/Threshold_Tweet.png)

> **Verification status.** Lean 4 checks all of Theorem 1, including the analytical arguments, with no additional axioms. [Corollary 2](Elliptope/Threshold.lean) is conditional on the two circle results cited in the paper. Lean checks the deduction from those hypotheses and certifies the [36 digits of the algebraic constant](Elliptope/Constant.lean). The external circle proofs are outside this build.

![The Kuramoto–Elliptope Theorem links phase minima to attracting correlations through a half-angle formula. With the two circle bounds, the sharp degree threshold is 0.692907706369586…](figures/Threshold_Tweet.png)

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

## Theorem 1 · Classification of attracting fixed points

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

## Corollary 2 · Sharp degree threshold

Assuming the strict lower examples and the upper theorem of K. P. O’Keeffe, the classification gives

$$
\sup_{G\text{ admitting a noncut attractor}}\frac{\delta(G)}{|V(G)|-1}
=\frac{4+2q}{7+q}
=0.692907706369586363651332687948269763\ldots
$$

Here $q$ is the unique positive root of

$$
9q^8+72q^7+288q^6+448q^5+470q^4+88q^3-208q^2-128q-15=0.
$$

The fraction $11/16$ is a sufficient condition for the correspondence. Under the two circle hypotheses, at or above the algebraic threshold all attracting fixed points are cuts. Every smaller guarantee has arbitrarily large counterexamples. This statement concerns local attraction. Convergence from an arbitrary initialization is a separate question.

## Verify the proof

Install [elan](https://github.com/leanprover/elan), Git and Make. [lean-toolchain](lean-toolchain) pins Lean 4.24.0 and [lake-manifest.json](lake-manifest.json) pins mathlib and its dependencies. From a fresh checkout run

```sh
git clone https://github.com/HRK44/kuramoto-elliptope.git
cd kuramoto-elliptope
make cache
make verify
```

`make cache` retrieves the compiled mathlib dependencies. `make verify` builds the entire Lean project with warnings treated as errors, then runs [the kernel replay and axiom audit](checks/Replay.lean). The [entry module](Elliptope.lean) prints the axiom dependencies of the main results. They use only `propext`, `Classical.choice` and `Quot.sound`. The two circle inputs are arguments of `corollary2`, visible in its statement.

The replay starts with the pinned external dependencies, then checks the project declarations in a fresh Lean environment. It includes private proofs and generated lemmas. Lean skips two compiler-generated runtime implementations for sign encoding, `bits._unsafe_rec` and `pack._unsafe_rec`. Their logical definitions and proofs are checked.

### Where to start reading

The named theorem is [`Elliptope.kuramoto_elliptope`](Elliptope/EdgeClassification.lean). It has the same statement as `Elliptope.theorem1_edges`. To inspect it in Lean after building, use

```lean
import Elliptope

#check Elliptope.kuramoto_elliptope
#print axioms Elliptope.kuramoto_elliptope
```

| Claim | Lean source |
| --- | --- |
| The full statement with one coordinate per undirected edge and ordinary dot products | [EdgeClassification.lean](Elliptope/EdgeClassification.lean) · `theorem1_edges` |
| The classification in symmetric matrix coordinates | [Classification.lean](Elliptope/Classification.lean) · `theorem1` |
| Attraction for every tie choice and equivalence to strict local maximality | [Iteration.lean](Elliptope/Iteration.lean), [Attraction.lean](Elliptope/Attraction.lean), [Edges.lean](Elliptope/Edges.lean) |
| Finitely many stationary values | [Critical.lean](Elliptope/Critical.lean), [Support.lean](Elliptope/Support.lean) |
| First and second variations, fourth moments and rank at most two | [Variation.lean](Elliptope/Variation.lean), [Hessian.lean](Elliptope/Hessian.lean), [Moment.lean](Elliptope/Moment.lean), [Rayleigh.lean](Elliptope/Rayleigh.lean), [Rank.lean](Elliptope/Rank.lean) |
| Stability under perturbations outside the plane and uniqueness among all completions | [Transverse.lean](Elliptope/Transverse.lean), [Lift.lean](Elliptope/Lift.lean), [Unique.lean](Elliptope/Unique.lean), [Completion.lean](Elliptope/Completion.lean) |
| Phase symmetries, exact sign count and synchronized orbit | [Angles.lean](Elliptope/Angles.lean), [PhaseTopology.lean](Elliptope/PhaseTopology.lean), [Connectivity.lean](Elliptope/Connectivity.lean), [Synchrony.lean](Elliptope/Synchrony.lean) |
| Existence of a noncut attractor iff a strict nonsynchronous minimum exists on the same dense graph | [Threshold.lean](Elliptope/Threshold.lean) · `noncut_iff` |
| Unique positive root, rational bounds and conditional sharpness | [Constant.lean](Elliptope/Constant.lean), [Density.lean](Elliptope/Density.lean), [Threshold.lean](Elliptope/Threshold.lean) · `corollary2` |

The internal graph mask has ones on the diagonal. Each row sum is the vertex degree plus one. The masked score equals $n+2\langle x,y\rangle$, and the ordered-pair energy equals $2V_G$. [Edges.lean](Elliptope/Edges.lean) proves that restriction to undirected edges preserves distances on the feasible set and every maximizing step. [Energy.lean](Elliptope/Energy.lean) proves that the strict minima agree.

The formal proof takes two different routes from the written proof. In §1 an ultrapower and a derivation give finiteness of stationary values, which isolates a strict maximum among fixed points. In §8 a direct inequality controls perturbations out of the plane. Compactness then passes strict maximality from factors to correlation matrices.

### Additional checks

The original [scalar rank certificates](lean/RankCertificates.lean) and [sign count](lean/SignPatterns.lean) are imported by the full proof. They also run independently with Lean's standard library. To run them alongside the [rational threshold calculation](checks/threshold.py) and [symbolic rank checks](checks/check_rank_reduction.py), use Python 3.10 or newer and run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make check
```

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
- T.-C. Huang, [A formally verified proof of the critical connectivity of Kuramoto networks](https://github.com/tch-netizen/kuramoto-critical-connectivity). This separate project covers the Kuramoto problem. Its Lean proof applies to the circle threshold. The graph-elliptope classification is proved here independently of the numerical circle threshold.

The paper and formalization were prepared with assistance from OpenAI Codex. Independent review is welcome, especially of the correspondence between the mathematical definitions and their Lean statements.
