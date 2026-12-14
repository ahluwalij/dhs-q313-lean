# A Rectangle-Free Bound by Column-Local Deletion (Lean 4)

[![Verify Lean 4 Proof](https://github.com/ahluwalij/dhs-q313-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/ahluwalij/dhs-q313-lean/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25208389.svg)](https://doi.org/10.5281/zenodo.25208389)

Machine-checked Lean 4 formalization and companion paper proving the upper bound asked in Question 3.13 of Damásdi, Héger, and Szőnyi (*The Zarankiewicz problem, cages, and geometries*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 56, 2013, p. 15) for every integer order $q \ge 5$:

$$z(q^2 + 1,\, q^2 + q + 1;\, 2, 2) \le (q^2 + 1)(q + 1).$$

Here $z(m, N; 2, 2)$ denotes the maximum number of ones in an $m \times N$ binary matrix containing no $2 \times 2$ all-ones submatrix (equivalently, the maximum edge count of a $C_4$-free bipartite graph with parts of sizes $m$ and $N$). The upper bound holds for every integer $q \ge 5$ without assuming the existence of a projective plane of order $q$. Whenever a projective plane of order $q$ exists (in particular, for every prime power $q \ge 5$), restricting its incidence matrix to any $q^2 + 1$ rows attains equality.

## Main Formalized Theorem

In [`lean/AllOrders.lean`](lean/AllOrders.lean):

```lean
theorem DHS.allOrders {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (bin : Binary A) (free : NoRectangle A)
    (q : ℤ) (hq : 5 ≤ q)
    (sz : (Fintype.card I : ℤ) = q * q + 1)
    (nz : (Fintype.card J : ℤ) = q * q + q + 1) :
    ∑ i, deg A i ≤ q * (q * q + q + 1) + 1
```

Note that $q(q^2 + q + 1) + 1 = (q^2 + 1)(q + 1)$.

- **0 `sorry`s**, no `native_decide`, no external SAT/SMT oracles.
- **Axioms:** `DHS.allOrders` depends exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay:** Verified with `lean -DwarningAsError=true` and independent kernel replay via `leanchecker --fresh`.

## Proof Overview

The proof applies row deletion twice:

1. **Global positive excess (`lean/General.lean`):** A weighted pair count over subsets of high-degree rows with low-degree rows deleted forces the total positive excess $R = \sum_{d_i > q+1} (d_i - (q+1))$ to satisfy $2R \le q - 2$.
2. **Column-local deletion (`lean/AllOrders.lean`):** Every column of size $q + 1$ has negative net row excess and therefore contains a low row, so the core $K$ of rows of degree at least $q + 1$ intersects every column in at most $q$ points. For each non-full column $c$, deleting only the low rows *outside* $c$ (retaining $S = K \cup c$) yields a signed local inequality bounding $r_c \le 2(q - |c|)$.
3. **Exceptional columns and concentration (`lean/AllOrders.lean`):** Summing the local bound across all original columns forces at least $q + 5 + \sum_i e_i^2$ exceptional columns (size $q + 1$, net excess $-1$, each missing exactly one other column). This forces every high row to have degree $q + 2$ and concentrates all high rows onto the union of a single column pair $(C, D)$ with $|H \cap C| \le 2$.
4. **Contradiction in the fixed core (`lean/AllOrders.lean`):** Counting high-row incidences inside the core $K$ gives $h(q + 2) \le q(h - 1) - 2 + 3h$, forcing $h \ge q + 2$, which contradicts $2h = 2R \le q - 2$.

## Repository Structure

| Path | Description |
|---|---|
| [`lean/DHS.lean`](lean/DHS.lean) | Core definitions (`Binary`, `NoRectangle`, `deg`, `hit`, `LinearRows`), basic pair counts, and exact order-5 strip theorem (`DHS.exact_strip`). |
| [`lean/General.lean`](lean/General.lean) | Weighted row-deletion excess bound (`DHS.surplus`: $2R \le q - 2$), accounting lemmas, small orders $5 \le q \le 9$ (`DHS.smallOrders`), and the scalar-relaxation obstruction at $q \ge 10$ (`DHS.scalarBoundary`). |
| [`lean/AllOrders.lean`](lean/AllOrders.lean) | Column-local deletion (`Near.localNet`, `Near.pointwise`), exceptional column concentration (`Near.numerous`, `Near.concentration`), core incidence contradiction (`Near.collisions`), and the main theorem `DHS.allOrders`. |
| [`paper/dhs-q313.tex`](paper/dhs-q313.tex) | Self-contained LaTeX manuscript corresponding directly to the Lean 4 formalization. |

## Verification

Requires [elan](https://github.com/leanprover/elan) (toolchain `leanprover/lean4:v4.33.1`).

```bash
lake exe cache get
lake build
lake env leanchecker --fresh AllOrders
```

CI runs `lake build`, verifies zero warnings with `-DwarningAsError=true`, checks that `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`, and executes `lake env leanchecker --fresh AllOrders`.

## Citation

If you reference the proof or formalization, please cite:

```bibtex
@misc{Ahluwalia2026DHS313,
  author    = {Jasdeep Ahluwalia},
  title     = {A rectangle-free bound by column-local deletion (Lean 4 formalization and preprint)},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25208389},
  url       = {https://doi.org/10.5281/zenodo.25208389}
}
```

## License

MIT License — see [`LICENSE`](LICENSE).
