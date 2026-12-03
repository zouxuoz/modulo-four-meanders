<img src="assets/icon.svg" width="64" height="64" alt="">

# Closed, open, and semi-meanders modulo 4

<details>
<summary><strong>AI assistance disclosure</strong></summary>

This project was developed with assistance from AI systems: GPT-6.2 Astra Ultra was used for proof discovery and Lean 4 formalization of the Exterior-Arch Rainbow Fold and the open-meander cut-reduction and exterior-weight theorems; GPT-6.2 Sol Ultra was used for independent mathematical auditing and Lean 4 formalization of the open-meander minimal octic, exact 2-kernels, and cubic support bounds; Claude Opus 5.5 was used for independent cross-provider auditing and manuscript refereeing; and Gemini 4 Neon was used for the empirical discovery of the modulo-4 closed forms, coordination, blueprint and paper construction, and verification.

Every definition, lemma, proposition, and theorem in this repository and monograph is formalized unconditionally end-to-end in Lean 4 with Mathlib from the raw combinatorial definitions, with zero `sorry` placeholders and zero axioms beyond standard Lean foundations (`propext`, `Classical.choice`, and `Quot.sound`). The complete Lean 4 formalization repository is publicly available at <https://github.com/zouxuoz/modulo-four-meanders>.

The author directed the project and takes full responsibility for the correctness of all definitions, claims, proofs, artifacts, and presentation.

</details>

A self-contained Lean 4 formalization and LaTeX monograph determining the exact
residues modulo 4 of all three classical meander families: **closed meanders**
$\mathrm{Closed}(n)$ (OEIS A005315), **semi-meanders** $\mathrm{Semi}(N)$
(OEIS A000682), and **open meanders** $\mathrm{Open}(N)$ (OEIS A005316).
Modulo 4, all three collapse to explicit 2-automatic sequences computable in
$O(\log N)$ bit operations.

| Family | Exact 2-kernel | Minimal degree over $`\mathbb{F}_2(x)`$ | Nonzero residues up to $X$ |
| --- | :---: | :---: | :---: |
| **Closed** $\mathrm{Closed}(n) \bmod 4$ | 9 | 4 (odd high bit) | $O((\log X)^2)$ |
| **Semi** $\mathrm{Semi}(N) \bmod 4$ | 14 | 4 (odd high bit) | $O((\log X)^2)$ |
| **Open** $\mathrm{Open}(N) \bmod 4$ | 18 (high 15, low 3) | 8 (full high bit) | $\Theta((\log X)^3)$ |

## Main results

### 1. Odd meander shift congruence

For every $m \ge 3$,

```math
\mathrm{Semi}(2m+1) \equiv \mathrm{Closed}(2m-1) \pmod 4,
```

proved via an explicit fixed-point-free involution (*Exterior-Arch Rainbow Fold*) on marked slit-disk diagrams ([`RainbowFold.lean`](ModuloFourMeanders/Mod4/RainbowFold.lean)).

### 2. $O(\log N)$ closed forms for all three families

All three residue sequences reduce to elementary bit tests on powers of 2 and the odd part $\mathrm{odd}(j)$ ([`ClosedForms.lean`](ModuloFourMeanders/Mod4/ClosedForms.lean), [`OpenClosedForm.lean`](ModuloFourMeanders/Mod4/OpenClosedForm.lean)):

- **Closed & Semi:** Completely determined from the shift congruence together with even-order symmetry bridges.
- **Open:** Satisfies $\mathrm{Open}(2m-1) = \mathrm{Closed}(m)$ and $\mathrm{Open}(N) \equiv 1 \pmod 2$ iff $N$ is a power of 2; crossings $\equiv 0 \pmod 4$ follow from an all-order exterior-arch weight theorem ([`OpenWeight.lean`](ModuloFourMeanders/Mod4/OpenWeight.lean)).

<details>
<summary>Full piecewise closed-form formulas</summary>

Let $P(j) = 1$ if $j$ is a power of 2 (else $0$), $\mathrm{odd}(j)$ be the odd part of $j \ge 1$, and $D(j) = P(\mathrm{odd}(j) + 1)$ for $j \ge 1$ ($D(0) = 0$).

| Family | Order | Residue mod 4 |
| --- | --- | --- |
| **Closed** | $n = 1$ | $1$ |
| | $n = 2m$, $m \ge 1$ | $2 P(2m)$ |
| | $n = 2m + 1$, $m = 4j + r \ge 1$ | $2 D(j)$ ($`r \in \{0, 1\}`$), $2 P(j+1)$ ($r = 2$), $0$ ($r = 3$) |
| **Semi** | $N = 1, \dots, 6$ | $1, 1, 2, 0, 2, 0$ |
| | $N \ge 7$, $j = \lfloor N/8 \rfloor$, by $N \bmod 8$ | $2 P(N)$ ($0$), $0$ ($1$), $2 P(N-2)$ ($2$), $2 D(j)$ ($3..6$), $2 P(N+1)$ ($7$) |
| **Open** | $N = 2m - 1$, $m \ge 1$ | $\mathrm{Closed}(m)$ |
| | $N = 2$ | $1$ |
| | $N = 2m$, odd $m \ge 3$ | $\mathrm{Closed}(m) + 2 P(m+1)$ |
| | $N = 4h$, $h \ge 1$, $`t = \mathrm{odd}(h)`$ | $`P(h) + 2 h_0(h)`$, where $`h_0(h) \in \{0, 1\}`$ satisfies<br>$`h_0(h) \equiv \mathbf{1}[t = 1, h \neq 2] + \mathbf{1}[t \equiv 1 \bmod 4] D(\lfloor t/4 \rfloor)`$<br>$`+ \mathbf{1}[h = t \ge 3] P(h+1) \pmod 2`$ |

</details>

### 3. Minimal algebraic equations over $`\mathbb{F}_2(x)`$

- **Closed & Semi (degree 4):** The odd half-residue series $B(z)$ for $\mathrm{Semi}(2m+1)$ (and $K(z)$ for $\mathrm{Closed}(2m+1)$, via $B = zK + z + z^2$) is the unique root with $[z]B = 1$ of the irreducible quartic ([`QuarticAndDensity.lean`](ModuloFourMeanders/Corollaries/QuarticAndDensity.lean)):

```math
B^4 + (z + z^2 + z^4) B^2 + (z^2 + z^3) B + z^5 + z^6 + z^8 = 0.
```

- **Open (degree 8):** The low-bit series solves $L^2 + L = x$, while the full high-bit series satisfies an explicit primitive irreducible degree-8 polynomial over $`\mathbb{F}_2[x]`$ and $`\mathbb{F}_2(x)`$ (and its odd section an irreducible quartic) ([`OpenAlgebraAndDensity.lean`](ModuloFourMeanders/Corollaries/OpenAlgebraAndDensity.lean)).

### 4. Exact 2-kernels and zero natural density

Every family has natural density zero modulo 4, with a sharp logarithmic jump from $O((\log X)^2)$ nonzero residues for Closed and Semi to $\Theta((\log X)^3)$ for Open ([`QuarticAndDensity.lean`](ModuloFourMeanders/Corollaries/QuarticAndDensity.lean), [`OpenAlgebraAndDensity.lean`](ModuloFourMeanders/Corollaries/OpenAlgebraAndDensity.lean)).

## Build and verify

Install `elan`; the repository pins the Lean 4 toolchain (`lean-toolchain`) and
Mathlib revision (`lake-manifest.json`). From the repository root:

```sh
lake exe cache get
lake build
lake --wfail test
lake lint
./scripts/policy.sh
```

To also build and verify the standalone monograph PDF, web blueprint, source
links, and declaration/axiom audits:

```sh
pip install -r blueprint/requirements.txt
./scripts/verify_all.sh
```

## Project guide

- [Architecture](ARCHITECTURE.md): layer dependencies, proof boundaries, and validation gates.
- [Contributor instructions](AGENTS.md): rules for changes.
- [Discovery provenance](provenance/README.md): empirical discovery, independent audits, and public verification tables.
- [Monograph source](blueprint/src/print.tex) and [chapters](blueprint/src/chapter).
- [Lean entry point](ModuloFourMeanders.lean) (`import ModuloFourMeanders`), [library](ModuloFourMeanders), and [test/axiom snapshots](ModuloFourMeandersTests).
