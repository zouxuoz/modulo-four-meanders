# Architecture

Normative contracts for the `modulo-four-meanders` Lean 4 formalization and
standalone LaTeX blueprint/monograph (*"Closed, open, and semi-meanders modulo
4"*). The blueprint (`blueprint/src/`) owns the mathematical exposition;
[CI](.github/workflows/ci.yml) runs the validation gates below.

## Dependencies

The Lean library `ModuloFourMeanders` is partitioned into three strict layers:

| Lean layer | May import project layers |
| --- | --- |
| `Core` | `Core` |
| `Mod4` | `Core`, `Mod4` |
| `Corollaries` | `Core`, `Mod4`, `Corollaries` |

Module overview:

- `ModuloFourMeanders.Core`:
  - `Defs`: noncrossing perfect matchings (`NCMatching`), noncrossing
    single-defect matchings (`NCDefectMatching`), noncrossing exposed-defect
    partial matchings (`NCPartialMatching`), rainbow matching (`rainbow`),
    connectivity / single-cycle predicates, combinatorial closed meanders
    (`ClosedMeander`, `closedMeanderCount`), semi-meanders (`SemiMeander`,
    `semiMeanderCount`), and open meanders (`OpenMeander`, `openMeanderCount`),
    the $O(\log n)$ bit predicates (`isPowTwo`, `oddPart`, `mersenneOddPart`),
    and the three modulo-4 residue evaluators (`closedMod4Formula`,
    `semiMod4Formula`, `openMod4Formula`).
  - `Symmetry`: dihedral actions (rotation, vertex reflection $s_0$, edge
    reflection $s_e$, half-turn $r^n$), page swap $\tau$, finite-group orbit
    congruences (involutions, general Klein four-group, $\mathbb{Z}_2^3$, and
    $2$-power cyclic permutations), boundary-gap face step `faceStep`, face
    coloring `blackFaceCount` / `whiteFaceCount` ($b(P) + w(P) = n + 1$,
    $b(Q) = w(P)$ on closed meanders), and the combinatorial $q$-fold cyclic
    lift bijection (`liftMatching`) with its monodromy parity characterization.
- `ModuloFourMeanders.Mod4`:
  - `EvenClosed`: Klein four-group reduction $\mathrm{Closed}(n) \equiv V_n \pmod 4$,
    evenness $2 \mid V_n$ ($n \ge 2$), the half-turn lift identity
    $`|\mathrm{Fix}_{V_{2k}}(r^{2k})| = (k + 1) V_k`$, and the all-even law
    $`\mathrm{Closed}(2m) \equiv 2 \cdot \mathbf{1}_{2m = 2^a} \pmod 4`$.
  - `OddBridge`: $`\mathbb{Z}_2^3`$ subgroup orbit congruences on odd closed
    meanders, the slit-disk model `DiskDiagram` / `NormDisk` for the odd
    half-turn semi-meander quotient, the exposed-diagram bijection
    $`\mathrm{ExposedDisk}(m) \simeq V_{m+1}`$, and the odd bridge
    $\mathrm{Closed}(2m+1) \equiv \mathrm{Semi}(2m+1) + \mathrm{Closed}(m+1) \pmod 4$.
  - `TutteSurgery`: the exact integer outermost-rung deletion identity
    $|\mathrm{NormDisk}(m+1)| = |\mathrm{MarkedDiagram}(m)| + |\mathrm{NormUnexposed}(m)| + 2|\mathrm{NormExposed}(m)|$,
    reducing the odd shift congruence to the parity of $|\mathrm{MarkedDiagram}(m)|$.
  - `RainbowFold`: the Exterior-Arch Rainbow Fold fixed-point-free involution
    proving $2 \mid |\mathrm{MarkedDiagram}(m)|$ for every $m \ge 2$ and
    $|\mathrm{MarkedDiagram}(1)| = 1$, establishing the **Odd Meander Shift
    Congruence** $\mathrm{Semi}(2m+1) \equiv \mathrm{Closed}(2m-1) \pmod 4$ ($m \ge 3$).
  - `EvenSemi`: Klein four-group reduction on even semi-meanders, the half-turn
    and reflection bijections, and the even semi-meander recurrence
    $\mathrm{Semi}(2m) \equiv (\lfloor m/2 \rfloor + 1)\mathrm{Semi}(m) + \mathrm{Semi}(m+1) \pmod 4$.
  - `ClosedForms`: exact all-order closed forms for `closedMeanderCount n % 4`
    and `semiMeanderCount N % 4`.
  - `UnorderedClosed`: unordered closed meanders `UnorderedClosedMeander`
    ($U(n) = \mathrm{Closed}(n)/2$ for $n \ge 2$) modulo $4$, via cyclic lifting
    to opposite-color marked meanders and $\mathbb{Z}_2^3$ Burnside evaluation,
    giving `half_succ_mul_closedMeanderCount_mod_four` for the rotational
    quotient term $\frac{(h+1)\mathrm{Closed}(h)}{2} \bmod 4$ in $\mathrm{Open}(4h)$.
  - `OpenReduction`: exact small counts $\mathrm{Open}(1..4) = 1, 1, 2, 3$,
    odd crossing bijection $\mathrm{Open}(2m-1) = \mathrm{Closed}(m)$, marked
    exterior-arch bijection for $\mathrm{Open}(2m)$, the Open parity theorem
    $\mathrm{Open}(N) \equiv P(N) \pmod 2$, the odd half-order law
    $\mathrm{Open}(2m) \equiv \mathrm{Closed}(m) + 2(P(m+1) - [m=1]) \pmod 4$,
    and the Klein four-group reduction of $\mathrm{Open}(4h) \bmod 4$ to the
    combined exterior weight `openExteriorWeight h`.
  - `OpenWeight`: exact integer decomposition of `openExteriorWeight h` into
    two lower returns $R_{\mathrm{ret}}(h)$, height-one gaps $Z(h)$, and paired proper returns
    $X(h)$; binary descent for $R_{\mathrm{ret}}(h) \bmod 2$; Klein four-group & river--road
    slitting bijection for $Z(h) \bmod 4$ and $G(h) = \mathrm{Semi}(h+1)$;
    page-swap/reversal evaluation of $X(h) \bmod 4$; and the Exterior
    Weight Theorem $W(h) - \mathrm{Open}(2h) \equiv 2[\mathrm{odd}(h) = 2^r - 1, r \ge 2] \pmod 4$.
  - `OpenClosedForm`: exact all-order closed form `openMeanderCount_mod_four`
    across all four crossing classes modulo $4$.
- `ModuloFourMeanders.Corollaries`:
  - `FormulaAlgebra`: formal power series $U, T, D, \widehat{K}, \widehat{B} \in \mathbb{F}_2[[z]]$,
    irreducible minimal quartics `semiQuarticPoly` and `closedQuarticPoly` over
    $\mathbb{F}_2[z]$ and $\mathbb{F}_2(z)$, unique power-series root selection
    by $[z]B = 1$, exact $9$-state and $14$-state $2$-kernels, and the
    $16(\lfloor\log_2 X\rfloor + 2)^2$ support bound and density zero for
    `closedMod4Formula` and `semiMod4Formula`.
  - `QuarticAndDensity`: lifts all closed and semi-meander algebraic,
    irreducibility, unique-root, $2$-kernel, and $O((\log X)^2/X) \to 0$
    density theorems directly onto `closedMeanderCount` and `semiMeanderCount`.
  - `OpenAlgebra`: formal power series $J, L, H, A, B_{\mathrm{op}} \in \mathbb{F}_2[[x]]$,
    irreducible degree-8 minimal polynomial `openHighOcticPoly` and
    irreducible degree-4 `openOddHighQuarticPoly` over $\mathbb{F}_2[x]$ and
    $\mathbb{F}_2(x)$, primitive octic `openEvenHighOcticPoly`, exact $2$-kernel
    sizes (`18` full $4$-valued, `15` full high bit, `3` full low bit, `7` odd
    high bit, `12` even high bit), and sharp cubic upper/lower support bounds
    $\Theta((\log X)^3)$ and density zero for `openMod4Formula`.
  - `OpenAlgebraAndDensity`: lifts all open-meander algebraic, irreducibility,
    $2$-kernel, $\Theta((\log X)^3)$ support-bound, and density-zero theorems
    directly onto the physical count `openMeanderCount`.

Library files never import `ModuloFourMeandersTests` or layer umbrellas; umbrellas
(`ModuloFourMeanders.lean`, `ModuloFourMeanders/Core.lean`,
`ModuloFourMeanders/Mod4.lean`, `ModuloFourMeanders/Corollaries.lean`) contain
only `import` statements. Policy rejects bare `import Mathlib`, `sorry`, `admit`,
custom axioms, and `native_decide` outside tests. `scripts/policy.sh` enforces
source and layer rules.

## Proof boundaries

Every definition, lemma, proposition, and theorem in the blueprint and
`ModuloFourMeanders` is proved unconditionally end-to-end in Lean 4 from the raw
combinatorial definitions of noncrossing matchings, closed meanders,
semi-meanders, and open meanders, with zero `sorry`s and zero custom axioms
(`#print axioms` depends only on `propext`, `Classical.choice`, and
`Quot.sound`).

## Validation

Run the Lean build, test, lint, and policy gates sequentially:

```sh
lake build
lake --wfail test
lake lint
./scripts/policy.sh
```

For PDF and web blueprint validation:

```sh
pip install -r blueprint/requirements.txt
leanblueprint pdf
leanblueprint web
lake exe checkdecls blueprint/lean_decls
python3 scripts/source_links.py --check
python3 scripts/check_blueprint.py
```

Or run the full end-to-end verification script `./scripts/verify_all.sh`.
Outputs are `blueprint/print/print.pdf` and `blueprint/web/index.html`.
