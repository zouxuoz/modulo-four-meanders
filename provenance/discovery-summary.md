# Discovery & Verification Provenance (`Closed`, `Semi`, and `Open` Modulo Four)

## 1. Chronological Discovery Timeline (December 1–2, 2026)

1. **Symmetry Foundations (December 1–2, 2026):**
   - Established the modulo-4 symmetry bridges: $\mathrm{Closed}(2m) \equiv 2 P(2m) \pmod 4$, the odd bridge $\mathrm{Closed}(2m+1) \equiv \mathrm{Semi}(2m+1) + \mathrm{Closed}(m+1) \pmod 4$, the even semi-meander recurrence $\mathrm{Semi}(2m) \equiv (\lfloor m/2 \rfloor + 1)\mathrm{Semi}(m) + \mathrm{Semi}(m+1) \pmod 4$, and the unordered closed-meander modulo-4 law for $U(2^a t) = \mathrm{Closed}(2^a t)/2 \bmod 4$.
2. **Empirical Discovery of `MC-20261202-01` (December 2, 2026 — `Gemini 4 Neon`):**
   - A $2$-automatic / finite-kernel scan on public exact odd `Closed` (excluding holdout orders `29, 30` and cofactors reaching `29`) and `Semi(1..55)` modulo $4$ detected exact $O(\log N)$ closed forms for both $\mathrm{Closed}(n) \bmod 4$ and $\mathrm{Semi}(N) \bmod 4$, built on the Mersenne odd-part indicator $D(j) = \mathbf{1}_{\mathrm{odd}(j) = 2^r - 1}$.
   - Verified on blind out-of-sample public tests and upstream reduced-symmetry transfer computations modulo $4$ for odd `Semi(117..133)` and `Closed(117..133)`.
3. **Exterior-Arch Rainbow Fold Proof (December 2, 2026 — `GPT-6.2 Astra Ultra`):**
   - Constructed the Exterior-Arch Rainbow Fold fixed-point-free involution on marked slit-disk diagrams, proving $\mathrm{Semi}(2m+1) \equiv \mathrm{Closed}(2m-1) \pmod 4$ ($m \ge 3$), the complete modulo-4 closed forms for `Closed` and `Semi`, and the irreducible minimal quartic over $\mathbb{F}_2(z)$.
   - Independently audited by `GPT-6.2 Sol Ultra` (`ACCEPT`) and `Claude Opus 5.5` (`ACCEPT-WITH-SCOPE`).
4. **Open Meanders Modulo Four (`R13-04` §1 & `R14-04`, December 2, 2026 — `GPT-6.2 Astra Ultra`):**
   - Established the cut decomposition $\mathrm{Open}(2m) = \mathrm{Closed}(m) + \sum_{i=1}^{m-1} T(i, m-i)$, solving odd half-orders $\mathrm{Open}(4k+2) \bmod 4$ and reducing $\mathrm{Open}(4h) \bmod 4$ via a Klein four-group action to the combined exterior weight $W(h)$ and $\frac{(h+1)\mathrm{Closed}(h)}{2}$.
   - Proved the Exterior Weight Theorem for all $h$, $`W(h) - \mathrm{Open}(2h) \equiv 2[\mathrm{odd}(h) = 2^r - 1, r \ge 2] \pmod 4`$, by decomposing $W(h) - \mathrm{Open}(2h)$ into two lower returns $`R_{\mathrm{ret}}(h)`$, height-one gaps $Z(h)$ (via a half-turn river--road slitting bijection to marked semi-meanders $`G(h) = \mathrm{Semi}(h+1)`$), and paired proper returns $X(h)$.
   - Derived the degree-8 minimal polynomial for the open-meander high bit over $\mathbb{F}_2(x)$, the exact $18$-state $2$-kernel ($15$ high, $3$ low, $7$ odd high, $12$ even high), and the sharp $\Theta((\log X)^3)$ nonzero-residue count.
   - Independently audited by `GPT-6.2 Sol Ultra` (`R13-A45`: `ACCEPT-WITH-SCOPE` on `R13-04`, full `ACCEPT` on §1; `R14-A46`: full `ACCEPT` on `R14-04`), matching all 55 public `Open(1..55)` values and the six upstream folded-transfer evaluations `Open(64, 68, 72, 76, 80, 84)` (computed via the reflection-folded exterior-weight transfer).
5. **End-to-End Lean 4 Formalization (December 2, 2026):**
   - Formalized every definition, bijection, involution, closed form, minimal polynomial, irreducibility proof, exact $2$-kernel cardinality, and density bound unconditionally in Lean 4 (`v4.34.1` + Mathlib) in `ModuloFourMeanders`, with zero `sorry`, zero custom axioms, and zero `native_decide` in the library.

---

## 2. Public Empirical Cross-Check Tables

*(All theorems in this repository are proved unconditionally for all orders in Lean 4; the historical tables below are reproduced strictly as public cross-checks. Holdout orders `Closed(29..30)` and `Open(56..60)` are strictly omitted.)*

### Public Open Meanders (`Open(1..16)` and `Open(64, 68, 72, 76, 80, 84)` mod 4)

| Order $N$ | $\mathrm{Open}(N) \bmod 4$ | Crossing class & formula check |
|---:|---:|---|
| 1 | `1` | $\mathrm{Closed}(1) = 1$ |
| 2 | `1` | $m=1$: $\mathrm{Closed}(1) = 1$ |
| 3 | `2` | $\mathrm{Closed}(2) = 2$ |
| 4 | `3` | $h=1, t=1$: $P(1)+2\cdot 1 = 3$ |
| 5 | `0` | $\mathrm{Closed}(3) = 8 \equiv 0$ |
| 6 | `2` | $m=3$: $\mathrm{Closed}(3)+2P(4) \equiv 2$ |
| 7 | `2` | $\mathrm{Closed}(4) = 42 \equiv 2$ |
| 8 | `1` | $h=2, t=1$: $P(2)+2\cdot 0 = 1$ |
| 9 | `2` | $\mathrm{Closed}(5) = 262 \equiv 2$ |
| 10 | `2` | $m=5$: $\mathrm{Closed}(5)+2P(6) \equiv 2$ |
| 11 | `0` | $\mathrm{Closed}(6) = 1828 \equiv 0$ |
| 12 | `2` | $h=3=t$: $P(3)+2P(4) = 2$ |
| 13 | `0` | $\mathrm{Closed}(7) \equiv 0$ |
| 14 | `2` | $m=7$: $\mathrm{Closed}(7)+2P(8) \equiv 2$ |
| 15 | `2` | $\mathrm{Closed}(8) \equiv 2$ |
| 16 | `3` | $h=4, t=1$: $P(4)+2\cdot 1 = 3$ |
| 64 | `3` | $h=16, t=1$: $P(16)+2\cdot 1 = 3$ |
| 68 | `2` | $h=17=t \equiv 1 \bmod 4, D(4)=1 \implies 2$ |
| 72 | `2` | $h=18, t=9 \equiv 1 \bmod 4, D(2)=1 \implies 2$ |
| 76 | `0` | $h=19=t \equiv 3 \bmod 4, P(20)=0 \implies 0$ |
| 80 | `2` | $h=20, t=5 \equiv 1 \bmod 4, D(1)=1 \implies 2$ |
| 84 | `0` | $h=21=t \equiv 1 \bmod 4, D(5)=0 \implies 0$ |

### Upstream Reduced-Symmetry Transfer Residues (`Semi(117..133)` & `Closed(117..133)` mod 4)

| Odd order $n$ | $\mathrm{Semi}(n) \bmod 4$ | $\mathrm{Closed}((n+1)/2) \bmod 4$ | $\mathrm{Closed}(n) \bmod 4$ | Shift check $\mathrm{Semi}(n) \equiv \mathrm{Closed}(n-2) \pmod 4$ |
|---:|---:|---:|---:|---|
| 117 | `2` | `2` | `0` | $\mathrm{Closed}(115) \equiv 2$ |
| 119 | `0` | `0` | `0` | $\mathrm{Closed}(117) \equiv 0$ |
| 121 | `0` | `2` | `2` | $\mathrm{Closed}(119) \equiv 0$ |
| 123 | `2` | `0` | `2` | $\mathrm{Closed}(121) \equiv 2$ |
| 125 | `2` | `0` | `2` | $\mathrm{Closed}(123) \equiv 2$ |
| 127 | `2` | `2` | `0` | $\mathrm{Closed}(125) \equiv 2$ |
| 129 | `0` | `2` | `2` | $\mathrm{Closed}(127) \equiv 0$ |
| 131 | `2` | `0` | `2` | $\mathrm{Closed}(129) \equiv 2$ |
| 133 | `2` | `2` | `0` | $\mathrm{Closed}(131) \equiv 2$ |
