# Discovery Provenance

This directory records the sanitized research provenance of the results formalized in **`modulo-four-meanders`**:

- **[`discovery-summary.md`](discovery-summary.md):** Summary of the empirical discovery of `MC-20261202-01` (`Gemini 4 Neon`), the Exterior-Arch Rainbow Fold proof (`GPT-6.2 Astra Ultra`), the open-meander cut-reduction and exterior-weight proofs (`R13-04` and `R14-04`, `GPT-6.2 Astra Ultra`), independent cross-provider mathematical audits (`GPT-6.2 Sol Ultra` and `Claude Opus 5.5`), and public numerical verification tables.

### Holdout and sanitization notes
- Local filesystem paths and internal session/workspace identifiers have been replaced with clean descriptive labels.
- No holdout datasets are included or referenced; in accordance with the original research firewall, `Closed(29..30)` and `Open(56..60)` are strictly omitted from all empirical tables and test checks.
- Every mathematical theorem in this repository is proved unconditionally for all orders in Lean 4 from raw combinatorial definitions; no empirical data enters any proof.
