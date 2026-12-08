# Universal Fréchet--Jordan Equivariance, the Sharp $N=2$ vs. $N \ge 3$ Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact $N$-Dimensional Global MLSI Phase Transition for Driven Lindblad Semigroups

- **AIRR Persistent Identifier:** [`ARR-2026-2D3BHGCZF59WRBFZ`](https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/) (`v1`)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **License:** Manuscript CC-BY-4.0; Code MIT (`LICENSE`)

## Three-Layer Verification Architecture

1. **Layer 1 — Standalone Zero-Mathlib Lean 4.36.0 (`lean/FrechetJordanPetzMlsi.lean`):**
   - **32 substantive theorems (`thm01`–`thm32`)** importing only `Init`, compiled with `lean -DwarningAsError=true` (0 `sorry`, 0 warnings, 0 custom axioms).
   - Certifies: exact trace and Frobenius norm of $H_\infty(|\psi\rangle\langle\psi|)$ (`thm01`–`thm04`), $N=3$ Cartan block determinant and $N=2$ vs. $N \ge 3$ sector vanishing (`thm05`–`thm08`), the miracle tridiagonal factorization $(N-2)^2 + N^2(N-2) = (N-2)(N-1)(N+2)$ giving $\lim \kappa_f(\Omega)/|\Omega| = -\frac{\sqrt{N-2}}{2}\sqrt{\operatorname{Var}(H)}$ (`thm09`–`thm16`), exact closed-form SLD radicand $\frac{1+u}{3+4u}$, Petz monotonicity, harmonic-metric Bloch isotropy, and the sharp lower bound $1 - \frac{1}{\sqrt{3}}$ (`thm17`–`thm24`), and the $N=2$ vs. $N \ge 3$ global MLSI phase transition and saturation manifold (`thm25`–`thm32`).
2. **Layer 2 — AST-Audited Zero-Float Exact $\mathbb{Q}(i)$ Suite (`verify/verify_zero_float.py`):**
   - **6/6 self-contained suites PASS** (`ZERO_FLOAT_AST_CLEAN`, 0 floats, 0 forbidden imports) via exact Hermitian Bunch--Kaufman $LDL^*$ inertia over $\mathbb{Q}(i)$ and integer-rounded rational interval arithmetic.
   - Deterministic certificate `verify/c29_exact_certificate.json` (`master_sha256`):
     ```
     c5adf773910a949464b39ad3dd2d6bf6a2ebb1cd96251dfe093a765b454b73d5
     ```
3. **Layer 3 — Reproducible Numerical Benchmarks & Vector Figures (`scripts/reproduce_numerics.py`, `scripts/generate_figures.py`):**
   - Reproduces Tables 1–3 and generates both vector figures embedded in `paper/paper.pdf`.

## Quick Reproduction

```bash
lean -DwarningAsError=true lean/FrechetJordanPetzMlsi.lean
python3 verify/verify_zero_float.py
pytest -q tests/test_c29.py
OPENBLAS_NUM_THREADS=1 python3 scripts/reproduce_numerics.py
OPENBLAS_NUM_THREADS=1 python3 scripts/generate_figures.py
```
