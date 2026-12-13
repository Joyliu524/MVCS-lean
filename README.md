# mvcs-lean

Lean 4 formalisation of the main theoretical results of

> S. Braun, L. Aolaritei, M. I. Jordan, F. Bach. *Minimum Volume Conformal Sets for Multivariate
> Regression.* JASA (2026), doi:[10.1080/01621459.2026.2692078](https://doi.org/10.1080/01621459.2026.2692078),
> arXiv:2503.19068 (equation/theorem numbers below follow the arXiv version).

Course project for 《统计学习前沿》(FSL · AI4Math, 2026). The full report (in Chinese) is the
accompanying `fsl26.*.project.md`.

## Contents

| File | Paper result | Main Lean statements |
|---|---|---|
| `MVCS/OrderStat.lean` | order statistics `σ_r`, `q̂_α` | `kthSmallest_le_iff`, `kthSmallest_smul` |
| `MVCS/Reformulation.lean` | **Prop. 2.1** (corrected: optimal values differ by `k - k log k`; `k log σ_r` form (8) without shift) | `optimal_value_shift`, `shiftConst_ne_zero`, `minimizer_sigma_eq_k`, `minimizer_recovery`, `optimal_value_log_form` |
| `MVCS/LpGauge.lean` | `ℓ_p` (any `p > 0`, incl. `p < 1`) is a valid gauge; **Cor. 2.4** (log-volume form) | `optimal_value_shift_lp`, `cor24_single_norm` |
| `MVCS/TopSum.lean` | DC decomposition (9), convex relaxation (11), Appendix A eq. (26) | `topSum_isLeast`, `rthLargest_eq_topSum_sub`, `convexOn_topSum_scores` (convexity of `g`; `-log det` convexity not formalised) |
| `MVCS/Conformal.lean` | **Lemma 4.1** (split-conformal coverage) | `coverage_eq_of_exchangeable`, `conformal_coverage`, `mvcs_conformal_coverage` |
| `MVCS/ConformalExt.lean` | Lemma 4.1 under i.i.d.; lower bound without the no-ties assumption | `exchangeable_of_iid`, `conformal_coverage_iid`, `conformal_coverage_lower` |
| `MVCS/Check.lean` | axiom audit | `#print axioms …` |
| `scripts/numeric_check_prop21.py` | numerical check of the `k - k log k` shift | numpy/scipy |

No `sorry`, no custom `axiom`; all main theorems depend only on
`propext`, `Classical.choice`, `Quot.sound`.

## Build

Toolchain `leanprover/lean4:v4.29.0`, Mathlib `v4.29.0` (git dependency).

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # elan
lake exe cache get          # prebuilt Mathlib .olean files
lake build                  # build the MVCS library
lake env lean MVCS/Check.lean   # axiom audit
```

CI: `.github/workflows/lean.yml` (`leanprover/lean-action`) runs `lake build` and the axiom
audit on every push.
