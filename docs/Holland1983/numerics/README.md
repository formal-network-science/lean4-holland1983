# Numerical checks

Python scripts (NumPy, SciPy) that recompute the paper's numbers and those of the
[report](../REPORT.md). No proof depends on them.

| Script | What it computes |
| --- | --- |
| [`sampson.py`](sampson.py) | Figures 4 and 5: the margins, `M`, the densities, `δ_M` from exact densities, the statistic with the variance of `M - M̄`, and the fit of the stochastic blockmodel with reciprocity |
| [`p1_fit.py`](p1_fit.py) | the fit of the `p₁` distribution to Sampson's data: `ρ̂` and the likelihood ratio |
| [`delta_simulation.py`](delta_simulation.py) | the variances of the two statistics in simulated stochastic blockmodels |
| [`closed_form.py`](closed_form.py) | the likelihood equations of the digraph of `no_closed_form`, and the roots of its septic polynomial |

Run each from this directory, for example `python sampson.py`.
