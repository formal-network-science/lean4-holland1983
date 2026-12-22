# Numerical checks

Python scripts (NumPy, SciPy) that recompute the paper's numbers and those of the
[report](../REPORT.md). No proof depends on them.

| Script | What it computes |
| --- | --- |
| [`sampson.py`](sampson.py) | Figures 4 and 5: the margins, `M`, the densities, `δ_M` from exact densities, the statistic with the variance of `M - M̄`, and the fit of the stochastic blockmodel with reciprocity |
| [`p1_fit.py`](p1_fit.py) | the fit of the `p₁` distribution to Sampson's data: `ρ̂` and the likelihood ratio |
| [`delta_simulation.py`](delta_simulation.py) | the two statistics in simulated stochastic blockmodels: their variances, and how often they reach the values for Sampson's data |
| [`conditional_test.py`](conditional_test.py) | the exact test of the blockmodel for Sampson's data, given the numbers of ties in the pair-blocks |
| [`loglinear_fit.py`](loglinear_fit.py) | iterative proportional fitting of the table of Eqs. (42)–(45) for Sampson's data, with and without the pairs `i = j`, and from the starting table of Fienberg and Wasserman's report of 1979 |
| [`closed_form.py`](closed_form.py) | the likelihood equations of the digraph of [`no_closed_form`](../../../Holland1983/ClosedForm.lean#L155), and the roots of its septic polynomial |

Run each from this directory, for example `python sampson.py`.
