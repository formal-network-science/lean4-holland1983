# Fienberg and Wasserman 1981

S. E. Fienberg, S. S. Wasserman, "Categorical data analysis of single sociometric relations",
Sociological Methodology 12 (1981) 156–192, <https://doi.org/10.2307/270741>.

The source represents a directed graph with given groups of nodes as a table with two dimensions for
the groups and two for the ties (`t × t × 2 × 2` for `t` groups, p. 179), and finds the maximum
likelihood estimates of the `p₁` distribution for groups by iterative proportional fitting of its six
two-way margins (p. 183). The paper (pp. 124–125) takes this method for the stochastic blockmodel with
reciprocity, whose fit the source does not discuss, with the margins `[34]`, `[123]` and `[124]`.
`ProportionalFitting.lean` proves the convergence for these margins: from a table of ones, the cycles
of the three steps converge (`exists_tendsto_iterate_cycle`), and their limit is the table with the
given margins in the log-linear model when there is one (`tendsto_iterate_cycle`).

The proof is Csiszár's (I. Csiszár, "I-divergence geometry of probability distributions and
minimization problems", Annals of Probability 3 (1975) 146–158, Theorem 3.2), for finite tables, in
`Holland1983/Basic/Analysis/ProportionalFitting.lean`: each step lowers the relative entropy of any
table with the right margins by the relative entropy of the step, so the steps tend to zero, and
compactness gives the limit.
