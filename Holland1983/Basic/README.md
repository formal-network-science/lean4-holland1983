# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Holland1983/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents |
| --- | --- |
| `Analysis/ProportionalFitting` | iterative proportional fitting on finite tables: its convergence, and its limit for data with a fitted table |
| `FieldTheory/Septic` | a polynomial of degree 7 over `ℚ` whose roots are not solvable by radicals |
| `Probability/BernoulliSum` | sums of independent Bernoulli variables over the fibres of a map: independence, the binomial law; the mean and the variance of a binomial variable |
| `Probability/BoundedCentralLimit` | the central limit theorem for triangular arrays of uniformly bounded independent variables, and limits in distribution of sums and products with sequences that converge in probability |
| `Probability/ChiSquared` | the square of a standard normal variable has the gamma law of shape `1/2` and rate `1/2` |
| `Probability/DyadSum` | sums and products over the pairs of distinct elements, and over the arrays with given diagonal |
| `Probability/ExponentialFamily` | finite exponential families: the likelihood is maximal where the expected statistics are the observed ones, and conversely; uniqueness of the maximal law; existence |
