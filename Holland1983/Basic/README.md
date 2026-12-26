# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Holland1983/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib and, for iterative
proportional fitting, `NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling` of lean4-netsci.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents |
| --- | --- |
| `Analysis/ProportionalFitting` | iterative proportional fitting on finite tables, as a case of generalized iterative scaling: its convergence, and its limit for data with a fitted table |
| `FieldTheory/Septic` | a polynomial of degree 7 over `ℚ` whose roots are not solvable by radicals |
| `Probability/BernoulliSum` | sums of independent Bernoulli variables over the fibres of a map: independence, the binomial law |
| `Probability/BoundedCentralLimit` | the central limit theorem for triangular arrays of uniformly bounded independent variables, and limits in distribution of sums and products with sequences that converge in probability |

General results that the proofs take from lean4-netsci (`NetworkScience/ForMathlib/`): sums and products
over the dyads of an array (`Algebra/BigOperators/DyadSum`), the number of maps with fibres of given
sizes (`Combinatorics/ClassCount`), the likelihood of finite exponential families
(`Probability/FiniteExponentialFamily`), the mean and the variance of a binomial variable
(`Probability/Binomial`), and the law of the square of a standard normal variable
(`Probability/ChiSquared`).
