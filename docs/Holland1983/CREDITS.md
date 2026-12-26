# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and asked for its formalization.
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and its sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.6) checked the statements against the published pages, compared the proofs with the paper's
  derivations, and checked the report's findings and its account of the literature against the
  paper and the sources.

## First formalization (2026-12-21)

How it was made:

- The main session read the published pages (there is no TeX source), wrote the inventory of the
  paper's claims, the statements, the Challenge and the Solution, and recomputed the paper's
  numbers. It found that the limit law of `δ_M` is false, and planned the proofs of the claims that
  the paper asserts without proof.
- A sub-agent searched the literature for earlier formalizations, corrections and later work.
- An independent sub-agent checked every statement against the published pages, while the proofs
  were being written; its findings were applied, each as a recorded change of a statement.
- Sub-agents proved the library in parallel, one per part: the central limit theorem and the other
  general probability; the septic polynomial and the claim of no closed form; iterative
  proportional fitting and the log-linear model; the single relation and its estimates; the
  exponential families and the blockmodel with reciprocity; the models and their closure; Section
  5; the limit laws; and Sampson's data with the `p₁` fit. The main session proved the remaining
  lemmas and integrated the results.
- The main session ran the audit of the axioms, the route check and Comparator, and cleaned up the
  hypotheses, the overlapping lemmas and the warnings.
- Independent sub-agents compared the proofs with the paper's derivations, and checked the report's
  findings and its literature; the main session wrote the documents and applied the corrections.

Figures, from the start, 2026-12-21 21:18 (UTC−08:00), to the
commit that completes the first version of [`REPORT.md`](REPORT.md), 2026-12-21 22:31 (UTC−08:00),
from the session transcript:

| | |
| --- | --- |
| Elapsed | 1.2 h |
| Sub-agents | 14, at most 10 at once |
| Sub-agents' work | 2.5 h; 738 tool calls; tokens: 0.95M output, 3.85M input, 64M cache reads |
| Main session | 328 tool calls; tokens: 0.40M output, 1.55M input, 42M cache reads |
| Cost | not tracked |

Later the same day the main session read Wang and Wong (1987), which the maintainer provided, and
added it and other works to the report's literature section.
On 2026-12-22 it read Fienberg and Wasserman (1981), which the maintainer provided, and completed the
report's account of it.
On 2026-12-26, after the review of the submission to Palomar, the main session described the
denominator of the adjusted statistic as a plug-in estimate of the leading-order variance, and the
limit of iterative proportional fitting as the fitted table, in the docstrings, the metadata and the
documents, and added the related formalizations to the metadata. No statement or proof changed.
