module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Holland1983/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Holland1983 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciCommunityDetection
import all NetSciStatistics
import all Holland1981.Basic.Analysis.Sigmoid
import all Holland1981.Basic.LinearAlgebra.RowSpace
import all Holland1981.Basic.Probability.ChiSquared
import all Holland1981.Basic.Probability.ChiSquaredOne
import all Holland1981.Basic.Probability.Independence
import all Holland1981.Bivariate
import all Holland1981.Bivariate.Artifact
import all Holland1981.ClosedForms
import all Holland1981.ConditionalTests
import all Holland1981.Defs
import all Holland1981.DyadModel
import all Holland1981.Dyads
import all Holland1981.External.DarrochRatcliff1972.Convergence
import all Holland1981.External.Lehmann1959.UnbiasedTests
import all Holland1981.Hypotheses
import all Holland1981.Introduction
import all Holland1981.IterativeScaling
import all Holland1981.IterativeScaling.Cells
import all Holland1981.IterativeScaling.Halves
import all Holland1981.IterativeScaling.Likelihood
import all Holland1981.IterativeScaling.Limits
import all Holland1981.IterativeScaling.Steps
import all Holland1981.IterativeScaling.Ties
import all Holland1981.LikelihoodEquations
import all Holland1981.NullModel
import all Holland1981.P1
import all Holland1981.Sampson
import all Holland1981.Sampson.Boundary
import all Holland1981.Sampson.Certificate
import all Holland1981.Sampson.Fit
import all Holland1981.Sampson.Logarithms
import all Holland1981.Simulation
import all Holland1981.SpecialCases
import all Holland1981.TriadCensus
import all Holland1983.Basic.Analysis.ProportionalFitting
import all Holland1983.Basic.FieldTheory.Septic
import all Holland1983.Basic.Probability.BernoulliSum
import all Holland1983.Basic.Probability.BoundedCentralLimit
import all Holland1983.Bayesian
import all Holland1983.BinaryProduct
import all Holland1983.ClosedForm
import all Holland1983.Closure
import all Holland1983.Defs
import all Holland1983.DensityEstimation
import all Holland1983.DyadSums
import all Holland1983.External.FienbergWasserman1981.ProportionalFitting
import all Holland1983.External.HollandLeinhardt1981.DyadFamily
import all Holland1983.External.HollandLeinhardt1981.Moreno
import all Holland1983.External.LorrainWhite1971.StructuralEquivalence
import all Holland1983.LikelihoodRatio
import all Holland1983.LogLinear
import all Holland1983.Model
import all Holland1983.MorenoExample
import all Holland1983.PairDependent
import all Holland1983.Reciprocity
import all Holland1983.ReciprocityEstimation
import all Holland1983.ReciprocityStatistic
import all Holland1983.Sampson
import all Holland1983.Sampson.Data
import all Holland1983.Sampson.DyadLikelihood
import all Holland1983.Sampson.LogLikelihood
import all Holland1983.Sampson.P1
import all Holland1983.SingleRelation
import all Holland1983.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.


Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("The dyad family, Holland and Leinhardt 1981",
     ``External.HollandLeinhardt1981.dyadProb_eq_prod),
   ("The p1 distribution, Holland and Leinhardt 1981, p. 36",
     ``External.HollandLeinhardt1981.p1Prob_eq_dyadProb),
   ("The sign of rho, Holland and Leinhardt 1981", ``External.HollandLeinhardt1981.rho_pos_iff),
   ("The expected number of mutual pairs given the out-degrees, Holland and Leinhardt 1981, p. 35",
     ``External.HollandLeinhardt1981.expected_mutualPairs),
   ("Iterative proportional fitting, Fienberg and Wasserman 1981",
     ``External.FienbergWasserman1981.tendsto_iterate_cycle),
   ("Iterative proportional fitting, Csiszar 1975, Theorem 3.2",
     ``ProportionalFitting.tendsto_of_logLinear),
   ("Maximum likelihood in exponential families",
     ``FiniteExpFamily.forall_prob_linearCombination_le_iff),
   ("The central limit theorem for bounded triangular arrays",
     ``ProbabilityTheory.tendstoInDistribution_sum_div_sqrt_of_bounded),
   ("The square of a standard normal variable", ``ProbabilityTheory.gaussianReal_map_sq),
   ("The likelihood of p1 for Sampson's data near its maximum, lean4-holland1981",
     ``Holland1981.Certificate.IsNearMax.exists_log_lik_sub_le),
   ("The Galois group of the septic polynomial", ``Septic.not_mem_solvableByRad)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("sb-of-law", ``Holland1983.isStochasticBlockmodel_iff_map),
   ("sb-exists", ``Holland1983.exists_isStochasticBlockmodel),
   ("sb-equivalent", ``Holland1983.sb_equivalent),
   ("sb-same-pattern", ``Holland1983.sb_same_pattern),
   ("sb-interchange", ``Holland1983.sb_interchange),
   ("structural-stochastic", ``Holland1983.structural_stochastic),
   ("stochastic-not-structural", ``Holland1983.stochastic_not_structural),
   ("requirement2", ``Holland1983.requirement2_not_sufficient),
   ("eq:1", ``Holland1983.equation1),
   ("deterministic", ``Holland1983.deterministic),
   ("homogeneity", ``Holland1983.homogeneity),
   ("eq:2", ``Holland1983.equation2),
   ("thm:1", ``Holland1983.theorem1),
   ("cor:1", ``Holland1983.corollary1),
   ("cor:1-single", ``Holland1983.corollary1_single),
   ("cor:2", ``Holland1983.corollary2),
   ("eq:4", ``Holland1983.equation4),
   ("eq:5", ``Holland1983.equation5),
   ("eq:6", ``Holland1983.equation6),
   ("eq:8", ``Holland1983.equation8),
   ("bernoulli", ``Holland1983.bernoulli),
   ("ties-independent", ``Holland1983.ties_iIndepFun),
   ("ties-binomial", ``Holland1983.ties_hasLaw),
   ("eq:9", ``Holland1983.equation9),
   ("eq:11", ``Holland1983.equation11),
   ("eq:12", ``Holland1983.equation12),
   ("mle-functional", ``Holland1983.mle_functional),
   ("mutual-bernoulli", ``Holland1983.mutual_bernoulli),
   ("eq:13", ``Holland1983.equation13),
   ("eq:14", ``Holland1983.equation14),
   ("eq:15", ``Holland1983.equation15),
   ("mbar", ``Holland1983.numMutuals_mean_var),
   ("delta-normal", ``Holland1983.adjustedDeltaM_tendsto),
   ("delta-normal", ``Holland1983.deltaM_not_tendsto_gaussian),
   ("fig:1", ``Holland1983.figure1_outDegree),
   ("fig:1", ``Holland1983.figure1_mutuals),
   ("fig:1", ``Holland1983.figure1_expected),
   ("fig:1-explained", ``Holland1983.figure1_explained),
   ("unordered-pairs", ``Holland1983.numMutuals_eq_mutualPairs),
   ("sb-is-psb", ``Holland1983.sb_iff_psb),
   ("eq:17", ``Holland1983.equation17),
   ("eq:18", ``Holland1983.equation18),
   ("thm:2", ``Holland1983.theorem2),
   ("cor:3", ``Holland1983.corollary3),
   ("cor:4", ``Holland1983.corollary4),
   ("cor:5", ``Holland1983.corollary5),
   ("eq:23", ``Holland1983.equation23_27),
   ("eq:28", ``Holland1983.equation28),
   ("hl-family", ``Holland1983.psbProb_eq_dyadProb),
   ("eq:31", ``Holland1983.equation31),
   ("eq:32", ``Holland1983.equation32),
   ("eq:33", ``Holland1983.equation33),
   ("rho-positive", ``Holland1983.rho_pos_iff),
   ("theta-density", ``Holland1983.density_of_rho_eq_zero),
   ("eq:34", ``Holland1983.equation34),
   ("one-more-parameter", ``Holland1983.sbrProb_zero),
   ("p1-special-case", ``Holland1983.p1_special_case),
   ("cliquing", ``Holland1983.cliquing),
   ("cliquing-larger", ``Holland1983.cliquing_larger),
   ("sufficient-statistics", ``Holland1983.sufficient_statistics),
   ("mle-moment", ``Holland1983.isMLE_iff_moments),
   ("tie-probability", ``Holland1983.prob_tie),
   ("mutual-probability", ``Holland1983.prob_mutual),
   ("eq:38", ``Holland1983.equation38_sum),
   ("eq:38", ``Holland1983.equation38),
   ("eq:39", ``Holland1983.equation39_sum),
   ("eq:39", ``Holland1983.equation39),
   ("eq:40", ``Holland1983.equation40_41),
   ("no-closed-form", ``Holland1983.no_closed_form),
   ("eq:42", ``Holland1983.equation42_45),
   ("eq:46", ``Holland1983.equation46),
   ("eq:47", ``Holland1983.equation47),
   ("eq:48", ``Holland1983.equation48),
   ("loglinear-fit", ``Holland1983.isMLE_iff_margins),
   ("ipf", ``Holland1983.ipfTable_tendsto),
   ("sb-mle-rho0", ``Holland1983.isMaxOn_sbrProb_zero_iff),
   ("eq:51", ``Holland1983.equation51),
   ("llr-chisq", ``Holland1983.logLikelihoodRatio_tendsto),
   ("fig:4", ``Holland1983.figure4_margins),
   ("fig:5", ``Holland1983.figure5_counts),
   ("fig:5-densities", ``Holland1983.figure5_densities),
   ("fig:5-worksheet", ``Holland1983.figure5_worksheet),
   ("fig:5-delta", ``Holland1983.sampson_deltaM),
   ("delta-not-significant", ``Holland1983.gaussian_tail_deltaM),
   ("sbr-fit", ``Holland1983.sampson_fit),
   ("sbr-llr", ``Holland1983.sampson_llr),
   ("llr-not-significant", ``Holland1983.chiSquared_tail_llr),
   ("p1-fit", ``Holland1983.sampson_p1_fit),
   ("p1-llr", ``Holland1983.sampson_p1_llr),
   ("p1-llr-significant", ``Holland1983.chiSquared_tail_p1_llr),
   ("p1-odds", ``Holland1983.exp_p1_estimate),
   ("odds-ratio", ``Holland1983.odds_ratio),
   ("one-mutual-off-diagonal", ``Holland1983.sampson_mutual_offDiagonal),
   ("zero-column", ``Holland1983.sampson_zero_column),
   ("product-def", ``Holland1983.binaryProduct_apply),
   ("product-same-distribution", ``Holland1983.product_identDistrib),
   ("product-more-likely", ``Holland1983.product_more_likely),
   ("product-correlated", ``Holland1983.product_correlated),
   ("product-not-closed", ``Holland1983.product_not_blockmodel),
   ("product-not-closed-example", ``Holland1983.not_closed_under_product),
   ("multinomial", ``Holland1983.blockSizes_multinomial),
   ("rows-iid", ``Holland1983.membership_rows_iid),
   ("similar-sizes", ``Holland1983.blockSizes_similar),
   ("sizes-not-forced", ``Holland1983.blockSizes_not_equal),
   ("beta-prior", ``Holland1983.densityPrior_low),
   ("beta-prior-low", ``Holland1983.densityPrior_low_concentrated),
   ("beta-prior-concentration", ``Holland1983.densityPrior_low_Iic),
   ("beta-prior-high", ``Holland1983.densityPrior_low_tendsto),
   ("uniform-prior", ``Holland1983.densityPrior_uniform),
   ("bayes-model", ``Holland1983.bayesJoint_generates),
   ("posterior", ``Holland1983.posterior_eq_cond),
   ("posterior-generated", ``Holland1983.posterior_eq_cond_of_generated),
   ("posterior-array", ``Holland1983.posterior_sum)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Holland1983/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Holland1983Challenge.sb_equivalent,
   ``Holland1983Challenge.theorem1,
   ``Holland1983Challenge.theorem2,
   ``Holland1983Challenge.equation8,
   ``Holland1983Challenge.equation12,
   ``Holland1983Challenge.isPairDependentBlockmodel_of_sbrProb,
   ``Holland1983Challenge.equation40_41,
   ``Holland1983Challenge.ipfTable_tendsto,
   ``Holland1983Challenge.equation51,
   ``Holland1983Challenge.no_closed_form,
   ``Holland1983Challenge.adjustedDeltaM_tendsto,
   ``Holland1983Challenge.deltaM_not_tendsto_gaussian,
   ``Holland1983Challenge.logLikelihoodRatio_tendsto,
   ``Holland1983Challenge.sampson_fit,
   ``Holland1983Challenge.not_closed_under_product,
   ``Holland1983Challenge.posterior_eq_cond]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Holland1983` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or a module of a library this
repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Holland1983).isPrefixOf m && m != `Holland1983.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m || (`NetSciStatistics).isPrefixOf m ||
    (`Holland1981).isPrefixOf m

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
