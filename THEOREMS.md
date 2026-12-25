# Guide to the formal statements

Names below are relative to the namespace `Scalar`. The section numbers
refer to *Deciding stability on the real line*, December 2026 revision.

## Input and dynamics

[Syntax](Scalar/Syntax.lean) encodes finite expressions with natural constants,
a variable, arithmetic, division, sine and exponential. Subtraction and
division express rational constants. `Expr.Defined` checks every denominator,
including those inside a cancelled subexpression. `Expr.Regular` requires
definedness at every nonzero real argument. `Expr.field` assigns zero at the
origin. `Expr.Valid` requires that field to be smooth.
[`Expr.AnalyticInput`](Scalar/AnalyticBasic.lean) requires regularity off zero
and analyticity of the resulting field at zero. Intermediate values can
be singular there.

[PhaseBasic](Scalar/PhaseBasic.lean) defines trajectories as integral curves
on the whole forward half-line. Lyapunov stability (LS) includes forward
existence. Local asymptotic stability (LAS) adds attraction of a neighborhood,
and global asymptotic stability (GAS) adds attraction of every point.
[Phase](Scalar/Phase.lean) proves the phase-line tests and characterizes
the region of attraction using the two nearest competing equilibria,
allowing infinite endpoints.

`Solves D P` exhibits a single `Nat.Partrec.Code` that halts on the code
of every expression satisfying D. Output 1 means P holds. On other inputs
the program may diverge. [Lower](Scalar/Lower.lean) and
[Results](Scalar/Results.lean) define reductions and completeness for
promises. A reduction must produce admissible expressions on every input.

## Main conclusions

The table records results for finite expressions in the specified language.
The last three rows assume LAS. The last two also assume a bounded basin.

| Problem | Smooth | Analytic at zero |
|---|---|---|
| Is the origin isolated? | Σ⁰₂-complete | Decidable |
| LS | Π⁰₂-complete | Decidable |
| LAS | Σ⁰₂-complete | Decidable |
| GAS | Π⁰₁-complete | Π⁰₁-complete |
| Produce a positive inner radius | No uniform algorithm | Computable |
| Does 1/2 belong to the basin? | Π⁰₁-complete | Decidable |
| Approximate both endpoints | Degree 0′ | Computable |

With isolation promised, LS and LAS coincide and are decidable even on
the smooth class. The input need not contain an isolation radius.

For a smooth sink with bounded basin and only hyperbolic equilibria,
count all distinct equilibria on the real line, including zero. With an
upper bound of four, an algorithm computes both endpoints and an inner
radius. With an upper bound of five, membership of 1/2 is Π⁰₁-complete.
No uniform algorithm produces an inner radius or approximates the right
endpoint to error 1/4, even with the left endpoint fixed at −1 and the
entire Taylor series at zero fixed at −x.

## Correspondence with the manuscript

The table points to the main statements in [Verified](Scalar/Verified.lean)
and to the proofs behind them. Where the methods differ, the entries
for supporting lemmas identify the parts that serve the same purpose.

| Result | Question or step | Lean statements and sources |
|---|---|---|
| Lemma 2.1 | Phase-line criteria | [Phase](Scalar/Phase.lean) · `ls_iff`, `las_iff`, `gas_iff`, `ls_iff_las_of_isolated`, `mem_basin_iff_radii` |
| Lemma 3.1 | Closed terms and rational relations | [Arithmetic](Scalar/Arithmetic.lean), [Relations](Scalar/Relations.lean) · `closed_zero_decidable`, `Verified.rational_relations` |
| Lemma 3.2 | Identity of germs | [Germ](Scalar/Germ.lean) · `Verified.multivariate_identity`, `Schanuel.multiTransport` |
| Lemma 3.3 | Compact zero and sign tests | [CompactDecision](Scalar/CompactDecision.lean) · `Verified.compact` |
| Theorem 4.1 | Analytic local decisions, leading data and radius | [AnalyticResults](Scalar/AnalyticResults.lean) · `Verified.analytic_decisions`, `Verified.leading`, `Verified.radius` |
| Lemma 4.2 and Proposition 4.3 | Elimination of singular exponentials | [Rosenlicht](Scalar/Rosenlicht.lean), [RightTower](Scalar/RightTower.lean), [AnalyticElimination](Scalar/AnalyticElimination.lean) · `rosenlicht`, `analytic_descent` |
| Lemma 4.4 | Effective analytic estimates on real intervals | [AnalyticInterval](Scalar/AnalyticInterval.lean), [AnalyticLeading](Scalar/AnalyticLeading.lean) · `Schanuel.admissible_leading` |
| Proposition 4.5 | Reductions involving a zero oracle | [Oracle](Scalar/Oracle.lean) · `Verified.equivalences`, `Oracle.Reduces.turing`, `Oracle.one_radius` |
| Theorem 4.6 | Recognizing analytic extensions | [AnalyticRecognition](Scalar/AnalyticRecognition.lean) · `Verified.analytic_recognition` |
| Theorem 5.1 | Encoding by zeros and uniform derivative bounds | [Encoding](Scalar/Encoding.lean), [Entire](Scalar/Entire.lean), [EncodingEstimate](Scalar/EncodingEstimate.lean) · `encode_relation`, `SineRing.entire_diag`, `Encodes.derivative_bound` |
| Lemma 5.2 | Approximation by a curve | [CurveApprox](Scalar/CurveApprox.lean) · `approximate_harmonics` |
| Theorem 6.1 | Classification on the smooth promise | [Results](Scalar/Results.lean), [FixedFamilies](Scalar/FixedFamilies.lean) · `Verified.classification`, `FixedFamilies.fixed_families` |
| Theorem 6.2 | Global stability for entire fields | [Entire](Scalar/Entire.lean), [FixedFamilies](Scalar/FixedFamilies.lean) · `Verified.classification`, `FixedFamilies.Classification.hardness` |
| Theorem 7.1 | Eventual sign | [TailResults](Scalar/TailResults.lean), [TubeSchanuel](Scalar/TubeSchanuel.lean) · `Verified.eventual_sign` |
| Corollary 7.2 | Isolated local stability | [Local](Scalar/Local.lean), [Oracle](Scalar/Oracle.lean) · `Verified.local_germ`, `Verified.isolated_stability`, `Verified.flat_stability`, `Verified.equivalences` |
| Lemma 7.3 | Leading chart and derivative limits | [ChartExact](Scalar/ChartExact.lean), [ChartLimits](Scalar/ChartLimits.lean) · `Tail.Asymptotic.TameWithin.exact_chart`, `Tail.Asymptotic.TameWithin.limits` |
| Lemma 7.4 | Recurrence of angle blocks | [Visits](Scalar/Visits.lean), [Recurrence](Scalar/Recurrence.lean) · `Tail.recurrence`, `Tail.visit_search` |
| Lemma 7.5 | Variation in the fastest angles | [FastVariation](Scalar/FastVariation.lean) · `Tail.Asymptotic.Fast.variation` |
| Lemma 7.6 | Inserting a phase | [PhaseInsert](Scalar/PhaseInsert.lean) · `Tail.Insertion.insert` |
| Lemma 7.7 | Lifting a term | [LiftExistence](Scalar/LiftExistence.lean) · `Tail.Insertion.Engine.representative` |
| Proposition 8.1 | Algorithms given an inner radius | [BasinOpen](Scalar/BasinOpen.lean), [BasinSupplied](Scalar/BasinSupplied.lean) · `inner_iff_enumeration`, `InnerRadius.enumeration`, `Verified.supplied_membership`, `Verified.supplied_endpoints` |
| Corollary 8.2 | Analytic basins and undecidable boundedness | [AnalyticResults](Scalar/AnalyticResults.lean), [BasinEntire](Scalar/BasinEntire.lean) · `Verified.analytic_basin`, `no_bounded_entire` |
| Theorem 8.3 | Membership, endpoint degree and impossibility results | [BasinReduction](Scalar/BasinReduction.lean), [BasinDegree](Scalar/BasinDegree.lean) · `Verified.classification`, `Verified.degree`, `basin_reduction`, `no_inner_radius`, `no_quarter_approximation` |
| Remark 8.4 | Individual computability | [BasinIndividual](Scalar/BasinIndividual.lean) · `BasinGap.individual` |
| Theorem 8.5 | Sharp count of hyperbolic equilibria | [Four](Scalar/Four.lean), [EquilibriumCount](Scalar/EquilibriumCount.lean), [FiveBasin](Scalar/FiveBasin.lean), [FiveReduction](Scalar/FiveReduction.lean) · `FourSink.inner`, `FourSink.endpoints`, `five_reduction`, `equilibrium_threshold`, `Verified.five_half` |
| Lemma 8.6 | Exactly two simple crossings for a halting input | [CrossEncoding](Scalar/CrossEncoding.lean), [CrossGrowth](Scalar/CrossGrowth.lean), [CrossSeparation](Scalar/CrossSeparation.lean) · `five_encoding`, `FiveData.derivative_bound`, `Cross.crossings` |

## Points to check when comparing the proofs

- **Arithmetic and identity tests.** [Schanuel](Scalar/Schanuel.lean) derives
  the rank inequality from the independent-tuple statement.
  `ZeroTest` evaluates an expression at zero. Freezing its variable at zero
  gives an equivalent closed term. A complex constant is a pair of real
  expressions. The relation algorithm returns integer vectors that form
  a basis over the rationals. The multivariate identity program works
  at any common regular point without receiving that point as input.
  The [implicit-root proof](Scalar/ImplicitCertificate.lean) supplies a
  finite identity certificate for the compact test.
- **Analytic outputs.** [JetData.Output](Scalar/AnalyticRegular.lean)
  specifies the order, closed coefficient, sign, limit and relative-error
  bound on a punctured interval. Analytic descent permits singular
  intermediate terms. [Projection](Scalar/AnalyticProjection.lean) and
  [comparison](Scalar/AnalyticCompare.lean) recognize analytic extensions
  by grouping exponentials. The proof of the radius guarantee uses real
  interval estimates. Lemma 4.4 in the manuscript also supplies estimates
  on complex disks.
- **Fixed formulas.** The polynomial single-fold theorem allows the encoding
  function to use only integer arithmetic and sine. Each derivative has
  a polynomial bound in the parameter and the absolute value of the
  argument. The fixed templates are existential, with primitive recursive
  substitution of the parameter. The entire family has derivative −1
  at zero and the decay bound exp(−9t/16) on the prescribed interval.
  The manuscript uses four squares to enforce nonnegativity of integer
  variables. Lean squares real coordinates before rounding. Both give
  the sine-only encoding in Theorem 5.1. The more restrictive list of
  sine arguments after Theorem 6.2 and the alternative proof in
  Appendix A are specific to the manuscript.
- **Eventual sign.** [Insertion](Scalar/PhaseInsert.lean) proves existence
  of a successful lift. [ChartTests](Scalar/ChartTests.lean) and the
  [tube verifier](Scalar/TubeSchanuel.lean) supply effective checks.
  The search certifies visits at arbitrarily late times. It requires
  neither a stabilization threshold nor a computable generic center.
  `Tail.GermDecision` works for any locally Lipschitz continuation of
  the specified punctured germ with zero isolated.
- **Oracle statements.** `Oracle.LocalEquivalences` uses uniform reductions
  with at most one query. Each converse works for every partial oracle
  correct on its promise, independently of Schanuel. The upper directions
  use ordinary programs obtained with the checked Schanuel theorem and
  make zero queries. This proves the stated reducibilities. The separate
  derivation in the manuscript from a ZERO oracle alone, avoiding the
  transcendence argument in the general identity test, is not reproduced.
- **Basin endpoints.** A supplied inner radius suffices for enumeration
  without a compact decision procedure. For a requested finite endpoint,
  a dyadic grid search accepts a radius, side and precision. The opposite
  side may be infinite. On bounded sinks without a supplied radius,
  `Verified.degree` uses Mathlib's Turing reducibility in both directions.
  The fixed family uses the first successful interpreter bound on a
  program and its input. Each radius is individually computable although
  no uniform algorithm can approximate them all to error 1/4.
- **Counting equilibria.** `FourSink` and `FiveSink` give upper bounds.
  The algorithm for four uses strict signs at rational points and needs
  neither a supplied radius nor a zero test. The reduction into `FiveSink`
  gives three equilibria if the program runs forever and five if it halts.
  [CrossMachine](Scalar/CrossMachine.lean) retains the unique natural
  witness from single-fold representation. [CrossPenalty](Scalar/CrossPenalty.lean)
  excludes negative lattice coordinates directly. The nested sines may
  use any fixed ordering of the coordinates after the time variable.
  [CrossSyntax](Scalar/CrossSyntax.lean) proves differentiability of the
  auxiliary function on the whole line and verifies its expression
  after substituting 1/x, as used in the field.
  [FiveField](Scalar/FiveField.lean) inverts the crossing locations and
  proves hyperbolicity and agreement to every order with the linear sink.
  Only the upper bound for membership in Theorem 8.5 uses complex Schanuel.
