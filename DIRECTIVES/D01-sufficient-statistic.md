# D01 — The observable sufficient statistic

**Phase 0. Problems: [P1](../PROBLEMS.md#p1-the-observable-sufficient-statistic), [P9](../PROBLEMS.md#p9-minimal-description-of-cellular-context). Status: not started.**

**This directive is first.** It is cheap, it uses data that already exists, and its
outcome changes the objective of every directive above L3.

## 1. Why

A layer is solvable only if the state that determines its outcome can be measured
without destroying the system. Where it cannot, no quantity of data, width or
intelligence raises accuracy to the reproducibility ceiling, and the correct objective
changes from trajectory to distribution. Establishing which case holds is cheaper than
either assuming it or denying it, and is therefore done before anything expensive.

## 2. High what

For each layer, a determination of one of three states, with evidence:

- **Sufficient statistic exhibited.** A non-destructively measurable statistic is
  identified, and prediction conditioned on it reaches the reproducibility ceiling of
  [D00](D00-ceiling.md) prospectively.
- **Capped.** A lower bound on residual conditional entropy given every available
  observable is established that provably exceeds the ceiling. The layer's objective
  becomes distributional.
- **Undetermined, with the gap quantified.** The scaling of accuracy against conditioning
  richness is measured and extrapolated, and the extrapolation's distance from the
  ceiling is stated.

The third outcome is the expected one and is not a failure. It converts an unbounded
question into a measured quantity.

## 3. Low what

*Replaceable.* Take existing pooled perturbation and regulatory datasets in which the
same unit was measured under nominally identical conditions with differing amounts of
accompanying state measurement. Fit predictors on nested conditioning sets of increasing
richness, and measure how held-out error falls as conditioning is added. Extrapolate the
scaling and compare its asymptote with the D00 ceiling. This is a reanalysis; it
commissions no new experiment.

*Recognition conditions for replacement:* if the available conditioning sets are not
nested, or differ in provenance as well as richness, the scaling is confounded and the
analysis must move to a dataset where conditioning richness was varied deliberately —
which may require commissioning one.

## 4. Released

Model class; the ordering and construction of the nested conditioning sets; the
functional form fitted to the scaling; the entropy lower-bound method; which datasets to
use; whether to treat the question per layer or per assay.

## 5. Friction

- **Unit of independence:** biological specimen and experimental origin. Splitting cells
  from one culture across train and test answers nothing (F17).
- **Matched null:** run the entire nested-conditioning analysis on data where the
  conditioning variables have been permuted within exchangeability blocks that preserve
  batch structure. A scaling curve that appears under permutation is an artifact of the
  procedure (F25, F35).
- The ceiling from [D00](D00-ceiling.md) is a prerequisite: without it there is nothing
  for the extrapolated asymptote to be compared against.
- **Base rate:** accuracy improvements from added conditioning may reflect added
  *provenance information* rather than added *state information*. These are
  distinguishable only if provenance is held fixed while richness varies.

## 6. Falsifier

The framing is refuted if accuracy scaling against conditioning richness proves not to
be extrapolable — if the curve is dominated by which variables were added rather than
how many, with no stable envelope. In that case sufficiency cannot be settled by scaling
and must be attacked by intervention instead, which is expensive and changes the phase
ordering of the whole plan.

## 7. Negative result

A cap is a result of the first rank and must be published as such. Record the bound, the
observables it was established over, and the explicit list of state variables that were
*not* available — because [D02](D02-unknown-state.md) may later add one, and a cap
established over an incomplete observable set is conditional on that set and must say so
in its own statement.
