# D03 — Regulatory activity in unseen contexts

**Phase 2. Problems: [P8](../PROBLEMS.md#p8-the-cis-regulatory-code-across-unseen-contexts), [P9](../PROBLEMS.md#p9-minimal-description-of-cellular-context). Status: not started.**

**Conditioned on [D01](D01-sufficient-statistic.md).** If L3 is capped, the objective
below is replaced by its distributional form before any cycle is commissioned.

## 1. Why

The regulatory layer carries the genotype-to-phenotype map, and everything above it
inherits its error. Current models predict held-out elements inside cell types they were
trained on, which is not the condition criterion A requires.

## 2. High what

Prediction of a regulatory element's quantitative activity in a cellular context absent
from training, to the reproducibility ceiling, prospectively, with calibrated
uncertainty, on contexts separated by provenance rather than by sampling.

The objective is the **doubly unseen** case: new element in new context. Generalisation
along either axis alone is a weaker claim that must be reported separately and must not
be allowed to stand in for the joint case.

## 3. Low what

*Replaceable.* One wide cycle measuring a library of order 10⁷ elements across as many
contexts as can be run in parallel, with contexts chosen to span the trans-factor state
space rather than to be individually interesting; fit a self-abstracting predictive model
on the result; commit the predictions for a held-out context before measuring it; then a
second wide cycle on the subspace the model identifies, including the cases where it is
most confident and the cases where it is least.

*Recognition conditions for replacement:* if the first cycle shows the intrinsic
dimension of the element axis to be far lower than assumed, width should be moved off
elements and onto contexts, since the marginal information is then on the axis that was
under-sampled.

## 4. Released

Library design and the distribution elements are drawn from; what counts as a context and
how contexts are selected to span the space; model class and abstraction mechanism; the
compression from cycle 1 to cycle 2; the measure of activity.

## 5. Friction

- **Unit of independence:** the context's provenance — donor, line, derivation — and the
  element's sequence family. Related sequences across train and test is the standard
  leak at this layer (F17).
- **Matched null:** the identical pipeline on sequences drawn from a matched background,
  including every selection and alignment step. Seed-matched or activity-selected sets
  reproduce specificity that the selection itself imposed (F03, F35).
- **Reproducibility ceiling:** required from [D00](D00-ceiling.md) per context, since it
  very likely differs between contexts and a single pooled ceiling would flatter
  predictions in the noisier ones.
- Predictions on the held-out context must be committed before it is measured, or the
  evaluation is retrospective whatever it is called (F16).

## 6. Falsifier

Retired when the doubly-unseen case meets the ceiling. Refuted as framed if accuracy in
an unseen context proves to depend on properties of that context that cannot be measured
in advance — if there is no prospective way to know whether a prediction will transfer —
in which case the useful objective becomes prediction *with an abstention rule*, and the
quantity to optimise is coverage at a fixed error rate rather than error.

## 7. Negative result

Publish per-context accuracy including the contexts where the model failed, the matched
null results, and the elements retained as unresolved rather than contradicted. Prior
negative results at this layer — the spacing and helical-phase work in
[reasoning_helper](https://github.com/jutaipal/reasoning_helper) — are the model for the
form this should take: a bound on how much of the sequence set could carry the proposed
structure, rather than an unquantified absence.
