# D00 — Reproducibility ceilings

**Phase 0. Problems: [P2](../PROBLEMS.md#p2-the-reproducibility-ceiling). Status: not started.**

## 1. Why

Models are to be as good as experiments. That is a numerical comparison, and the number
on the experiment's side is mostly unpublished.

## 2. High what

For each assay class in the terrain, the variance of repeating the measurement under
deliberately varied nuisance conditions, with its own uncertainty, expressed in the
same units as model error so that the two are directly comparable.

Paired with each ceiling, a **decision-utility floor**: the signal-to-noise the
prediction must carry for the decision the assay informs. A ceiling without a floor is
gameable, because a sufficiently noisy assay is easy to match and matching it decides
nothing (F42). A directive reporting a ceiling and no floor is incomplete.

The varied-nuisance requirement is the whole content of this directive. Technical
replication within a run understates the ceiling, often by a large factor, and a model
scored against the understated figure is required to beat a target that the assay itself
does not meet.

## 3. Low what

*Replaceable.* Re-measure a common sample set across operators, reagent lots, sites and
days, in a crossed design rather than one factor at a time, and report variance
components. Where archival repeated measurements already exist, use them; the field has
run the relevant repetitions many times without analysing them as a ceiling.

*Recognition conditions for replacement:* if variance components are found to be
dominated by a nuisance factor not in this list, the design is wrong and should be
rebuilt around that factor.

## 4. Released

Choice of sample set; design of the crossing; variance-component estimator; whether the
ceiling is reported as a scalar or as a function of signal magnitude; how archival data
are located and screened.

## 5. Friction

- **Unit of independence:** the nuisance condition, not the well or the read.
- **Matched null:** the same estimation applied to a sample set measured twice under
  identical conditions, which should return a smaller ceiling by construction; if it
  does not, the estimator is wrong.
- Heteroscedasticity is expected — a ceiling that varies with signal magnitude is the
  normal case and must not be averaged away (F19, F28).

## 6. Falsifier

This directive is retired for an assay class when its ceiling is established and
published with uncertainty. It is *refuted as framed* if the ceiling turns out not to be
a stable property of the assay at all — if variance components differ so much between
laboratories that no transferable number exists — in which case criterion A must be
restated per laboratory and the campaign inherits a much weaker notion of "as good as an
experiment".

## 7. Negative result

Record every variance component including those found negligible, every nuisance factor
screened and dropped, and the archival datasets examined and found unusable with the
reason. A negligible component is a reusable finding: it tells later campaigns what they
need not control.
