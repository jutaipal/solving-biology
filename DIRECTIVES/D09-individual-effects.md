# D09 — Individual treatment effects

**Phase 3. Problems: [P17](../PROBLEMS.md#p17-identifiability-of-the-individual-treatment-effect), [P18](../PROBLEMS.md#p18-within-person-designs-at-width). Status: not started.**

> Human-subjects research. Nothing in this directive substitutes for ethical review,
> informed consent, equipoise, or the governance of the jurisdictions in which any such
> work would run. Those are prior constraints on whether a design may be run at all, not
> friction to be budgeted.

## 1. Why

Criterion D. The clinically decisive quantity is an individual contrast — this patient
treated against this patient untreated — and it is never observed for anyone. A model
that predicts population average effects perfectly has not predicted what a clinician
needs, and treating the average as the answer is a level error (F04).

## 2. High what

Identification, or tight bounding, of individual treatment contrasts: stated conditions
under which the contrast is identified rather than bounded; the achievable bound where it
is only bounded; and demonstrated estimates that reproduce on re-randomisation within the
same individuals.

Reproduction within the same individual is the test that distinguishes an individual
effect from a well-dressed population effect. Without it, an apparent individual estimate
may be noise plus regression to the mean (F14).

## 3. Low what

*Replaceable.* Within-person randomised repeated crossover, in conditions that recur and
with interventions that wash out, run in parallel across many individuals so that the
whole constitutes one wide experiment rather than a collection of case reports.
Randomisation of order within person; blinding where possible; washout established
empirically rather than assumed; outcome measured densely enough that the within-person
contrast has usable precision.

*Recognition conditions for replacement:* this design is available only for recurring,
reversible conditions. For irreversible or progressive disease the contrast must be
bounded rather than identified, and the directive becomes the bounding problem — which is
P17's harder half and should not be disguised as the easier one.

## 4. Released

Condition and intervention; randomisation scheme; washout determination; outcome
instrument and sampling density; the estimator; how heterogeneity across individuals is
modelled; whether individuals are pooled for partial information sharing.

## 5. Friction

- **Unit of independence:** the person, and within a person the period. Periods are not
  independent if carryover is incomplete, which is the standard failure of crossover
  designs (F13, F08).
- **Matched null:** randomised periods with no active intervention, run identically.
  Within-person designs generate apparent effects readily through expectation and through
  natural fluctuation.
- **Regression to the mean (F14)** is acute: people enrol when worse than usual, so the
  first period flatters any intervention.
- **Ceiling:** the outcome instrument's test–retest reliability bounds what any model can
  predict, and it is often poor for symptom-based endpoints.
- **Multiplicity (F16):** many individuals × many outcomes. The error rate to control
  must be stated in advance, and whether it is per person or across the platform.

## 6. Falsifier

Retired for a condition when individual contrasts are estimated and reproduce on
re-randomisation. Refuted as framed if within-person estimates fail to reproduce within
the same person across periods while population estimates remain stable — which would
indicate the individual contrast is not a stable quantity at all, and would make bounding
it the only coherent objective.

## 7. Negative result

Publish non-reproducing individual estimates and the washout determinations that failed.
A finding that individual contrasts are unstable for a condition is a major result: it
tells the field that stratification, not personalisation, is the achievable goal there,
and it is currently almost never reported because the design that would reveal it is
rarely run.
