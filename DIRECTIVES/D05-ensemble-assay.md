# D05 — Ensemble measurement at width

**Phase 1. Problems: [P6](../PROBLEMS.md#p6-conformational-ensembles-at-width). Status: not started.**

## 1. Why

Structure prediction is the one place in biology where a model already meets criterion A,
and it meets it against a target — the single representative structure — that is a lossy
summary of what the molecule actually does. The next increment of the map cannot be
scored, because the measurement it would be scored against does not exist at any width.

## 2. High what

A measurement returning the conformational ensemble — populations of states and the
transitions between them, at a stated resolution — for of order 10⁴ or more sequences
per cycle, with a reproducibility ceiling established under [D00](D00-ceiling.md).

This is a directive to build an instrument, not to improve a model. It is placed in the
plan because no modelling progress substitutes for the absence of a scoring target, and
because the campaign should state plainly where its bottleneck is physical.

## 3. Low what

*Replaceable, and expected to be replaced.* No current method combines ensemble
resolution with width; the directive's low what is therefore an instruction to search
rather than a protocol. Approaches whose cost per sequence might fall far enough to be
worth evaluating include pooled measurements in which an ensemble property is converted
into a sequenceable or otherwise multiplexable readout, so that width comes from pooling
rather than from parallel instruments.

*Recognition conditions for replacement:* any method that achieves ensemble resolution at
width by a route not anticipated here supersedes this section entirely. The high what
constrains the output; it says nothing about the physics used to obtain it.

## 4. Released

Everything about the physical method; what "state" and "resolution" mean operationally;
whether populations, transition rates or both are returned; how ensembles are
represented for comparison with predictions; the order in which sequence space is
sampled.

## 5. Friction

- **Unit of independence:** the sequence, and separately the preparation. Pooled methods
  invite shared-origin error that looks like signal (F08).
- **Matched null:** sequences with known ensembles, including known single-state cases,
  processed identically. A method that reports structure in a sequence known to be
  disordered has been calibrated by its own pipeline (F35).
- The ceiling here is unusual: the reference methods for ensembles disagree with each
  other, so §2's threshold must be stated against a specified reference and not against
  "the truth".

## 6. Falsifier

Retired when such an assay exists. Refuted as framed if ensemble representations prove
not to be comparable across methods at all — if no representation supports a meaningful
error metric — in which case the objective becomes prediction of specific *measurable
ensemble-dependent observables* rather than of ensembles, and this directive is rewritten
around those observables.

## 7. Negative result

Publish cost-per-sequence and resolution for every approach evaluated and rejected,
with the reason. A map of what the frontier cannot currently reach is the input to the
next attempt, and in a directive whose expected outcome is failure it is the main
deliverable.
