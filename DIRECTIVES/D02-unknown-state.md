# D02 — Unknown state variables

**Phase 1. Problems: [P1](../PROBLEMS.md#p1-the-observable-sufficient-statistic), [P4](../PROBLEMS.md#p4-intrinsic-dimension). Status: not started.**

## 1. Why

Every map in the terrain presumes that the state variables are known. A missing state
variable does not announce itself: it appears as irreducible noise, and is therefore
indistinguishable from a reproducibility ceiling or from genuine stochasticity. A
campaign that compresses the wrong state space converges confidently to the wrong map.

## 2. High what

A quantified answer to whether the conditioning set used at each layer is complete:
either the identification of state that is present, causally relevant and currently
unmeasured, or a bound on how much outcome variance any such state could account for.

Candidate missing state includes, without being limited to: products of non-canonical
open reading frames, the unannotated metabolome, RNA and protein modification states,
mechanical stress, transmembrane electrical state, and spatial position. The list is
offered as a starting point and its incompleteness is the point of the directive.

## 3. Low what

*Replaceable.* Two approaches, run together because they fail differently. First,
untargeted wide measurement — mass spectrometry and sequencing configured to detect
species outside existing annotation — on samples that differ in outcome but match on all
annotated state. Second, a variance-accounting approach: where replicate outcome
variance exceeds the D00 ceiling, treat the excess as a budget that some unmeasured
state must explain, and test candidate variables against that budget.

*Recognition conditions for replacement:* if excess variance over the ceiling is not
found at a layer, there is no budget for missing state to occupy there, and this
directive has nothing to do at that layer — which is itself the answer.

## 4. Released

Which untargeted modalities to run; annotation-independent detection and
false-discovery control; how samples are matched on annotated state; the
variance-accounting estimator; whether to pursue candidates individually or as a pooled
residual.

## 5. Friction

- **Unit of independence:** specimen and preparation batch. Untargeted methods are
  acutely sensitive to preparation, and a novel species detected in one batch is a
  contaminant until shown otherwise (F40).
- **Matched null:** process blanks and scrambled-annotation controls through the
  identical detection and filtering pipeline, including every adaptive selection step
  (F35). Untargeted discovery pipelines manufacture candidates readily.
- **Asymmetry:** failure to detect novel state is not evidence of its absence, and the
  detection probability under a stated effect size must be computed before any such
  claim (F23).

## 6. Falsifier

The directive's premise is refuted at a layer if replicate variance there sits at the
D00 ceiling with no excess, across varied nuisance conditions — there is then no room
for unmeasured state to act, and the conditioning set may be treated as complete for
that layer's purposes.

## 7. Negative result

Publish the excess-variance budget per layer whether or not any candidate fills it, and
publish candidates that failed the matched null. A measured, unexplained variance budget
is a standing invitation to the next campaign and is more valuable than a weakly
supported candidate; recording it is how the layer's cap in
[D01](D01-sufficient-statistic.md) gets its conditionality made explicit.
