# Directives

Mission orders. Each states an objective and an intent and withholds the method, for
the reasons in [DOCTRINE.md](../DOCTRINE.md) §1.

## Format

Every directive contains these seven sections in this order. The format is not
decoration: sections 3 and 4 are what make the directive survivable, and section 7 is
what makes its failure useful.

1. **Why** — the inherited purpose in one sentence. An executor that finds the objective
   impossible re-derives a new one from this, rather than reporting failure.
2. **High what** — the objective as estimand, domain of validity and accuracy threshold.
   Names no means. Expected to outlive every technology now in existence.
3. **Low what** — the currently cheapest known instantiation. Explicitly replaceable,
   with the recognition conditions under which the executor should replace it.
4. **Released** — the degrees of freedom delegated. Required. A directive that cannot
   name what it releases is over-specified and must be rewritten.
5. **Friction** — reproducibility ceiling, unit of independence, matched null.
6. **Falsifier** — the observation that retires the directive.
7. **Negative result** — what must be recorded and published if the objective is not
   reached.

Sections 1, 2, 6 and 7 are binding. Section 3 is expected not to survive its own first
cycle. Section 5 is binding as to *kind* — the executor must state a ceiling, a unit and
a null — and released as to how each is established.

## Dependency order

Phase 0 costs almost nothing and changes the plan. It is run first for that reason, not
because it is easy.

```
Phase 0  desk work and existing data
  D11  width audit ───────────────┐
  D00  reproducibility ceilings ──┼──→ recalibrates README §4 and §6
  D01  observable sufficient statistic ──┐
                                          │
Phase 1  method and instrument            │
  D02  unknown state variables ───────────┼──→ conditions D01's answer
  D05  ensemble measurement at width      │
  D12  ranking under excess hypotheses    │
                                          │
Phase 2  layer campaigns                  ▼
  D03  regulatory activity in unseen contexts
  D04  perturbation × context response surface
  D06  composability, sited at L2
  D07  stochastic against unmeasured, sited at L5
                                          │
Phase 3  bridge to medicine               ▼
  D08  surrogate validity
  D09  individual treatment effects
  D10  clinical width
```

**D01 first among the experimental directives.** It is cheap, it uses data that already
exists, and its outcome changes the objective of every directive above L3: where no
observable sufficient statistic exists, trajectory prediction is the wrong target and
D03, D04 and D07 are rewritten as distributional objectives.

**D02 conditions D01 rather than preceding it.** D01 can be answered for the state
variables currently known; D02 asks whether that set is complete. An affirmative D01
that D02 later undermines is not wasted — it establishes sufficiency relative to a
stated measurement set, which is the only form the answer can take.

**D06 is sited at L2, not at the layer where composability matters most.** Composability
fails everywhere; L2 is where a decisive test is cheapest. Siting a test where it is
cheap rather than where the stakes are highest is deliberate, and is the reverse of
normal practice.

## Status

| | Directive | Phase | Problems | Status |
|---|---|---|---|---|
| [D00](D00-ceiling.md) | reproducibility ceilings | 0 | P2 | not started |
| [D11](D11-width-audit.md) | width audit | 0 | — | not started |
| [D01](D01-sufficient-statistic.md) | observable sufficient statistic | 0 | P1, P9 | not started |
| [D02](D02-unknown-state.md) | unknown state variables | 1 | P1, P4 | not started |
| [D05](D05-ensemble-assay.md) | ensemble measurement at width | 1 | P6 | not started |
| [D12](D12-ranking.md) | ranking under excess hypotheses | 1 | P21 | not started |
| [D03](D03-regulatory-context.md) | regulatory activity, unseen contexts | 2 | P8, P9 | not started |
| [D04](D04-response-surface.md) | perturbation × context surface | 2 | P10, P11 | not started |
| [D06](D06-composability.md) | composability | 2 | P15 | not started |
| [D07](D07-distributional-limit.md) | stochastic against unmeasured | 2 | P3, P12 | not started |
| [D08](D08-surrogate-validation.md) | surrogate validity | 3 | P19 | not started |
| [D09](D09-individual-effects.md) | individual treatment effects | 3 | P17, P18 | not started |
| [D10](D10-trial-width.md) | clinical width | 3 | P18 | not started |

Nothing here has been executed. A directive that reports a result should be edited in
place to carry it, not replaced, so that what was expected remains legible beside what
was found.
