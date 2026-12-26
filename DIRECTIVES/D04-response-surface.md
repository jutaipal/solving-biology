# D04 — The perturbation × context response surface

**Phase 2. Problems: [P10](../PROBLEMS.md#p10-the-perturbationcontext-response-surface), [P11](../PROBLEMS.md#p11-cell-fate-under-unobserved-history). Status: not started.**

**Conditioned on [D01](D01-sufficient-statistic.md)** in the same way as
[D03](D03-regulatory-context.md).

## 1. Why

What a cell does when perturbed, in a context, is the quantity every therapeutic
hypothesis depends on. The measured fraction of the perturbation × context surface is
currently vanishing, and the axes are not separable: generalising along each margin does
not give the interior.

## 2. High what

Prediction of a cell's response to a perturbation absent from training, in a context
absent from training, to the reproducibility ceiling, with calibrated uncertainty.

The doubly-held-out quadrant is reported separately from the two singly-held-out margins
and from the trained interior. Collapsing these four is the standard evaluation error at
this layer and it makes a model look an order of magnitude better than it is (F24).

## 3. Low what

*Replaceable.* Pooled single-cell perturbation at a width approaching the computed
optimum, with perturbations and contexts crossed by randomised simultaneous assignment
rather than varied one at a time, so that interactions are visible in the first cycle;
model fitted; predictions committed for the held-out quadrant; second wide cycle on the
identified subspace plus a deliberate sample of the region where the model is least
confident.

*Recognition conditions for replacement:* if combination effects prove to be almost
entirely additive at the resolution measured, the surface is nearly separable, the
quadrant structure collapses legitimately, and width should move to extending the margins
instead. That is a real possible outcome and would simplify the layer enormously.

## 4. Released

Perturbation modality and library; what constitutes a context and how contexts are
sampled; the randomisation design; model class; readout and how response is summarised;
the compression between cycles.

## 5. Friction

- **Unit of independence:** the culture and the perturbation delivery batch, not the
  cell. Thousands of cells from one well are one experimental unit for most purposes
  (F13).
- **Matched null:** non-targeting perturbations carried through the identical pipeline,
  and a permutation preserving well and batch structure (F25).
- **Unobserved history:** cycle phase, prior signalling and origin are causally relevant
  and largely unmeasured. Whatever of this is observable should be measured in the same
  cycle, because it is the cheapest test of P11 available and converts an excuse into a
  measurement.
- **Ceiling:** per context, as in D03.

## 6. Falsifier

Retired when the doubly-held-out quadrant meets the ceiling. Refuted as framed if
response proves not to be a function of the measurable state at all — if replicate
cultures matched on every observable diverge beyond the ceiling — which would put this
layer in the capped class and hand the objective to
[D07](D07-distributional-limit.md).

## 7. Negative result

Publish the quadrant breakdown in full, including the margins that worked while the
interior failed, since that pattern is the specific evidence that the axes are not
separable, and it is exactly the pattern that collapsed reporting hides.
