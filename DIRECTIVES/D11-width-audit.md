# D11 — Width audit

**Phase 0. Problems: none directly; tests claim C5. Status: not started.**

## 1. Why

The campaign's point of main effort rests on the claim that practice runs one to three orders of
magnitude narrower than cost-optimal at every layer. That claim is currently an author
estimate, and if it is wrong the direction of main effort is wrong.

## 2. High what

For each layer of the terrain, the empirical distribution of experimental width actually
run — parallel conditions resolved per cycle — and of cycle turnaround, expressed so
that the realised $\alpha/\beta$ can be compared against the optimum.

## 3. Low what

*Replaceable.* Extract library size, number of conditions, number of arms and
publication-to-publication turnaround from a provenance-stratified sample of the
literature and from trial registries, which record arm counts directly. Report the
distribution, not the maximum: the frontier publication is not the practice.

*Recognition conditions for replacement:* if reported width proves to be dominated by
what is reported rather than what is run — pilot cycles and failed batches being absent
from publications — the literature is the wrong instrument and the audit must move to
instrument logs, core-facility records or registry data.

## 4. Released

Sampling frame; stratification; how a "cycle" is delimited in a literature record;
whether cost is imputed from list prices or from facility rates; the estimator for a
distribution that is certainly truncated.

## 5. Friction

- **Unit of independence:** the laboratory or programme, not the publication. One group
  publishing ten papers from one platform is one observation (F13).
- **Matched null:** survivorship is the dominant threat here (F12). Estimate the
  censoring by comparing registered-but-unpublished trials against published ones, where
  registries make that comparison possible, and state the correction for layers where it
  is not.
- Width and success are confounded: wide campaigns are likelier to publish.

## 6. Falsifier

Claim C5 is refuted if the deficit is not roughly uniform — for instance if the lower
layers are already near their optimum and only the clinical layer is narrow. That
outcome does not weaken the plan; it relocates the point of main effort, and would make
[D10](D10-trial-width.md) the main effort rather than one directive among several.

## 7. Negative result

If practice is found to be near-optimal, say so plainly and recompute §6 of the
[README](../README.md) with the audited cost inputs. The most useful possible outcome of
this directive is the discovery that its commissioning claim was wrong, because it is
the cheapest directive in the plan and the one on which the most expensive ones depend.
