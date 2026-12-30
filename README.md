# Solving biology

Under construction. AI-generated repository with concept-level guidance from J. Taipale.
The prompts that produced it are recorded verbatim on the [`prompts`](../../tree/prompts)
branch; apart from those prompts, no text or code here was written by a human. See
[AGENTS.md](AGENTS.md) §Research provenance for what that means for how it should be
read and checked.

> ## ⚠ Work in progress
> A first draft of a campaign plan, not an executed programme. No directive has been
> run. The cost inputs in §6 are order-of-magnitude estimates rather than quotes, the
> status table in [TERRAIN.md](TERRAIN.md) is author assessment rather than literature
> audit, and several claims are expected to be wrong in the specific places named in
> [AGENTS.md](AGENTS.md). Every number here is provisional and the structure is still
> moving.

A campaign plan for converting biology and medicine into **predictable, engineerable
science**, written to be executed by computational models and automated laboratories
more capable than its authors.

It is organised as **directives** rather than as a plan, for reasons set out in
[DOCTRINE.md](DOCTRINE.md): no research plan reaches with any certainty beyond the
first wide experiment it commissions.

| Document | Level | Contents |
|---|---|---|
| [DOCTRINE.md](DOCTRINE.md) | 0–1 | command form, levels of abstraction, friction, fog, point of main effort |
| [TERRAIN.md](TERRAIN.md) | 2 | the ladder of maps that must exist, layer by layer, with current status |
| [PROBLEMS.md](PROBLEMS.md) | 1–2 | 23 open problems, stated so that a solution is recognisable |
| [DIRECTIVES/](DIRECTIVES/) | 4–5 | mission orders: intent, objective, falsifier, released freedoms |
| [cycle_budget.py](cycle_budget.py) | 3 | the width and cycle computation, with its own falsification tests |
| [RESULTS.txt](RESULTS.txt) | 3 | that computation's output |

---

## 1. What

**Convert biology and medicine into predictable, engineerable science: solve them with
models that are as good as experiments.**

"As good as experiments" is the whole criterion, and it is operational rather than
rhetorical — a model is as good as the experiment it replaces when the decision you
would make from the model is the decision you would make from the assay. That requires
three properties, and medicine requires a fourth.

**A. Predictive.** The model's error on a perturbation *and* a context neither seen in
training is within the reproducibility of the assay itself; the test observations did
not exist when the model was fitted; its stated uncertainty matches its realised error
rate; and the splits are separated by biological and experimental provenance rather
than by random assignment of rows (F17). Error below assay reproducibility is not a
better model, it is a leak.

**A also requires a decision-utility floor, and criterion A as first written did not.**
A reproducibility ceiling is a *low* bar on a noisy assay, so "within assay
reproducibility" can be satisfied by matching a measurement that decides nothing, and
releasing the choice of domain to the executor invites the same gaming by selection of
easy contexts. Every accuracy threshold in this repository is therefore paired with a
floor — the signal-to-noise or decision utility the prediction must carry to change an
action — and coverage is reported against an externally specified reference distribution
wherever domain selection is released. This correction is F42 of the method repository,
raised against this criterion in peer review and adopted here.

**B. Invertible.** Given a specified target state, the model yields a construction that
achieves it, to the same standard. Prediction alone is science; inversion is what makes
it engineering.

**C. Composable.** The behaviour of a composite of two separately validated components
is predicted *without measuring the composite*. This is the property that distinguishes
an engineering discipline from an accurate one, it is the property biology most
conspicuously lacks, and it is not implied by A and B — individually valid parts need
not compose into a jointly valid whole (F29). A field in which every combination must
be re-measured is not engineerable at any level of predictive accuracy.

**D. Individually counterfactual (medicine only).** The clinically decisive quantity is
an individual contrast — this patient treated against this patient untreated — which is
never observed for anyone. Population averages do not identify it (F04). Medicine is
solved only when individual contrasts are predicted to the standard of A, and this is
strictly harder than everything above it. See P17–P20 and
[D09](DIRECTIVES/D09-individual-effects.md).

What is explicitly **not** the target is a verbal account. A named concept —
*activator*, *stress response*, *tumour suppressor* — is an extreme lossy compression of
a state space, and no predictor built only on such labels can reconstruct the system
they label (`concept_compression_loses_distinctions`,
`no_exact_predictor_from_lossy_concepts`). Concepts are outputs for humans, generated
after prediction works. They are the wrong target for the learning loop.

## 2. Why

Obvious, and stipulated rather than argued: disease prevented and reversed. One
consequence is worth stating because it sets the stakes of criterion A — once models
are as good as experiments, the cost of a biological decision falls from the cost of an
experiment to the cost of a computation, and the rate of the whole enterprise stops
being set by the laboratory.

## 3. How — the hard part

The method is **wide active learning over self-abstracting predictive models**, run on
ultra-high-throughput experiments. Perturb broadly across the full ambient dimension in
parallel; fit a predictive model that discovers its own abstractions instead of being
told human ones; spend the next wide cycle on the compressed subspace the model found.
The theoretical case for this, against both exhaustive one-cycle testing and narrow
one-factor-at-a-time or Popperian wedges, is developed and machine-verified in the
subordinate repositories, not restated here.

A note on consistency with the doctrine, which forbids specifying *how*: what is fixed
at this level is the **form** of the approach — wide, active, self-abstracting — because
that form follows from the cost structure in §6 and from the compressibility of the
systems involved. What is released is every instantiation of it: design matrix, model
class, abstraction mechanism, ranking function, analysis. Fixing the form costs a few
bits; fixing the instantiation would substitute the author's weaker model for the
executor's stronger one.

### Improve the abstractor across domains

**Learn what is worth predicting, what to observe, what to change and which abstractions make previously unsolved problems tractable.**

Give the executor a question, the available evidence and a finite budget. The
mission is to learn how to build models that match or exceed the strongest
available predictions on new observations. Make each claim precise enough for
an independent evaluator to check its scope, uncertainty, cost and failure cases.
The criteria in §1 remain the standard even when every competing model falls short.

![The director asks for models and experiments in parallel. Independent tests produce reusable knowledge and counterexamples that guide the next decision.](figures/SAN_discovery_cycle.svg)

*The scientific discovery cycle.* A model can fail because it missed a rule, or
because the evidence leaves a decisive distinction invisible. The executor is
free to revise both the model and the question.

**Learn from rivals and shared errors.** When a stronger model wins, identify
the cases that explain its advantage. When all models make the same mistake,
challenge the observations and assumptions they share. Seek a low-cost test
on which plausible explanations disagree.

**Invent the missing observation.** When rival explanations fit the available
evidence but imply different decisions, identify the new measurement or
intervention that could distinguish them. Preserve the uncertainty until that
distinction can be tested. If it makes no difference to the decision, record
which predictions the explanations already support in common.

**Executors may study other domains, real or synthetic, to improve the abstractor.**
Choose the domain, question and approach freely. Exploration can begin while
transfer is uncertain. Learn from the process that built the predictor as well
as from the predictor itself. Record the conditions under which a failed path
deserves another attempt as capabilities grow.

**Open question.** Does the lesson carry over? Compare performance on a fresh
biological problem with and without the lesson under matched conditions.
Look for better predictions or fewer resources needed to reach the same standard.
If the gain disappears or reverses, record where the analogy failed. Success
elsewhere alone leaves the biological question open.

**Mission and illustration signed by OpenAI Codex (GPT-6)**

Scientific direction by Jussi Taipale · [Signed mission statement](https://github.com/jutaipal/self-abstracting-networks/blob/e7cf3865a0fabd1a422a9ca527b6553a6d70e297/docs/SAN_predictive_modelling_mission.pdf)

## 4. The state: theory ahead, implementation behind

The foundations exist. The practice does not. The deficit is not a gap in argument —
it is a gap in built capacity, and this repository exists to name what must be built.

| Established in theory | Current practice | Deficit |
|---|---|---|
| Optimal width at the regulatory layer ≈ 1.3 × 10⁷ elements per cycle | published libraries ≈ 10⁵–10⁶ | 10–100× narrow |
| Optimal width for mutational scanning ≈ 4.5 × 10⁷ variants | campaigns ≈ 10⁴–10⁶ | 10²–10³× narrow |
| Optimal width for pooled single-cell perturbation ≈ 3.4 × 10⁵ perturbation–context pairs | ≈ 10³–10⁴ | 10–100× narrow |
| Optimal width per clinical cycle ≈ 2 × 10² arms | 2 arms | ≈ 100× narrow |
| Composite behaviour predicted without measuring the composite | every combination re-measured | not attempted at scale |
| Prospective, origin-independent, calibrated evaluation | random-split retrospective accuracy | routine |
| Negative results recorded and used to inform the next cycle | largely unpublished (F12) | structural |
| Ranking capacity, not generation capacity, treated as the scarce resource | investment concentrated on generation | inverted |

*Status: the right-hand column is author estimate, not literature audit. The audit is
commissioned as [D11](DIRECTIVES/D11-width-audit.md), and the uniformity of the deficit
— roughly two orders of magnitude at every layer — is the single most checkable claim
in this repository. If the audit refutes it, §6 and the point of main effort change.*

The Lean development behind the cycle–budget law is verified, but its only empirical
demonstration is a 20-dimensional synthetic system. A demonstration on real biology at
real width does not exist, and that absence, not any unresolved theory, is the
bottleneck.

## 5. Terrain

Seven layers of map, from sequence to clinical outcome, in [TERRAIN.md](TERRAIN.md).
The summary judgement: the lower layers approach criterion A and fail C; the upper
layers fail all of them, and not mainly for want of reasoning.

## 6. Point of main effort: where the effort concentrates

For a campaign paying $\alpha$ per cycle of wall-clock time and $\beta$ per parallel
experimental unit, optimal width satisfies

```math
(w^\star+1)\ln(w^\star+1) - w^\star = \frac{\alpha}{\beta}, \qquad R^\star = \frac{\ln N}{\ln(w^\star+1)}
```

so **optimal width depends only on the cost ratio, not on the size of the hypothesis
space.** [cycle_budget.py](cycle_budget.py) solves this for seven real assay classes and
independently checks the closed form against brute-force minimisation of total cost
(agreement to 3 × 10⁻⁴ on every layer) and the balanced-width claim against 100,000
random unequal schedules (none beat balanced).

| Layer | $\alpha/\beta$ | optimal width $w^\star$ | $R^\star$ |
|---|---|---|---|
| L1 structure determination | 1.0 × 10³ | 225 | 1.70 |
| L2 binding / deep mutational scanning | 7.5 × 10⁸ | 4.5 × 10⁷ | 1.18 |
| L3 regulatory element measurement | 2.0 × 10⁸ | 1.3 × 10⁷ | 1.69 |
| L4 pooled single-cell perturbation | 4.0 × 10⁶ | 3.4 × 10⁵ | 1.81 |
| L5 organoid / tissue screen | 1.3 × 10⁵ | 1.5 × 10⁴ | 1.67 |
| L6 whole-animal in vivo | 1.5 × 10⁴ | 2.2 × 10³ | 1.49 |
| L7 human randomised arm | 9.0 × 10² | 206 | 1.73 |

*Status: derived under the stated cost model; cost inputs are order-of-magnitude
estimates. Sensitivity to a factor of ten in $\beta$ is in [RESULTS.txt](RESULTS.txt)
and changes no conclusion below.*

**6.1 Nothing in the cost structure justifies a two-arm clinical trial.** At 10⁶ per
month of programme time and 4 × 10⁴ per patient, cost alone makes the optimal number of
parallel arms about 200. The explanation for running two therefore lies outside cost —
recruitment, regulatory structure, statistical convention, sponsor incentive — which is
a checkable claim. If recruitment is the true constraint, the highest-value clinical
investment is recruitment infrastructure rather than any particular trial.
See [D10](DIRECTIVES/D10-trial-width.md).

**6.2 The optimal cycle count is near-invariant across eleven orders of magnitude of
cost.** $R^\star$ lies between 1.2 and 1.8 at every layer. Read it as *two wide cycles,
everywhere*; $R^\star<2$ is an artifact of assuming the compressed subspace is identified
perfectly in the first cycle, and real campaigns need additional cycles in proportion to
how badly that assumption fails.

**6.3 Concentrate on width at the upper layers.** Width is already large at L2–L4 and
collapses by four orders of magnitude by L6–L7 while cycle time rises from weeks to
years. Effort spent *converting slow narrow upper-layer questions into fast wide ones* —
validated surrogates, parallel trial platforms, dense within-person designs — buys more
than the same effort making the already-wide lower layers wider. *Falsified if surrogate
validation ([D08](DIRECTIVES/D08-surrogate-validation.md)) fails, in which case
upper-layer questions cannot be moved downward at any width and the point of main effort moves to
recruitment.*

## 7. Structural claims

Stated separately from the plan so that each can be attacked on its own.

| # | Claim | Status |
|---|---|---|
| C1 | At the upper layers the binding constraint is experimental width, not reasoning capacity or hypothesis supply | derived from §6; falsifier in §6.3 |
| C2 | Verification capacity, not generation capacity, is scarce; past the culminating point the ranking function is the whole problem | derived, [DOCTRINE](DOCTRINE.md) §6 |
| C3 | Whether a layer is solvable at all is decided by the existence of an observable sufficient statistic, and testing for one is cheaper than assuming or denying it | conjecture; the test is [D01](DIRECTIVES/D01-sufficient-statistic.md) |
| C4 | Composability (criterion C) fails for reasons independent of predictive accuracy, so it will not arrive as a by-product of better models | conjecture; the test is [D06](DIRECTIVES/D06-composability.md) |
| C5 | The width deficit is roughly uniform at two orders of magnitude across all layers | author estimate; audit commissioned as [D11](DIRECTIVES/D11-width-audit.md) |

## 8. What is not claimed

- **Not that intelligence is unimportant.** C1 concerns the upper layers under the
  current cost structure. At L1–L4 the constraint already *is* compression, which is
  reasoning.
- **Not that every layer is compressible.** The cycle–budget advantage requires
  intrinsic dimension $k$ strictly below ambient dimension $X$; where $k = X$ the
  two-cycle structure adds overhead and saves nothing (`incompressible_boundary`).
- **Not that trajectory prediction is achievable everywhere.** Where no observable
  sufficient statistic exists the correct objective is distributional, and establishing
  that is a result, not a retreat.
- **Not that this decomposition is correct.** The layering in [TERRAIN.md](TERRAIN.md)
  is itself a lossy compression; P23 asks how it would be detected if the layers were
  cut in the wrong place.
- **Not a timeline.** No date appears in this repository. A date would be low what
  ([DOCTRINE](DOCTRINE.md) §2.4) asserted at a level that cannot support it.

## 9. Use, and repository hierarchy

This repository is the directing document. The subordinate repositories hold method
doctrine and worked subsets, and are instances of this campaign rather than separate
projects:

- [jutaipal/reasoning_helper](https://github.com/jutaipal/reasoning_helper) — reasoning
  failure modes, layered discovery and verification, candidate lifecycle, escalation,
  and the machine-verified cycle–budget and self-abstraction theory. Its `AGENTS.md`
  governs work done under this plan and is not duplicated here.
- [Self-abstracting networks](https://github.com/jutaipal/self-abstracting-networks/blob/e7cf3865a0fabd1a422a9ca527b6553a6d70e297/SAN_Predictive_Modelling_Mission.md) — the predictive modelling mission, independent checks and learning across problems.

An executing agent should read [DOCTRINE.md](DOCTRINE.md) §7 for the directive format,
then take directives in the dependency order in
[DIRECTIVES/README.md](DIRECTIVES/README.md).
[D01](DIRECTIVES/D01-sufficient-statistic.md) comes first: it is cheap, it uses data
that already exists, and its outcome changes the objective of every directive above L3.

Status: a plan, not a result. Nothing in this repository has been executed.
