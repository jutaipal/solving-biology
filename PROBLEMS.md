# Twenty-three problems

> *Wir müssen wissen. Wir werden wissen.* — Hilbert, 1930

Hilbert's 1900 list worked because each problem was stated so that a solution would be
**recognisable**. That is the only property required here. A problem in this list must
be specific enough that its solver and its critics would agree afterwards that it had
been solved, and general enough not to name an instrument.

Each entry gives the problem, why it obstructs the campaign, and **solved when** — the
condition under which it may be struck off. Status labels follow the convention of the
subordinate repository: *open*, *partially solved*, *solved for a special case*, or
*possibly ill-posed*.

Criteria A, B, C and D are defined in [README](README.md) §1; layers L1–L7 in
[TERRAIN.md](TERRAIN.md).

---

## I. Foundations — what is knowable at all

### P1. The observable sufficient statistic
For each layer, does there exist a statistic, measurable without destroying the system,
conditioning on which the outcome is independent of the unobserved state? Everything
else in the campaign depends on the answer, because where no such statistic exists the
layer is capped below the reproducibility ceiling and no quantity of data, width or
intelligence raises it.
**Solved when:** for a given layer, either a statistic is exhibited and prediction
conditioned on it reaches assay reproducibility prospectively, or a lower bound on
residual conditional entropy is established that provably exceeds that ceiling.
*Status: open at every layer. Commissioned as [D01](DIRECTIVES/D01-sufficient-statistic.md).*

### P2. The reproducibility ceiling
"As good as an experiment" is a number, and that number is not published for most
assays. Determine, per assay class, the irreducible variance of repeating the
measurement under deliberately varied nuisance conditions — operator, lot, site, day —
as opposed to technical replication, which understates it.
**Solved when:** each layer has a ceiling estimated from varied-nuisance repetition,
with its own uncertainty, against which model error can be compared.
*Status: open; cheap; blocking, because criterion A is unevaluable without it.*

### P3. Stochasticity against ignorance
Given a system whose outcome varies under apparently identical conditions, decide
whether the variation is intrinsic or caused by unmeasured state. The two are
observationally equivalent under passive measurement, so the problem is to find the
intervention or design that separates them.
**Solved when:** a decision procedure exists with stated operating characteristics,
validated on positive and negative controls where the answer is known by construction.
*Status: open. Confusing these two misdirects the entire upper half of the campaign:
one calls for more state measurement, the other for abandoning trajectory prediction.*

### P4. Intrinsic dimension
Determine the intrinsic dimension $k$ of each map, as distinct from its ambient
dimension $X$. The cycle–budget advantage, and therefore the whole argument for wide
active learning, is void where $k = X$.
**Solved when:** $k$ is estimated per layer with an interval that is stable across
independent measurement modalities, and the estimate's sensitivity to assumed sparsity
is reported.
*Status: open. Note the trap: estimators of $k$ that condition on the same features used
to select the data recover imposed structure (F35).*

### P5. The identifiability frontier
Partition the maps into: identifiable from observation alone; identifiable only with
intervention; and not identifiable even under unlimited intervention. The third class
is where effort is wasted silently.
**Solved when:** each layer is assigned to a class, with proof or explicit counterexample
for the assignment.
*Status: open; partially answered by existing causal theory, unapplied here.*

## II. The layers

### P6. Conformational ensembles at width
Devise a measurement that returns the conformational ensemble — not a single
representative structure — for of order 10⁴ or more sequences per cycle. This is a
measurement problem, and it is listed because no amount of modelling progress can
substitute for the absence of the thing models would be scored against.
**Solved when:** such an assay exists, with a published reproducibility ceiling (P2).
*Status: open. The clearest measurement-limited bottleneck in the terrain.*

### P7. Calibrated interaction parameters at width
Obtain absolute, calibrated binding and rate constants at pooled-sequencing width,
rather than relative enrichment. Enrichment is partly a property of the selection
procedure, and reporting it as specificity rediscovers imposed structure (F03).
**Solved when:** a pooled assay returns parameters on an absolute scale that agree with
low-throughput reference measurements within the reference method's own error.
*Status: open; special cases solved for individual systems.*

### P8. The cis-regulatory code across unseen contexts
Predict a regulatory element's quantitative activity in a cell type absent from
training, to assay reproducibility.
**Solved when:** criterion A is met with cell types held out by provenance, not
sampling, and the result survives the matched-null analysis applied identically (F35).
*Status: open. Held-out-element performance within trained contexts is routinely
reported and does not address this problem.*

### P9. Minimal description of cellular context
What is the smallest description of a cellular context sufficient to predict regulatory
output? This is P1 instantiated at L3, and it is listed separately because it has a
constructive form: find the statistic, do not merely prove it exists.
**Solved when:** a context description is exhibited whose predictive sufficiency is
demonstrated prospectively in contexts absent from its own derivation.
*Status: open.*

### P10. The perturbation–context response surface
Predict the response to a perturbation not seen in training, in a context not seen in
training. Single-axis generalisation does not imply joint generalisation, and joint is
what is needed.
**Solved when:** criterion A is met on the doubly-held-out quadrant specifically, which
must be reported separately from the two singly-held-out margins.
*Status: open. Most reported evaluations collapse the quadrants (F24).*

### P11. Cell fate under unobserved history
Predict a cell's behaviour when its prior history — cycle phase, signalling history,
tissue of origin — is only partially observed, or establish that this is capped.
**Solved when:** either prediction reaches the ceiling conditioned on observable state,
or the cap is quantified under P1.
*Status: open.*

### P12. Morphogenesis as prediction
Predict the geometry and cellular arrangement of a developing tissue from its initial
conditions, at whatever resolution P3 shows to be the right objective — trajectory if
deterministic, distributional if not.
**Solved when:** criterion A is met for geometry at a stated resolution, on initial
conditions outside the training set.
*Status: open; arguably the hardest entry in the list.*

### P13. Non-destructive state readout
Measure the molecular state of living tissue without destroying it. Every upper-layer
prediction conditions on a state that is currently obtainable only by killing the
system, which forecloses the repeated within-sample measurement that identification
requires.
**Solved when:** an assay returns a state description sufficient for P1 at the layer,
repeatedly, on the same living specimen.
*Status: open; measurement-limited; the single highest-leverage instrument in the plan
if achieved.*

### P14. Long-horizon trajectory from a bounded window
Predict an individual's physiological trajectory over years from dense observation over
a short window, or establish the horizon beyond which this is impossible.
**Solved when:** prospective prediction at a stated horizon meets criterion A, or a
predictability horizon is established with its error bound.
*Status: open. Note that a horizon result is a success, not a failure, and redirects
L6–L7 effort toward repeated short-window re-estimation.*

## III. Engineering

### P15. The composition problem
Predict the behaviour of a composite of separately validated components without
measuring the composite. This is criterion C, it fails at every layer of the terrain
including layers where prediction succeeds, and until it is solved the field remains
accurate rather than engineerable.
**Solved when:** for a nontrivial and antecedently specified class of compositions,
composite behaviour is predicted prospectively to assay reproducibility from part
characterisations alone.
*Status: open. Commissioned at its cheapest site as [D06](DIRECTIVES/D06-composability.md).*

### P16. A specification language
Define a language in which a desired biological state can be stated precisely enough
that inversion is a well-posed problem. Engineering disciplines have one; biology has
none, which is why criterion B is usually attempted as screening rather than design.
**Solved when:** a language exists in which targets can be written, two independent
designers produce specifications that agree on what is required, and the inverse problem
has a stated solution concept.
*Status: open; possibly ill-posed in general, and more likely tractable per layer.*

## IV. Medicine

### P17. Identifiability of the individual treatment effect
Under what assumptions, and with what designs, is the individual contrast identified
rather than bounded? Where it is only bounded, how tight can the bounds be made?
**Solved when:** necessary and sufficient conditions are stated, and the achievable
bound is characterised for designs that are actually runnable.
*Status: open; partially answered in causal inference theory and largely unexploited
clinically.*

### P18. Within-person designs at width
Run within-person randomised designs in parallel at a width of 10³–10⁵, so that
individual contrasts are estimated as a wide experiment rather than collected as
anecdote.
**Solved when:** such a platform operates, and its estimates reproduce on re-randomisation
within the same individuals.
*Status: open; no fundamental obstacle identified, which makes it an implementation
problem rather than a scientific one.*

### P19. Surrogate validity
Determine which measurable quantities in cells, organoids and animals predict human
clinical outcome, and with what transfer error. Without this the ladder does not reach
medicine at any level of lower-layer accuracy, and the campaign's Schwerpunkt depends
on the answer.
**Solved when:** for a stated set of surrogates and indications, transfer error is
quantified prospectively against human outcome, including the cases where the surrogate
fails.
*Status: open. Commissioned as [D08](DIRECTIVES/D08-surrogate-validation.md). The
existing evidence is heavily selected toward surrogates that worked (F12).*

### P20. The prevention estimand
State and identify the effect of an intervention on a disease that has not yet begun.
This is a counterfactual over a trajectory rather than over a state, and it is the
estimand that matters most for the campaign's purpose while being the least well posed.
**Solved when:** the estimand is formally stated, its identification conditions given,
and an estimator demonstrated on a case where long-run outcome is eventually observed.
*Status: open.*

## V. Method and epistemics

### P21. The ranking problem
Given more candidate hypotheses than can be tested in a cycle, construct a selection
rule whose chosen batch maximises information per cycle, with guarantees rather than
heuristics. Past the culminating point this *is* the campaign: an executor generating
10⁹ candidates against a laboratory deciding 10³ has a ranking problem, not a
generation problem.
**Solved when:** a selection rule is exhibited with a proved bound on information per
cycle under stated assumptions, and it beats strong baselines on real wide data.
*Status: open; adjacent theory exists in batched active learning and is not applied at
this scale.*

### P22. Negative-result accounting
Build the arrangement in which a negative result is as recoverable as a positive one,
and quantify what the current loss costs the field in misdirected effort.
**Solved when:** the loss rate is measured, and an arrangement is demonstrated in which
a campaign's negative results are machine-readable inputs to the next cycle.
*Status: open; social and infrastructural rather than scientific, which is not a reason
to omit it (F12).*

### P23. Decomposition error
How would it be detected that the layer decomposition in [TERRAIN.md](TERRAIN.md) is
cut in the wrong places? The decomposition is itself a lossy compression chosen by its
authors, and the campaign inherits whatever error it contains.
**Solved when:** a procedure exists that compares alternative decompositions on
predictive grounds rather than on familiarity, and it has been run on at least one
serious alternative.
*Status: open. The honest expectation is that the current cut is wrong somewhere, and
that it will be wrong in a way that looks like a layer that stubbornly fails to solve.*

---

## Problems deliberately excluded

Three categories were considered and left out, with reasons, so the omissions are
visible rather than silent:

- **Problems whose statement names a technology.** These are low what
  ([DOCTRINE](DOCTRINE.md) §2.4) and would not survive their first cycle.
- **Problems of the form "understand X".** Not recognisable when solved, and in conflict
  with [README](README.md) §1 on verbal accounts as targets.
- **Problems requiring a date.** No entry here carries one.
