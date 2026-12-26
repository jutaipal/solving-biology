# Terrain

The maps that must exist, and the state of each. This is level 2: it names which
predictive maps the campaign requires, and it is expected to stay valid for about a
decade. It names no instrument.

Criteria **A** (predictive to assay reproducibility), **B** (invertible), **C**
(composable without re-measuring the composite) and **D** (individual counterfactual)
are defined in [README](README.md) §1.

> *Status of this document: author assessment, not a literature audit. Every status cell
> below is a claim that can be checked and several are probably wrong. The audit is
> commissioned as [D11](DIRECTIVES/D11-width-audit.md); until it reports, treat the
> table as a hypothesis about the field rather than a description of it.*

---

## The ladder

| | Map | A | B | C | Binding constraint |
|---|---|---|---|---|---|
| **L1** | sequence → structure and conformational ensemble | partial | partial | ✗ | no high-throughput ensemble measurement exists |
| **L2** | sequence, structure → interaction parameters | partial | partial | ✗ | context coverage; absolute-scale calibration |
| **L3** | genome, context → molecular state | ✗ | ✗ | ✗ | element × context combinatorics; latent chromatin state |
| **L4** | molecular state, perturbation → cell behaviour | ✗ | ✗ | ✗ | perturbation × context width; unobserved cell history |
| **L5** | cells → tissue and organ behaviour | ✗ | ✗ | ✗ | non-destructive state readout; intrinsic stochasticity |
| **L6** | organism → physiological and disease trajectory | ✗ | ✗ | ✗ | cycle time equals a lifetime |
| **L7** | intervention → individual outcome | ✗ | ✗ | ✗ | counterfactual identifiability; recruitment |

Read downward: the maps are not independent, and a failure at L3 is inherited by
everything above it. Read across: **composability fails at every layer, including the
layers where prediction is working.** That pattern is the evidence for C4 — that
composability is not arriving as a by-product of predictive accuracy.

---

## L1 — Sequence to structure and ensemble

**Where it stands.** For single, well-folded domains, predicted static structure is at
or near the reproducibility of experimental determination, which is the first case in
biology of a model meeting criterion A. That success is real and is the existence proof
for the whole programme.

**Where it stops.** A static structure is a lossy summary of a conformational ensemble.
Disorder, allosteric populations, membrane context, and the redistribution of an
ensemble on ligand binding are not predicted to assay reproducibility, and the deeper
problem is that there is no wide assay for an ensemble to be predicted *against* —
criterion A cannot be evaluated where the measurement does not exist. This is the
clearest case in the terrain of a **measurement-limited** layer, and no quantity of
compute addresses it.

**Composability.** The structure of a complex is not reliably obtained from the
structures of its parts. Interfaces reorganise.

## L2 — Sequence and structure to interaction parameters

**Where it stands.** Relative binding preferences within a studied family are often
predicted well. Width here is the highest in biology: pooled selection and sequencing
make the marginal cost per variant essentially free, which is why $\alpha/\beta \approx
10^9$ and optimal width ≈ 4.5 × 10⁷.

**Where it stops.** Absolute affinities and rate constants on a calibrated scale;
specificity in the presence of competitors at physiological concentration; cooperativity
between sites. The field measures relative enrichment and reports it as specificity,
which is a representation-imposed quantity rather than a measured one (F03, F35).

**Composability.** Cooperative binding is the canonical failure: two sites
characterised separately do not predict the pair. This makes L2 the cheapest layer in
which to run a decisive composability experiment, which is why
[D06](DIRECTIVES/D06-composability.md) is sited here rather than higher.

## L3 — Genome and context to molecular state

**Where it stands.** This is the regulatory code, and it is the layer where the
campaign's central difficulty is clearest. Models predict held-out elements within cell
types they were trained on. They do not predict the same element in a cell type held
out, which is the condition criterion A actually requires.

**Why it is hard in a specific way.** The ambient space is elements × contexts ×
trans-factor states, and the question is not whether it is large — it is whether the
part that matters is low-dimensional *and observable*. Chromatin accessibility,
modification state and factor abundance are the candidate sufficient statistic; whether
conditioning on them renders expression independent of unmeasured history is an open
empirical question and the subject of [D01](DIRECTIVES/D01-sufficient-statistic.md).

**Composability.** Composite regulatory elements are not predicted from their parts, and
the field's standard response is to measure the composite. Under criterion C that is a
statement that the layer is not engineerable.

**Note.** The worked subset in
[jutaipal/reasoning_helper](https://github.com/jutaipal/reasoning_helper) sits here:
the helical-phase and spacing-grammar work is a set of negative results about one
candidate low-dimensional structure at this layer, and negative results at the right
resolution are exactly what the plan requires of a first cycle.

## L4 — Molecular state and perturbation to cell behaviour

**Where it stands.** Pooled single-cell perturbation measures ~10³–10⁴ perturbations in
one or a few contexts. Models fitted to this predict seen perturbations in seen
contexts and degrade sharply outside both.

**Where it stops.** The quantity of interest is the response surface over perturbation
× context, and the current coverage of that surface is a vanishing fraction. Cell
history — cycle phase, prior signalling, position of origin — is causally relevant and
largely unmeasured, so this layer is also a candidate for a fog-limited cap rather than
a data-limited one.

**Composability.** Combination perturbations are not predicted from singles beyond
simple additive regimes, and the interesting cases are exactly the non-additive ones
(F29, and `additive_concepts_cannot_predict_interaction`).

## L5 — Cells to tissue and organ behaviour

**Where it stands.** Essentially unmapped under criterion A. Morphogenesis, tissue
mechanics, immune repertoire dynamics and regeneration are described, not predicted.

**Where it stops.** Two distinct barriers that should not be conflated. First,
**measurement**: there is no non-destructive readout of the full molecular and
mechanical state of a developing tissue, so the conditioning set for any prediction is
severely incomplete. Second, **genuine stochasticity**: some outcomes at this layer may
be predictable only in distribution, in which case trajectory-level prediction is the
wrong objective and pursuing it wastes the campaign's budget. Separating these two is
the purpose of siting [D07](DIRECTIVES/D07-distributional-limit.md) here.

**Inversion.** Organoids are grown by coaxing, not designed. There is no specification
language for a tissue.

## L6 — Organism to physiological and disease trajectory

**Where it stands.** Unmapped under criterion A. Disease progression and ageing are
characterised by population statistics, which do not identify individual trajectories
(F04).

**Where it stops.** This is where $\alpha$ explodes: the natural cycle time of a
whole-organism question is a substantial fraction of the organism's life, so the
cycle-cost term dominates and the optimum moves to very wide batches that the field
does not run. Everything that converts an L6 question into an L4 or L5 question with a
*validated* mapping is worth more than an improvement in L6 modelling, which is the
argument of [D08](DIRECTIVES/D08-surrogate-validation.md).

## L7 — Intervention to individual outcome

**Where it stands.** This is medicine, and it fails criterion D structurally rather than
for want of effort: the individual contrast is never observed. Average treatment effects
in a trial population are a different estimand, and a model that predicts them perfectly
has not predicted what a clinician needs.

**Routes that do not require the impossible.** Within-person randomisation and dense
repeated crossover make the individual contrast estimable for conditions that recur and
treatments that wash out; run in parallel at the width §6 of the README computes,
these are a wide experiment rather than a collection of anecdotes. See
[D09](DIRECTIVES/D09-individual-effects.md) and [D10](DIRECTIVES/D10-trial-width.md).

---

## Cross-cutting: the state-variable problem

Every map above presumes that the state variables are known. They may not be. Candidate
missing state includes non-canonical open reading frames and the products they encode,
the unannotated metabolome, RNA and protein modification states, mechanical stress,
transmembrane electrical state, and spatial position itself. An unmeasured state
variable does not announce itself as missing: it appears as irreducible noise, and is
therefore indistinguishable from a reproducibility ceiling or from genuine stochasticity
without a deliberate test.

This is the reason [D02](DIRECTIVES/D02-unknown-state.md) exists, and the reason it is
sited early despite looking like basic cataloguing. A campaign that compresses the wrong
state space will converge confidently to the wrong map, and the failure mode is silent
(F41: observed dimensionality is not generative complexity; F23: non-detection is not
absence).
