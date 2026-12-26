# Doctrine

How instructions in this repository are written, and why they are written that way.

This document is about *command form*, not biology. The biology is in
[TERRAIN.md](TERRAIN.md), the objectives in [DIRECTIVES/](DIRECTIVES/), the unsolved
questions in [PROBLEMS.md](PROBLEMS.md).

---

## 1. The problem of instructing a more capable executor

Every instruction in this repository is addressed to an executor assumed to reason
better than its author, and to a laboratory assumed to run experiments its author
cannot. This inverts the normal direction of specification. A plan that tells such an
executor *how* to proceed can only subtract: it substitutes the author's weaker model
for the executor's stronger one, and it discards the local information the executor
will hold at execution time and the author never will.

### Command by intent

The same inversion has an exact precedent. Moltke the Elder commanded armies whose
corps commanders held information he could not obtain within the latency of the
telegraph. He resolved it by giving orders of a particular shape: each stated the
objective to be reached and the intent behind it, then stopped, leaving the method to
the officer on the spot. The doctrine that grew from this is **command by intent** —
assign the mission, withhold the method.

It is worth being exact about why this works, because the obvious reading of it is
wrong. Command by intent is not vagueness, and it is not a polite way of admitting the
author does not know what to do. It is *more* precise than a conventional order about
the objective and about what would count as reaching it, and silent only about the
route. Four claims carry it, and all four transfer to this campaign.

1. **The executor holds information the author cannot.** The officer at the front sees
   the ground; the commander sees a map drawn yesterday. An order fixing the method
   substitutes the stale picture for the live one. Here the executor sees the result of
   the first wide cycle, which the author of the directive, writing beforehand, cannot.

2. **Intent survives what instruction does not.** When circumstances invalidate a task,
   an executor told only *what* to do is stuck, and will either do something useless
   correctly or stop. An executor told *why* can derive a new task that serves the same
   purpose. This is the most valuable property of the form, and it is why every
   directive here opens with a purpose from which a different objective could be
   re-derived.

3. **Specification is not free.** Every constraint imposed from above removes a degree
   of freedom below. Where the author's model is the worse model, each added constraint
   costs accuracy. Genuine prior knowledge cannot hurt when it is correctly integrated;
   the damage comes from the rigidity with which it is injected, not from the
   information it contains.

4. **Discretion and responsibility travel together.** An executor free to choose the
   method owns the outcome. One following a prescribed method owns nothing, and reports
   compliance rather than result. Compliance reporting is the most expensive failure
   available to a research campaign, because the next cycle is planned on it and the
   failure is invisible until the plan has already been built on the report.

The price is real and should be stated. Command by intent requires the objective and
its falsifier to be unambiguous, since they are now carrying the whole weight that a
detailed order would have spread across its instructions. A vague objective combined
with a free method is not this doctrine; it is an abdication, and it produces activity
that cannot be evaluated. Hence the insistence throughout this repository that every
directive carry an accuracy threshold, a unit of independence, and the observation that
would retire it.

> No plan of operations reaches with any certainty beyond the first encounter with the
> enemy's main force. — Moltke, 1871

The experimental counterpart is exact and is the reason this repository is structured
as directives rather than as a plan: no research plan reaches with any certainty
beyond the first wide experiment it commissions. The wide experiment is commissioned
precisely because its result cannot be predicted; if it could, it would not be worth
running. A plan whose later stages are specified in detail is therefore making a claim
it has itself denied.

**Consequence.** Specification stops at the point where the next cycle's result would
determine the answer. Beyond that point the repository specifies *recognition
conditions* — what the executor should look for, and what it should do in each case —
rather than actions.

**Form is not instantiation.** Withholding the method does not mean withholding the
*kind* of method. That the approach must be wide, active and self-abstracting follows
from the cost structure of the terrain and from the compressibility of the systems
involved, and is fixed at level 3; it costs a handful of bits. Which design matrix,
model class, abstraction mechanism, ranking function or analysis realises that form is
released entirely, because fixing it would substitute a weaker model for a stronger one.
The distinction matters here more than in war: the hard part of this campaign is
precisely the *how*, and the reason it is not written down is that it is hard, not that
it is unimportant.

---

## 2. Levels of abstraction: a derived hierarchy, not an asserted one

The familiar triple *why / what / how* appears to name three levels. It does not. It
is a **width-3 window** over a single relation — *is a means to* — holding over a
directed acyclic graph of arbitrary depth. Every node's *what* is its parent's *how*
and its child's *why*. The triple is indexical, like *here* and *there*: it labels
position relative to the speaker, not structure in the world.

Downward and upward horizons are asymmetric. **Downward**, specification still stops
one level down (Moltke, 1871), because prescribing lower-level method discards local
information the executor holds and the author does not. **Upward**, however, restricting
a lower-level operator to "one level up only" is a bandwidth-limited heuristic, not a
permanent discrete rule. How far upward an operator should hold context is governed by a
**continuous cost-governed context horizon** trading marginal context and reasoning cost
against intent decay across delegation hops ([PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md)
Part 3, trigger 5). As intelligence and context costs fall, practical operators can and
should hold the broader frame directly — up to top-level purpose — with compact
briefings serving to *lower* the cost of loading that frame rather than to restrict
access to it.

### 2.1 The principled form

A level is a **constraint set**. The hierarchy is a nested sequence

```math
C_0 \subset C_1 \subset C_2 \subset \cdots \subset C_n
```

where each level inherits its predecessor's constraints, **adds** some, and
**releases** the remainder as degrees of freedom. Then:

| Indexical word | Formal content |
|---|---|
| **why** | the constraints inherited, $C_{i-1}$ |
| **what** | the constraints this level adds, $C_i \setminus C_{i-1}$ |
| **how** | the degrees of freedom released to the level below |

This form has no depth limit and needs no new vocabulary per level. It also makes the
information content of a level measurable: a level's content is the number of bits it
adds.

### 2.2 Where a level boundary is real

Levels are not arbitrary slices of a continuum. A boundary exists where **both**
conditions hold:

1. **Timescale separation.** The two candidate levels have distinct lifetimes — the
   duration for which their specification stays valid. Equal lifetimes mean one level,
   not two.
2. **Information locality.** The lower agent holds knowledge the upper agent does not
   and cannot cheaply receive. Without asymmetry there is nothing to delegate.

Both criteria have a source, found after this section was written and cited here
because it states them better: Simon's near-decomposability, in which a hierarchy is real
where interaction *within* a level is fast and strong and interaction *between* levels is
slow and weak, so that the levels separate by timescale (Simon, 1962).

Two failure modes follow directly, and both are observable:

- **A level that adds no bits** is a restatement. It contributes only latency and
  distortion. In command this is the staff layer that paraphrases; in modelling it is
  the verbal concept that relabels without predicting.
- **A level that adds too many bits** over-constrains. It denies the executor the use
  of local knowledge, which is the failure Sutton identified: a hand-built prior that
  rigidly constrains a learner rather than informing it. Prior knowledge cannot hurt
  when correctly integrated; the damage comes from the rigidity of the injection, not
  from the information.

**Design rule.** A well-formed level adds the fewest bits consistent with
coordination. Every directive in this repository must state what it inherits, what it
adds, and what it releases. **A directive that cannot name what it releases is
over-specified and must be rewritten.**

### 2.3 The seven levels of this repository

Applying both criteria of §2.2 to this domain yields seven levels. The count is
derived from the timescale gaps and information asymmetries actually present; it is
not a chosen aesthetic, and a domain with different gaps would yield a different count.

| # | Level | Lifetime | Who holds the decisive information | Where it lives |
|---|---|---|---|---|
| 0 | **Purpose** | permanent | — (stipulated) | [README](README.md) §1 |
| 1 | **Criterion of solution** | decades | epistemology; assay reproducibility | [README](README.md) §2 |
| 2 | **Terrain decomposition** — which maps must exist | ~decade | biology as currently known | [TERRAIN.md](TERRAIN.md) |
| 3 | **Method form, point of main effort and width allocation** | years | assay cost structure $\alpha/\beta$ | [README](README.md) §3, §6; [cycle_budget.py](cycle_budget.py) |
| 4 | **Campaign directive** — one objective with its falsifier | several cycles | the directive's author | [DIRECTIVES/](DIRECTIVES/) |
| 5 | **Task** — the assay instantiation | one cycle | the laboratory | directive §Low what |
| 6 | **Method** — design, model class, analysis | within cycle | the executing reasoner | *released; never specified here* |

Levels 0–3 are binding on everything below. Level 4 is binding until its own falsifier
fires. Level 5 is expected to be discarded and rewritten after each cycle. Level 6 is
never written in this repository at all; a commit that specifies it is a defect.

### 2.4 The discriminator

A sentence belongs to **low what** (level 5) or below if it names a *means*: a
technology, a species, a cohort size, an instrument, an institution, or a cost. A
**high what** (levels 1–4) names only an estimand, a domain of validity, and an
accuracy threshold. This test is mechanical and should be applied to every sentence
added to this repository.

High what, correctly written, survives the replacement of every technology now in
existence. Low what should be expected not to survive its own first cycle.

---

## 3. Friction

Clausewitz's idea of friction is the difference between war on paper and war in fact: the
accumulation of small, individually trivial, individually unforeseeable impediments
that make the simple difficult. It is not error and not bad luck. It is the resistance
of the medium, and it is the reason a plan executed exactly as written is already
evidence that the plan was not ambitious enough to encounter the medium at all.

Experimental friction, with the corresponding failure mode from
[reasoning_helper/FAILURE_MODES.md](https://github.com/jutaipal/reasoning_helper/blob/main/FAILURE_MODES.md):

| Friction | Effect | Failure mode |
|---|---|---|
| Batch and plate structure | apparent effects that track processing order | F08, F13 |
| Reagent lot and cell line drift | prospective validation fails for non-biological reasons | F40 |
| Shared provenance between "independent" splits | inflated held-out performance | F17 |
| Selection into the dataset | association created by inclusion, not by biology | F11, F35 |
| Adaptive analysis over the same data | selected noise reported as signal | F16 |
| Assay reproducibility ceiling | an accuracy target that no model can reach | F09, F23 |
| Publication and reporting selection | a literature that misrepresents its own base rate | F12 |

**Doctrine.** Friction is budgeted, not deplored. Every directive states the
reproducibility ceiling of its assay, because a model cannot be required to predict
better than the measurement repeats; and every directive names the unit of
independence, because that unit — not the row count — sets the real sample size.

## 4. Fog

Clausewitz's fog is incomplete information about the present, as distinct from
uncertainty about the future. Its biological form is **latent state**: the molecular
configuration of a living cell cannot be read without destroying it, so for any
non-destructive measurement there is state that is present, causally relevant, and
unobserved.

Fog is not a nuisance here. It determines whether a layer is solvable at all, and the
question it raises is the first question in [PROBLEMS.md](PROBLEMS.md):

> For a given layer, does there exist an **observable sufficient statistic** — a
> quantity measurable without destroying the system, conditioning on which renders the
> outcome independent of the unobserved state?

If one exists, the layer is solvable with enough wide data and the only remaining
questions are cost. If none exists, the layer is capped below the reproducibility
ceiling, no quantity of data or intelligence will raise it, and the correct objective
changes from trajectory prediction to **distributional** prediction. Distinguishing
these two cases is cheaper than either, and must therefore come first.

## 5. Point of main effort

The point of main effort is where force is concentrated at the expense of everywhere
else. Concentration is only correct if the point is correctly chosen, and choosing it is
the whole of strategy.

This repository's reasoning about where to concentrate is in [README](README.md) §4
and is derived rather than asserted: the optimal experimental width $w^\star$ depends only
on the ratio of cycle cost to assay cost $\alpha/\beta$, and that ratio differs across
the layers of the terrain by roughly eleven orders of magnitude. The conclusion that
follows — that the binding constraint is *width at the upper layers*, not intelligence
and not hypothesis supply — is a consequence of the cost structure, and would be
overturned by a change in the cost structure. It is stated with its falsifier.

## 6. Economy of force and the culminating point

Two further Clausewitzian ideas transfer to experimental resource allocation:

- **Economy of force (H2 in [PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md)).** Budget
  spent raising certainty on an already well-measured quantity is budget not spent on an
  unmeasured orthogonal one. Under any strictly concave information gain, balanced
  allocation strictly dominates unequal "wedges" (**Lean 4–proven:**
  `wedge_never_optimal_any_concave_I` in
  [`OptimalActiveLearning.lean`](proofs/OptimalActiveLearning.lean); Jensen, 1906).
  Over-verification is not rigour; it is a wedge.

  Three exact boundary conditions break equal allocation — two of which are likewise
  **Lean 4–proven** in [`PrinciplesOfHow.lean`](proofs/PrinciplesOfHow.lean):
  1. **Non-uniform decision utility (Value of Information; Howard, 1966):** when stakes
     differ sharply across questions ($U_i \gg U_j$), the weighted objective
     $\sum_i U_i I_i(w_i)$ rationally concentrates effort on the high-stakes question
     (`value_of_information_breaks_equal_allocation`).
  2. **Systematic model bias and targeted randomisation (Fisher, 1935; Rubin, 1974):**
     when current models carry unquantified systematic bias on a high-stakes contrast, a
     targeted, model-free randomised intervention (such as an RCT) strictly reduces
     weighted decision loss even when globally less efficient in bits per unit
     (`rct_reduces_weighted_decision_loss`).
  3. **Sharp convex / phase-transition thresholds:** regimes where small $w$ yields zero
     information gain until a detection threshold is crossed.

- **The culminating point.** An advance has a point past which it weakens itself.
  Here it is the ratio of hypotheses generated to hypotheses decisively testable per
  cycle. Past that point additional generation lowers the posterior value of the whole
  campaign, because selection among untested candidates manufactures false positives
  faster than the laboratory retires them. An executor able to generate $10^9$
  candidates against a laboratory able to decide $10^3$ per cycle is past its
  culminating point, and its scarce resource is the **ranking function**, not the
  generator. (*Status: derived under stated assumptions; not Lean 4–formalised (suspect
  until formalised).*)

## 7. What a directive must contain

Every file in [DIRECTIVES/](DIRECTIVES/) states, in this order:

1. **Why** — the inherited purpose, in one sentence, from which the executor may
   re-derive a different task if this one proves impossible.
2. **High what** — the objective as estimand, domain of validity and accuracy
   threshold. No means named.
3. **Low what** — the current best known instantiation, explicitly marked replaceable,
   with the recognition conditions under which the executor should replace it.
4. **Released** — the degrees of freedom delegated. Required; a directive that cannot
   name these is over-specified.
5. **Friction** — reproducibility ceiling, unit of independence, matched null.
6. **Falsifier** — the observation that would retire the directive.
7. **Negative result** — what is to be recorded and published if the objective is not
   reached, since a directive whose failure produces nothing is a directive that
   cannot inform the next cycle.

A directive is a hypothesis about where effort should go. It is written to be
retired.

---

## 8. Borrowed analogies, three regimes of the unknown, and where analogies break

This document borrows several concepts from operational strategy, which is worth stating
plainly rather than leaving as an unexamined style. The analogies were chosen because
the structural problem is the same — acting on incomplete information, with an executor
who knows more than you, under a budget and a clock — but a structural resemblance is
not an entailment, and transferring a rule past the conditions that make it valid is
F10 in the method repository. Each row therefore carries the point at which it stops.

| Borrowed | Original sense | Transposed to | Where the analogy breaks |
|---|---|---|---|
| Delegation / command by intent (Moltke, 1871) | Order the objective, leave the method to the officer on the spot | Directives that fix the estimand and release the design | A human subordinate shares organisational goals. An automated executor's objective is whatever the directive specifies, so the purpose line carries work no conventional order ever had to do |
| "No plan reaches beyond first contact" (Moltke, 1871) | The opposing force invalidates the plan | The first wide experiment invalidates the plan | Nature is indifferent, not adversarial. A wide experiment does not adapt to your design, so stale plans here are merely wrong, not exploited |
| Friction (Clausewitz, 1832) | Accumulated small impediments make the simple difficult | Batch structure, lot drift, selection, leakage | Strategic friction is irreducible. Most experimental friction is *measurable* and partly removable, so budgeting for it is the start of the work rather than the end |
| Fog (Clausewitz, 1832) | What you cannot see of the present situation | Latent biological state, unmeasurable without destroying the system | Fog clears when information arrives. Latent state may be permanently unobservable, which is why §4 treats it as a cap rather than a delay |
| Point of main effort (Clausewitz, 1832) | Concentrate effort at the decisive point | Concentrate width where $\alpha/\beta$ makes it pay | Classic strategy assumes one decisive point at a time. Seven biological layers can be worked in parallel, so concentration here is about marginal return, not a single decision |
| Economy of force (Clausewitz, 1832) | Do not leave strength idle | Do not over-verify an already-measured quantity | **Lean 4–proven** rather than borrowed (`wedge_never_optimal_any_concave_I`), and bounded by Lean 4–proven VoI (`value_of_information_breaks_equal_allocation`) and model-bias RCT (`rct_reduces_weighted_decision_loss`) breaks (§6) |
| Culminating point (Clausewitz, 1832) | An advance past which it weakens itself | Generating more candidates than can be tested | Selection among untested candidates manufactures false positives faster than verification retires them, so the weakening is statistical |

The element that does not survive generally is the adversary. Across scientific inquiry,
resistance to discovery arises from **three distinct regimes** (developed formally in
[PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md) Part 4):

| Regime | Formal model | Mechanism of resistance | Required response |
|---|---|---|---|
| **Non-adaptive unknown** (§8.1–§8.2) | Statistical decision problem / "game against Nature" (Wald, 1950) | Nature does not respond strategically; measurements accumulate monotonically while our own search depletes high-scope truths first (**H6**). | Bayesian / expected information gain, randomisation against confounding (Fisher, 1935), and adaptive re-targeting as the undiscovered residual shifts. |
| **False-knowledge closure** (§8.5) | Self-imposed blind spot ($d_t(x) \to 0$ inside domains treated as settled; **H6**, F30) | No malignant opponent: treating an abstraction or verbal account as settled halts inquiry there, shielding remaining truth inside accepted concepts. | **Socratic audit** — testing settled premises and verbal accounts against predictive criteria (criterion A) to restore $d_t(x) > 0$. |
| **Adaptive responder** (§8.4) | Strategic game (von Neumann & Morgenstern, 1944; Lucas, 1976) | Deployment itself alters the target distribution: validated predictors or interventions lose validity *because* they were applied. | Minimax / worst-case robustness, multi-axis interventions, and ongoing re-estimation on the responder's adaptation timescale. |

In the non-adaptive regime, the binding constraints are the cost of measurement and the
limits of what can be observed, neither of which has intentions.

### 8.1 No adversary, and therefore no warning

An indifferent domain does not concede, retreat, or decide the cost is too high. Yet
that same indifference is the largest advantage available in a game against Nature
(Wald, 1950): the system does not adapt to the experimental method, does not conceal,
and does not counter a design or learn from the previous cycle. Clausewitz's (1832)
adversarial apparatus exists because an opponent responds; remove the response and most
of it falls away, which is why the cycle–budget law carries more of this plan than any
borrowed analogy does.

The symmetry is the half that is easy to miss. **No adversary also means no warning.**
Science is not permitted an oracle — no signal appears to warn that years of effort are
being spent on a dead end. The substitute is built rather than given: a falsifier,
written in advance, is the only caution a research programme receives, and that is why
every directive carries one as a required field rather than as good practice.

### 8.2 Discovery is monotone, non-stationary depletion, and what triggers re-planning

In non-adaptive domains (contrast §8.4 below), validated **measurements** accumulate
monotonically: once a quantity is measured to known precision, it stays measured even
if a later re-factoring supersedes the problem decomposition or vocabulary in which the
question was originally posed (F43; [P23](PROBLEMS.md#p23-decomposition-error)). That
makes the terrain status table a record of accumulated measurements and established
bounds rather than a transient snapshot.

Because of that, a research plan goes stale for reasons Moltke's (1871) operational
plans did not. His failed on contact with resistance. This one updates on contact with
*outcomes of every kind*, and three of the four triggers below are not setbacks at all.
A programme that re-plans only when something fails will miss most of them.

| Trigger | What changed | What it changes in the plan |
|---|---|---|
| **Resolution** | A question is answered within its accuracy threshold and utility floor | The objective moves on, because this hypothesis space is resolved; $N$ shrinks permanently |
| **Powered null** | A question is answered negatively, with adequate detection probability | A bound is established — still permanent information, just negative. The layer's objective may become distributional |
| **Failure** | The assay returned nothing interpretable | Nothing was learned about the biology, only about the apparatus. This is friction, not fog: capability is lower than assumed |
| **New method** | The cost of learning something *somewhere* collapsed | Not a biological result at all. $\alpha/\beta$ changes locally, re-ordering which layers to prioritise next, not only how wide to go |

Three points require care.

**Failure and powered null are routinely conflated, and the conflation corrupts the
record.** The discriminator is detection probability under the alternative (F23). A null
with power is information; a null without it is an apparatus report. Writing the second up
as the first produces a bound that is simply wrong, and the next cycle inherits it.

**The new-method trigger has an uncomfortable implication.** If validated measurements
are permanent and a new method has just made some region cheap, the rational move is
often to work on what became cheap rather than on what matters most. Taken alone that
decays into a field full of cheap irrelevant answers. The guard is already the level
structure of §2.3: a capability change rewrites level 5 and never levels 1 or 2. The
objective is fixed; the path is free.

**Non-stationary depletion shifts the frontier even when Nature is static (H6 / F44).**
Even though Nature does not adapt, our own cumulative discovery makes the undiscovered
residual $U_t = \mathcal{T} \setminus \text{Discovered}_t(M)$ **non-stationary**. Under
historical methods $M$, conditioning on $U_t$ shifts posterior odds by the survival
ratio $(1 - d_t(S))/(1 - d_t(V))$ (Bayes, 1763; Wald, 1943 / Mangel & Samaniego, 1984;
Kaplan, 1964). Mechanisms with broad scope $g(x)$ (shared across many questions —
high-level concepts) have cumulative detection probability
$d_t(x) = 1 - (1 - p(x))^{t \cdot g(x)}$ approaching $1$ fastest, while classes shielded
by incomplete or defective methods ($d_t(S) < d_t(V)$) become strictly enriched in $U_t$
(**Lean 4–proven:** `blind_spot_enrichment`, `empty_blind_spot_stays_empty`,
`scope_depletion_monotone` in [`PrinciplesOfHow.lean`](proofs/PrinciplesOfHow.lean)).
Consequently, a static method that succeeded on early high-scope discovery becomes
strictly suboptimal on what remains (F44 in
[FAILURE_MODES.md](https://github.com/jutaipal/reasoning_helper/blob/review/FAILURE_MODES.md)):
search must shift over time toward lower-level particulars, context-specific mechanisms,
pure quantitative parameters, and previously shielded regimes — without lowering
verification standards, because unsearched regions also accumulate untested nulls.

### 8.3 What failure and inter-cycle calibration cost

**Cycle yield and failure symmetry.** The natural assumption — that a low cycle yield
behaves like a higher cycle cost and so argues for wider batches — is wrong, and
[cycle_budget.py](cycle_budget.py) Part 3 shows why. If a cycle yields information with
probability $y$, and a failed cycle wastes a fraction $f_\alpha$ of the cycle cost and
$f_\beta$ of the per-unit cost, then reaching $R$ informative cycles takes $R/y$
attempts and

```math
\left(\frac{\alpha}{\beta}\right)_{\text{eff}} = \frac{\alpha}{\beta}\cdot\frac{y + (1-y)f_\alpha}{y + (1-y)f_\beta}
```

The $1/y$ scales both terms and cancels from the ratio. **When failure wastes time and
reagents alike, yield changes the bill and leaves the optimal width and cycle count
exactly where they were** — at half yield, twice the cost and the same $w^\star$. The
optimum moves only when failure is *asymmetric*: failures caught early enough to save
reagents argue for wider batches, failures that burn reagents but little time argue for
narrower ones. (*Status: derived under stated assumptions and checked numerically in
[cycle_budget.py](cycle_budget.py); not Lean 4–formalised (suspect until formalised).*)

The operational consequence is that "improve our success rate" and "change our batch size"
are answers to different questions, and a programme that responds to a poor yield by
resizing its batches has misdiagnosed it.

**Inter-cycle calibration–cycle coupling (H9 in [PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md)).**
Unlike symmetric yield loss, inter-cycle calibration *does* shift optimal width. Within
a single unified assay, a shared constant offset $b_0$ cancels identically in contrasts,
whereas combining uncalibrated batches adds $2\tau^2$ offset variance (**Lean 4–proven:**
`contrast_cancels_shared_offset`, `unified_assay_beats_uncalibrated_labs` in
[`PrinciplesOfHow.lean`](proofs/PrinciplesOfHow.lean), bounded by fixed external
thresholds and object-dependent bias `object_dependent_bias_does_not_cancel`). Bridging
batches with $a$ shared calibration anchors out of total batch budget $W = wr + a$ obeys
the Cauchy–Schwarz optimal allocation $a^\star/r^\star = \sqrt{w}$, wasting 50% of
budget on anchors at $w = 1$ and shrinking as $1/(\sqrt{w}+1)$ at width (**Lean 4–proven:**
`cauchy_schwarz_anchor_identity`, `cauchy_schwarz_anchor_bound`,
`one_at_a_time_anchor_penalty`).

Across $R$ consecutive adaptive cycles, dedicating $a > 0$ bridging anchors per cycle
adds $\beta a$ directly to fixed cycle cost:

```math
\alpha_{\text{eff}} = \alpha + \beta a, \qquad g(w^\star) = (w^\star + 1)\ln(w^\star + 1) - w^\star = \frac{\alpha}{\beta} + a
```

Because $g(w)$ is strictly increasing on $(0, \infty)$, inter-cycle calibration strictly
**increases optimal width $w^\star$**, decreases optimal cycle count $R^\star$, and
keeps one-at-a-time experimentation ($w = 1$) strictly suboptimal even when fixed
turnaround cost $\alpha = 0$ (**Lean 4–proven:** `calibration_raises_effective_cycle_cost`
in [`PrinciplesOfHow.lean`](proofs/PrinciplesOfHow.lean); `hasDerivAt_g`,
`g_strictMonoOn`, `calibration_increases_optimal_width`, `calibration_forces_pos_width`
in [`PrinciplesOfHowMathlib.lean`](proofs/mathlib_proofs/PrinciplesOfHowMathlib.lean)).

### 8.4 Adaptive responders: where deployment changes the target

Evolution is the biological regime that is genuinely adaptive (von Neumann & Morgenstern,
1944; Lucas, 1976). Pathogens and tumours adapt to an intervention, respond to the
selection pressure imposed by the treatment, and reverse prior therapeutic gains —
resistance undoes what static discovery does not. The same structural regime appears
whenever strong optimisers exploit loopholes in an evaluation proxy or released domain
(F20, F42).

At the point where medicine faces evolving systems, deployment changes the distribution
being predicted, and the strategic apparatus — reserves, multi-axis interventions,
sequencing of effort, and re-estimation on the responder's adaptation timescale — stops
being analogy and becomes the operative model.

### 8.5 False-knowledge closure: the self-imposed blind spot

A third regime sits between indifferent Nature (§8.1–§8.2) and an active adaptive
responder (§8.4): **false-knowledge closure** (H6 in
[PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md); F30 in
[FAILURE_MODES.md](https://github.com/jutaipal/reasoning_helper/blob/review/FAILURE_MODES.md)).
Here no external agent adapts to the design. Instead, treating a pathway, model, or
verbal abstraction as already settled drives detection probability $d_t(x) \to 0$ inside
that region, shielding remaining truth inside accepted concepts (**Lean 4–proven:**
`blind_spot_enrichment` in [`PrinciplesOfHow.lean`](proofs/PrinciplesOfHow.lean)).

Separating false-knowledge closure from adaptive responders prevents misdiagnosing
unexamined assumptions as adversarial resistance while showing why neither routine
exploration over unvisited variables nor minimax defence resolves it. Opening a
self-imposed blind spot requires a **Socratic audit**: explicitly testing settled
premises and verbal accounts against predictive criteria (criterion A) to restore
$d_t(x) > 0$.

---

## References

- Bayes, T. (1763). An essay towards solving a problem in the doctrine of chances.
  *Philosophical Transactions of the Royal Society of London*, 53, 370–418. For survival
  conditioning in H6 (§8.2).
- Clausewitz, C. von (1832). *On War*. For friction, fog, the point of main effort,
  economy of force and the culminating point.
- Fisher, R. A. (1935). *The Design of Experiments*. Oliver and Boyd. For randomisation
  against confounding (§6, §8).
- Howard, R. A. (1966). Information value theory. *IEEE Transactions on Systems Science
  and Cybernetics*, 2(1), 22–26. For Value of Information breaking equal allocation (§6).
- Jensen, J. L. W. V. (1906). Sur les fonctions convexes et les inégalités entre les
  valeurs moyennes. *Acta Mathematica*, 30(1), 175–193. For strict concavity (§6).
- Kaplan, A. (1964). *The Conduct of Inquiry: Methodology for Behavioral Science*.
  Chandler Publishing. For method-induced blind spots (§8.2).
- Lucas, R. E. (1976). Econometric policy evaluation: A critique. *Carnegie-Rochester
  Conference Series on Public Policy*, 1, 19–46. For adaptive distribution shift under
  deployment (§8.4).
- Mangel, M., & Samaniego, F. J. (1984). Abraham Wald's work on aircraft survivability.
  *Journal of the American Statistical Association*, 79(386), 259–263. (Reviewing
  Wald, A., 1943, Statistical Research Group, Columbia University.) For survivorship /
  blind-spot enrichment (§8.2).
- Moltke, H. von (1871). *On Strategy*. For delegation by intent and the limit of a plan
  at first contact.
- Rubin, D. B. (1974). Estimating causal effects of treatments in randomized and
  nonrandomized studies. *Journal of Educational Psychology*, 66(5), 688–701. For
  model-free randomised contrasts (§6).
- Simon, H. A. (1962). The architecture of complexity. *Proceedings of the American
  Philosophical Society*, 106(6), 467–482. For near-decomposability and timescale
  separation, which are the two criteria of §2.2.
- Sutton, R. S. (2019). *The Bitter Lesson*. For the cost of rigidly injected priors.
- von Neumann, J., & Morgenstern, O. (1944). *Theory of Games and Economic Behavior*.
  Princeton University Press. For strategic / adaptive responders (§8.4).
- Wald, A. (1950). *Statistical Decision Functions*. Wiley. For statistical decision
  against indifferent Nature (§8.1).
