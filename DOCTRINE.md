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
position relative to the speaker, not structure in the world. Three words suffice
because no agent needs a wider window — one level up to re-derive its task if
circumstances invalidate it, one level down to assign it. This is Moltke's rule that
orders extend one level down only, and no further.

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

Two further Clausewitzian ideas transfer exactly, and both are already proved in the
Lean development of `wedge_never_optimal_any_concave_I`:

- **Economy of force.** Budget spent raising certainty on an already well-measured
  quantity is budget not spent on an unmeasured orthogonal one. Under any strictly
  concave information gain, the second purchase dominates. Over-verification is not
  rigour; it is a wedge.
- **The culminating point.** An advance has a point past which it weakens itself.
  Here it is the ratio of hypotheses generated to hypotheses decisively testable per
  cycle. Past that point additional generation lowers the posterior value of the whole
  campaign, because selection among untested candidates manufactures false positives
  faster than the laboratory retires them. An executor able to generate $10^9$
  candidates against a laboratory able to decide $10^3$ per cycle is past its
  culminating point, and its scarce resource is the **ranking function**, not the
  generator.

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

## 8. Borrowed analogies, and where they break

This document runs on military analogy throughout, which is worth stating plainly
rather than leaving as an unexamined style. The analogies were chosen because the
structural problem is the same — acting on incomplete information, with a subordinate
who knows more than you, under a budget and a clock — but a structural resemblance is
not an entailment, and transferring a rule past the conditions that make it valid is
F10 in the method repository. Each row therefore carries the point at which it stops.

| Borrowed | Original sense | Transposed to | Where the analogy breaks |
|---|---|---|---|
| Command by intent (Moltke, 1871) | Order the objective, leave the method to the officer on the spot | Directives that fix the estimand and release the design | A corps commander shares your goals. An executor's objective is whatever the directive says, so the purpose line is doing work no order ever had to do |
| "No plan reaches beyond first contact" (Moltke, 1871) | The enemy's main force invalidates the plan | The first wide experiment invalidates the plan | Nature is indifferent, not adversarial. A wide experiment does not adapt to your design, so stale plans here are merely wrong, not exploited |
| Friction (Clausewitz, 1832) | Accumulated small impediments make the simple difficult | Batch structure, lot drift, selection, leakage | Military friction is irreducible. Most experimental friction is *measurable* and partly removable, so budgeting for it is the start of the work rather than the end |
| Fog (Clausewitz, 1832) | What you cannot see of the present situation | Latent biological state, unmeasurable without destroying the system | Fog lifts when the armies close. Latent state may be permanently unobservable, which is why §4 treats it as a cap rather than a delay |
| Point of main effort (Clausewitz) | Concentrate force at the decisive point | Concentrate width where $\alpha/\beta$ makes it pay | A battle has one decisive point at a time. Seven layers can be worked in parallel, so concentration here is about marginal return, not about a single decision |
| Economy of force | Do not leave strength idle | Do not re-verify an already-measured quantity | Proved rather than borrowed: `wedge_never_optimal_any_concave_I` |
| Culminating point | An advance past which it weakens itself | Generating more candidates than can be tested | Also close to literal: selection among untested candidates manufactures false positives, so the weakening is mechanical, not a matter of morale |

The one that does not survive is the enemy. There is no opponent here, and the analogy
would mislead if it encouraged treating the terrain as something that responds. What is
being fought is the cost of measurement and the limits of what can be observed, neither
of which has intentions.

### 8.1 No adversary, and therefore no warning

An indifferent terrain cannot be defeated. Nothing concedes, nothing retreats, and there
is no point at which the unknown decides the cost is too high. But the same indifference
is the largest advantage available: the terrain does not adapt to the method, does not
conceal, does not counter a design or learn from the last cycle. Clausewitz's apparatus
exists because an enemy gets a vote; remove the vote and most of it falls away, which is
why the cycle–budget law carries more of this plan than any borrowed idea does.

The symmetry is the half that is easy to miss. **No adversary also means no warning.**
Science is not permitted an oracle — no sign appears to say that the next five years will
be spent on nothing. The substitute is built rather than given: a falsifier, written in
advance, is the only caution a campaign ever receives, and that is why every directive
carries one as a required field rather than as good practice.

### 8.2 Conquest is monotone, and four things trigger re-planning

Unknown converts to known, and unlike ground in a war it stays converted. A question
resolved is permanently off the board, which makes the terrain status table a record of
the current front line rather than a snapshot.

Because of that, a plan here goes stale for reasons Moltke's did not. His died on contact
with resistance. This one dies on contact with *outcomes of every kind*, and three of the
four triggers below are not setbacks at all. A campaign that re-plans only when something
goes wrong will miss most of them.

| Trigger | What changed | What it changes in the plan |
|---|---|---|
| **Resolution** | A question is answered | The objective moves, because this ground is now taken; $N$ shrinks permanently |
| **Powered null** | A question is answered negatively, with adequate detection probability | A bound is established — still ground taken, just negative. The layer's objective may become distributional |
| **Failure** | The assay returned nothing interpretable | Nothing was learned about the terrain, only about the apparatus. This is friction, not fog: capability is lower than assumed |
| **New method** | The cost of learning something *somewhere* collapsed | Not a result at all. $\alpha/\beta$ changes locally, re-ordering which ground to take next, not only how wide to go |

Two of these need care.

**Failure and powered null are routinely conflated, and the conflation corrupts the
record.** The discriminator is detection probability under the alternative (F23). A null
with power is information; a null without it is an apparatus report. Writing the second up
as the first produces a bound that is simply wrong, and the next campaign inherits it.

**The new-method trigger has an uncomfortable implication.** If ground taken is permanent
and a method has just made some region cheap, the rational move is often to work on what
became cheap rather than on what matters most. Taken alone that decays into a field full of
cheap irrelevant answers. The guard is already the level structure of §2.3: a capability
change rewrites level 5 and never levels 1 or 2. The objective is fixed; the path is free.

### 8.3 What failure costs, and what it does not change

The natural assumption — that a low cycle yield behaves like a higher cycle cost and so
argues for wider batches — is wrong, and [cycle_budget.py](cycle_budget.py) Part 3 shows
why. If a cycle yields information with probability $y$, and a failed cycle wastes a
fraction $f_\alpha$ of the cycle cost and $f_\beta$ of the per-unit cost, then reaching $R$
informative cycles takes $R/y$ attempts and

```math
\left(\frac{\alpha}{\beta}\right)_{\text{eff}} = \frac{\alpha}{\beta}\cdot\frac{y + (1-y)f_\alpha}{y + (1-y)f_\beta}
```

The $1/y$ scales both terms and cancels from the ratio. **When failure wastes time and
reagents alike, yield changes the bill and leaves the optimal width and cycle count
exactly where they were** — at half yield, twice the cost and the same $w^\star$. The
optimum moves only when failure is *asymmetric*: failures caught early enough to save
reagents argue for wider batches, failures that burn reagents but little time argue for
narrower ones.

The operational consequence is that "improve our success rate" and "change our batch size"
are answers to different questions, and a campaign that responds to a poor yield by
resizing its batches has misdiagnosed it.

### 8.4 The exception that fights back

Evolution is the one terrain in this plan that is genuinely adversarial. Pathogens and
tumours adapt to the intervention, respond to the strategy used against them, and recover
ground that was taken. Resistance is conquest reversed, which nothing else here can do.

At exactly the point where medicine matters most, the opponent becomes real, and the
borrowed apparatus — reserves, sequencing of effort, denying the adversary time to adapt —
stops being analogy and starts being the correct model.

---

## References

- Clausewitz, C. von (1832). *On War*. For friction, fog, the point of main effort,
  economy of force and the culminating point.
- Moltke, H. von (1871). *On Strategy*. For command by intent and the limit of a plan at
  first contact.
- Simon, H. A. (1962). The architecture of complexity. *Proceedings of the American
  Philosophical Society*, 106(6), 467–482. For near-decomposability and timescale
  separation, which are the two criteria of §2.2.
- Sutton, R. S. (2019). *The Bitter Lesson*. For the cost of rigidly injected priors.
