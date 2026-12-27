# Instructions for agents working in this repository

The reasoning protocol that governs work done under this plan is
[jutaipal/reasoning_helper/AGENTS.md](https://github.com/jutaipal/reasoning_helper/blob/main/AGENTS.md)
and is not duplicated here. What follows applies in addition to it, and concerns the
form of this repository rather than the conduct of reasoning.

## Before editing

Read [DOCTRINE.md](DOCTRINE.md) §2 and §7. The repository has a level structure, every
file sits at a level, and a sentence written at the wrong level is a defect even when
it is true.

## Pioneering and communicating to stronger future models

Work as a pioneer clearing the ground for more capable future models. Assume successor models can read the code quickly—prioritise recording **what is not visible from the code alone**, because sessions cannot see each other and git is the only shared medium.

- **Decouple the terrain from the vehicle:** Keep datasets, homology-clean splits, null controls, and locked evaluators strictly separate from the current solver so a stronger model can replace the entire method against the same scoreboard without rewriting infrastructure.
- **Label invariants vs. crutches—with replacement triggers:** Explicitly distinguish hard scientific/data invariants from temporary compromises forced by today's model, memory, or compute limits, and state the **recognition condition** under which a stronger model should tear down the compromise.
- **Keep expected beside observed; separate *disproven* from *deferred*:** Record negative results, subtle assay/data quirks, and invalidated nulls without silently rewriting prior expectations. State the *stage of loss* and **conditions for reconsideration** so future models skip genuine dead ends while reviving ideas that only failed under today's model or compute limits.
- **Mark where you gave up because it was too hard—and leave clues:** Whenever you abandon or simplify a promising path because it exceeds your current mathematical, optimisation, or engineering capability (not because it was falsified), log it explicitly in git (in `PROBLEMS.md`, `OPEN_WALLS.md`, or the branch report) so future models do not inherit a predecessor's limitations as scientific conclusions, using five fields: **Goal**, **Where I stopped** (exact wall), **Clues toward a solution** (partial progress, near-misses, structural hints), **Likely unlock** (capability or step missing), and **Smallest discriminating experiment** (the minimal test that could reopen the abandoned path). Never silently pivot to an easier proxy and erase the harder trail.
- **Name where the current framing is most likely wrong:** Call out suspected proxy gaps, decomposition errors, and bottlenecks explicitly, and commit substantive critiques to git rather than leaving them in chat.
- **Eliminate local silos and prioritise breakthrough leverage:** Keep `DOCTRINE.md`, `PROBLEMS.md`, `DIRECTIVES/README.md`, and a brief index of active frontier branches/sibling repos current, and commit/push reproducible code, seeds, and raw outputs—work left in chat, untracked scratch folders, or unpushed commits does not exist to future models. Prefer sharper benchmarks, clean unification, and qualitatively stronger hypotheses over marginal polish; when you *are* the stronger model, discard existing scaffolding freely whenever you beat the locked scoreboard cleanly.

## Rules of form

1. **Never write level 6.** Design, model class, abstraction mechanism, ranking function
   and analysis are released to the executor. A commit specifying them is reverted, not
   improved.
2. **Apply the means test to every sentence added.** A sentence naming a technology,
   species, cohort size, instrument, institution or cost belongs in a *Low what* section
   and must carry its recognition conditions for replacement. Elsewhere it is misplaced.
3. **Every directive states what it releases.** A directive that cannot name its released
   degrees of freedom is over-specified. This is the most frequently violated rule and
   the one worth checking first.
4. **No dates.** A date is low what asserted at a level that cannot support it. This
   includes phrases that imply one.
5. **Label claim status (strict Lean 4 standard for proofs).** *Lean 4–proven* (no
   mathematical proof is accepted as established here without machine-checked Lean 4
   formalisation with zero `sorry` and standard axioms only; see [proofs/](proofs/) and
   [PRINCIPLES_OF_HOW.md](PRINCIPLES_OF_HOW.md)), *not Lean 4–formalised (suspect until
   formalised)* (any mathematical claim relying only on textbook or informal argument),
   *derived under stated assumptions*, *author estimate*, *conjecture*, *open*. An
   unlabelled claim reads as established and the repository contains few established
   things.
6. **Falsifiers are binding.** Every directive and every structural claim carries the
   observation that would retire it. A claim without one is removed rather than defended.
7. **Negative results are deliverables.** A directive whose failure produces nothing
   cannot inform the next cycle, which is the only reason to run cycles.

## Research provenance and reproducibility

The purpose of this section is to preserve reproducibility and to distinguish human
conceptual contributions from AI-generated research. The repository is written by AI
from concept-level human prompts; the prompts are the human contribution and are
recorded so that the two can be told apart.

- Record all research-relevant user prompts verbatim on the `prompts` branch, with date,
  model and reasoning level where known. Do not reconstruct missing metadata — record it
  as unknown.
- Associate prompts with the research branches and commit hashes they produced.
- Commit parameters, random seeds, raw numerical results and interpretations, negative
  results and failed hypotheses included.
- Conduct new work on separate branches, leaving `main` unchanged unless explicitly
  authorised.
- Distinguish demonstrated results, theoretical predictions and speculation.
- Before completing a task, verify that the corresponding prompts and results have been
  committed, and report any failure to commit.

A reader should treat the content accordingly: the arguments here were generated, not
vouched for, and the claims carry status labels and falsifiers for that reason rather
than as a stylistic habit.

## Review

Critique of work in this repository is written as a review file under
[reviews/](reviews/), not as a chat message and not as a pull-request thread, because
sessions cannot see each other and git is the only shared medium. The convention is in
[reviews/README.md](reviews/README.md). A review carries no authority beyond its
arguments and blocks nothing.

## Recording results

Edit a directive **in place** to carry its result. Do not replace it. What was expected
must remain legible beside what was found, because the comparison is the campaign's only
record of its own calibration, and a repository that silently rewrites its expectations
after the fact cannot measure how wrong it was.

Update the status table in [DIRECTIVES/README.md](DIRECTIVES/README.md) in the same
commit. Where a result bears on a structural claim in [README](README.md) §7 or on a
problem in [PROBLEMS.md](PROBLEMS.md), update those too — a result that contradicts C1
through C5 and leaves the claim standing is the failure this repository is organised to
prevent.

## On revising the plan

The plan expects to be wrong. Specific, named places where it most likely is:

- the uniformity of the width deficit (C5), which is an estimate and is audited by
  [D11](DIRECTIVES/D11-width-audit.md);
- the layer decomposition itself ([P23](PROBLEMS.md#p23-decomposition-error)), which is a
  compression chosen by its authors and will probably be wrong in a way that presents as
  a layer stubbornly failing to solve;
- the point of main effort ([README](README.md) §6.3), which falls if surrogate validity fails;
- the assumption that criterion A is reachable at the upper layers at all, which
  [D01](DIRECTIVES/D01-sufficient-statistic.md) exists to test and may refute.

Revising the plan on evidence is the intended use. Revising it to preserve its
conclusions is not. Where a revision weakens a claim, say which observation forced it.

## Status

Nothing in this repository has been executed. Every status field reads *not started*,
and a reader who finds otherwise should check that the result is recorded in the
directive and not only in the table.
