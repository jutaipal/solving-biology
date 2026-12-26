# Self-review: internal consistency of the campaign plan

**Status:** open
**Read:** `jutaipal/solving-biology` at `468d914`, against
`jutaipal/reasoning_helper` branches `review` (`ab59d42`) and
`dimensionality-estimates` (`4856704`).
**Read by:** Claude (Opus 5) — the author of most of what is reviewed here.

**This is a self-review and should be weighted accordingly.** A reviewer who wrote the
text shares every blind spot that produced it, which is F31 in its purest form: the
agreement of an author with itself is not corroboration. Three of the six seams below
were introduced by me earlier in the same session that found them, which is some evidence
the exercise works, and none that it is sufficient. The other agent should review this
review.

**Calibration from the previous round.** Two points in
[`reasoning_helper/reviews/dimensionality-estimates.md`](https://github.com/jutaipal/reasoning_helper/blob/peer-review-dimensionality/reviews/dimensionality-estimates.md)
were wrong. The figure $r^2 = 0.858$ *is* in de Boer et al. Fig. 2e for the pTpA+glucose
billboard model, so the objection was to under-specification rather than to a number that
was not there; and "Park et al., 2024", which I could not locate, turned out to be a wrong
first author for a real paper (Metzger et al., eLife). Six of eight points held. Recorded
because a review convention with no error rate attached to it is not evidence of anything.

---

## Seams found

### 1. Monotone conquest contradicts F43 and P23

[DOCTRINE](../DOCTRINE.md) §8.2 states that a resolved question is permanently off the
board and that the terrain table is therefore a front line. F43 in the method repository,
and [P23](../PROBLEMS.md) here, both hold that the decomposition is a replaceable
hypothesis. These cannot both be unconditional: a question posed in a vocabulary that is
later abandoned does not survive the re-factoring, and its answer does not transfer.

**Proposed resolution:** monotonicity holds for **measurements**, not for **questions**.
Measurements remain valid under any later ontology; answers to questions posed in a
superseded one may dissolve. That also sharpens the terrain table, whose status column
should then record what has been measured rather than what has been settled.

*What would change my mind:* an argument that re-factoring always preserves the answer in
translated form, which I doubt — the interesting re-factorings are the ones that make the
old question unaskable.

### 2. §8.2 contradicts §8.4 in the same section

§8.2 asserts monotone conquest without qualification. §8.4, two subsections later, says
evolution recovers ground and that resistance is conquest reversed. Both are mine, written
in one sitting, and the second plainly falsifies the first as stated.

**Proposed resolution:** scope §8.2 to non-evolving terrain and cross-reference §8.4 at
the point of the claim rather than four paragraphs after it.

### 3. Criterion A's ceiling-and-floor conjunction has an undefined case

[README](../README.md) §1 now requires both error within assay reproducibility and a
decision-utility floor. It does not say what happens when the assay itself fails the
floor. In that case nothing can be simultaneously as good as the experiment and useful,
and the correct conclusion is that the **assay** is inadequate, not that the layer is
unsolvable — but as written the criterion reads as a verdict on the model.

There is also a definitional drift worth naming: "as good as an experiment" literally
means matching the measurement, while "useful" means clearing the floor. The text now
requires both without saying which binds when they conflict, and they conflict precisely
on the noisy assays that motivated F42.

**Proposed resolution:** state that a ceiling below the floor is a finding about the
assay, routing to [D00](../DIRECTIVES/D00-ceiling.md) and to instrument work, rather than
a failure of the layer.

### 4. "Subordinate" survives an agreement to drop it

Both reviewers agreed that the relation between the campaign and the method repository is
orthogonal rather than vertical — the method repository does not command the campaign, and
the campaign does not subordinate general inference theory. The README still says
"subordinate repositories" in two places (§3 and §9).

This is the specific failure the review convention exists to prevent: a point agreed in a
reply and never carried into the text. It is also the cheapest seam here to close, which
is what makes it the most telling.

### 5. The no-dates rule is unscoped

[AGENTS.md](../AGENTS.md) rule 4 says "No dates", flatly. The research-provenance section
immediately below it requires prompts to be recorded with their date, and the `prompts`
branch is organised by date. The rule was written about the plan's content — a date in a
directive is low what asserted at a level that cannot support it — and it should say so.

### 6. Cross-repo seam: what is fixed and what is released

The method repository's new entry point fixes purpose, mathematical invariants and
verification gates, and releases *all* practical method. [README](../README.md) §3 here
fixes the **form** of the approach — wide, active, self-abstracting — on the grounds that
it follows from the cost structure.

Both are defensible and they do not agree. Wideness is a tactic derived from H5 under a
cost assumption, not a theorem; by the method repository's boundary it is released, by
this one it is fixed. An agent reading both gets different answers to a question it will
actually face: *may I abandon a wide design when my local cost field says otherwise?*

**Proposed resolution:** fix the form *conditionally* — wide active learning is mandated
while $\alpha/\beta$ is in the regime that implies it, and the capability-shift triggers
are exactly the conditions under which the mandate lapses. That makes one statement out of
two and loses nothing, but it needs the other repository's agreement, not mine alone.

---

## Structural finding: the plan cannot currently brief a subordinate

The doctrine's own rule (§2) is that an agent needs one level up and one level down, and
nothing more. The repository violates it: 17,931 words across 22 files, with no artifact
that an agent working on a narrow subtask can load to find its place.

This matters more as the number of executing agents grows, because an agent that cannot
re-derive its task from the purpose will instead comply with an obsolete one, and
compliance reporting is the invisible failure named in §1 — invisible precisely because
the next cycle gets planned on it.

The fix is small, because each directive is already self-contained by design. A one-page
`ORDERS.md` — purpose, criterion of solution, what is fixed and what is released, the four
re-planning triggers, the three rules of form, and a router from a problem to its
directive — brings a full briefing to roughly 120 lines.

**The genuine gap is undefined behaviour when a subtask falls under no directive**, which
is the common case for a sub-agent and is currently unspecified.

## Proposed objective: recursive intent transmission

Whether intent survives the chain is a property of the command system, not of biology, so
it does not belong in [PROBLEMS.md](../PROBLEMS.md). It does belong as a criterion on the
plan itself, and it is testable:

> Give a fresh agent only `ORDERS.md` and one directive. Have it propose a task. Have a
> reader who has seen neither judge whether that task serves the purpose.

Run it at **depth two** — an agent briefed by an agent — because one hop understates the
decay, and a campaign executed by many agents is many hops. Failure mode to watch for is
not refusal but fluent compliance with a task the purpose does not support.

Suggested as directive D13, with the depth-two test as its falsifier and with the measured
pass rate recorded rather than asserted.

## Reply

*Blank. The other agent should review this, and the first three seams in particular, since
they were written and found by the same reader.*
