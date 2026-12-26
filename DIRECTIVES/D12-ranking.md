# D12 — Ranking under excess hypotheses

**Phase 1. Problems: [P21](../PROBLEMS.md#p21-the-ranking-problem). Status: not started.**

## 1. Why

An executor able to generate 10⁹ candidates against a laboratory able to decide 10³ per
cycle is past its culminating point. Beyond that point additional generation lowers the
value of the campaign, because selection among untested candidates manufactures false
positives faster than the laboratory retires them. The scarce resource is the ranking
function.

## 2. High what

A selection rule that, given a candidate set larger than one cycle's width and a model
of the assay, chooses the batch maximising information about the layer's map, with a
proved bound under stated assumptions and a demonstrated margin over strong baselines on
real wide data.

Two properties matter as much as the bound. The rule must be **evaluable before the
cycle is run**, or it cannot be used to allocate a budget; and it must have a stated
behaviour when its own assumptions fail, because they will.

## 3. Low what

*Replaceable.* Evaluate candidate rules by replaying completed wide experiments:
restrict the rule to a sub-batch, measure what it would have learned, and compare against
random selection, uncertainty sampling, and selection of the top-scoring candidates by
predicted effect. Report information per cycle rather than hit rate, since hit rate
rewards selecting the already-known.

*Recognition conditions for replacement:* replay evaluates rules only within the support
of the original experiment, so a rule that wins on replay has been shown to interpolate
and not to explore. If the leading rules separate only outside that support, replay is
exhausted and evaluation must move to a prospective cycle designed to split them.

## 4. Released

The rule itself; the information criterion; the assay model; how diversity and
redundancy among candidates are handled; which completed experiments are replayed;
whether ranking is fully automated or routes a reviewable shortlist upward.

## 5. Friction

- **Unit of independence:** the candidate's provenance. Candidates derived from the same
  parent hypothesis are not independent tests of it (F08, F13).
- **Matched null:** rank a candidate set in which outcomes have been permuted within
  exchangeability blocks; a rule showing gain there is exploiting the replay structure
  (F25).
- **Goodhart (F20):** information per cycle is itself a proxy. A rule optimising it can
  select maximally surprising and biologically irrelevant perturbations. The directive
  must report what the top-ranked batch actually contained, not only its score.
- Selecting and evaluating on the same completed experiment is leakage unless the
  replay split is by provenance (F16, F17).

## 6. Falsifier

Claim C2 is refuted if, on real wide data, no ranking rule beats random selection by a
margin that matters at realistic widths. That would mean the candidate space is flat
enough that width alone suffices, generation is not past its culminating point, and
effort should move back to generation and to width.

## 7. Negative result

Publish the rules that failed, with the margin and the conditions, and publish the
batches that scored well and proved biologically empty. The second is the more useful
record: it is direct evidence about the proxy, and it is the kind of result a campaign
optimising its own metric will otherwise never write down.
