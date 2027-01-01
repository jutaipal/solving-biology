# Which experiments belong together, how many should run now, and how much should go to exploration?

**Proved for a finite decision problem.** Given a set of possible responses with empirical weights, a measurement channel, costs and a value for acting over time, the optimal next batch, its grouping and the resulting exploration share can be calculated jointly. The policy can stop immediately if acting now is best. Reconsider the plan after observing the entire batch.

**Also proved.** Incomplete observations, the exact complexity of the generator, a fixed budget and the duration of one round can all be identical while the optimal allocations differ. Even the frequencies of the correct decisions can agree. What matters is which decisions the available measurements can change.

## Equal complexity, different answers

[JointExact.lean](JointExact.lean) constructs three complete four-by-four tables. Their observed diagonals are all `[0,2,2,0]`. Each has a minimum bill of **exactly 27 bits** under the same [five flat descriptions](ObservedSplit.md). Each population below contains two equally weighted tables. In each, one table favours X parameters and the other Y parameters.

| Population | Observations available on the three target cells | Optimal first action | Research share |
|---|---|---|---:|
| Left and right | The two tables disagree on B and C | Measure B or C alone, or pair A with B or C | 40% |
| Left and shadow | Both give the same three readings | Act immediately | 0% |

The measurement options, horizon 24, duration 4, budget 5 and payoff are identical. For the second population even a sequence of permitted measurements cannot distinguish the two tables. The full tables do differ elsewhere. Additional accessible cells could change the result. `JointExact.no_rule` proves the two sets of optimal first actions are disjoint for identical summaries. These are finite code lengths relative to a specified language. They are not language-independent program lengths.

## What can be computed from tables

[JointTables.choose](JointTables.lean) accepts completed historical tables, a list of observed cells and past contrasts for the current case, lower and upper limits on minimum description length, horizon H, round duration t and budget B. Set the two limits equal to supply an exact length. A lower limit of zero and an upper limit of 33 admit every table in this language because the raw option always costs 33 bits.

* It retains compatible records, preserving multiplicity. For each record it computes all five bills and keeps all minimisers. The caller supplies no winning labels or project-specific gains.
* The returned policy can inspect a reply only after buying the batch. Hidden table values determine hypothetical replies and score decisions. They are inaccessible to the decision at that point. The result also includes all tied first actions, the expected research fraction as two integers, the summed benefit and the support count. Divide the benefit by that count to obtain its empirical mean.
* The entry point returns `none` for zero support, budget or duration. A positive budget that cannot buy a run gives a valid immediate decision. A zero horizon permits only immediate action.

For example, the following uses the previous synthetic tables, without supplying their winning splits. Run in a Lean file importing `JointAudit` after building its dependencies.

```lean
open JointTables AdaptiveChoice
#eval (choose (JointAudit.pilot 0 29) (JointExample.archive.map finish) 24 4 5).map
  fun r => (r.firstChoices,r.spend,r.totalBenefit,r.support)
```

The output contains `[ab,c]`, `(20,25)`, 105 and 5. The first two targets share a run while C occupies a second run with a reference. Both runs start together.

## Why the rule is optimal

[JointSearch.lean](JointSearch.lean) defines a finite model. A world can include a full finite sequence of measurement errors, including correlated errors. Repeated records implement integer weights. With n rounds remaining, b funds and compatible records S, compare acting now with each affordable design q. Let F include any immediate net benefit while research proceeds, U the value of acting now, and Sᵣ the records giving reply r to q. Using totals over records avoids rounding conditional probabilities.

```math
V(n,b,S)=\max\left\{
\max_p\sum_{w\in S}U(n,b,p,w),\quad
\max_{q:c(q)\le b}\left[\sum_{w\in S}F(n-1,b,q,w)
+\sum_{r}V(n-1,b-c(q),S_r)\right]\right\}.
```

Only the first term is available at zero rounds. Initially n is the integer quotient of H by t. The reply comes from all blocks of q jointly. No conditional independence of the measurements is used. [JointOptimal.lean](JointOptimal.lean) proves, by partitioning the rows on replies, that replacing every continuation by its optimum cannot lower the total. Induction then compares the selected policy with **every legal adaptive tree**, including trees that repeat tests, stop early or depend on previous replies. The calculation is exact for the declared action list and finite data. It can be expensive as the horizon and number of outcomes grow.

* `optimal_solve` proves attainability and optimality. `roots_iff` characterises every optimal first action.
* `within` and `limits` bound time and money along each path. Spending is never averaged to enforce the budget.
* `share` computes the sum of research outlays divided by budget times number of records. This is the expected share for the returned policy. The search chooses a representative in a tie. Equal welfare need not imply equal spending.
* `JointTables.verified` connects these guarantees to the raw-table result. `computed` and `retained` check the winning labels and the filter.

## Low what — an illustrative allocation

[JointData.lean](JointData.lean) uses targets A, B and C at cells (0,1), (0,2) and (0,3). Each run costs two units and holds two readings. A singleton uses a stable zero reference in the second slot and returns a level. A pair returns the signed difference, for example B minus A. Shared additive offsets cancel exactly. This idealised channel keeps no absolute level from an unreferenced pair. [Earlier precision calculations](ResearchValue.md) treat additional reading error. There is no such error in this example.

A batch can use any nonempty subset of the targets, each at most once in that round. `complete` checks all assignments to runs up to reordering, giving 13 designs before the budget filter. Separate runs in one batch take the same time t. Research is defined here as spending to acquire information. Each unspent unit earns one unit of benefit in established use. A correct final decision earns one more per remaining time unit. A wrong decision earns no such benefit. This proxy is replaceable whenever time, harm, deployment or shared capacity carry different prices.

[JointExample.lean](JointExample.lean) uses records 0 through 4 of [the six completions](AdaptiveChoice.lean), once each, with a 29-bit ceiling. We selected this small example to expose the change of design. The cases are synthetic. There are five units of budget and 24 time units.

| Round duration t | Initial runs | What to measure | Expected research share | Mean benefit |
|---:|---:|---|---:|---:|
| 1 | 1 | A and B together, then C only if B−A is zero | 56% | 24.8 |
| 2 | 1 | Same staged design | 56% | 23.4 |
| 3 | 1 or 2 | Staged or parallel | 56% or 80% | 22 |
| 4 | 2 | A and B together, C with a reference in parallel | 80% | 21 |
| 5 | 2 | Same parallel design | 80% | 20 |
| 6 or more | 0 | Act on the current best choice | 0% | 19.4 |

**Where the switch comes from.** Two of the five cases need C after observing B−A. Staging uses 14 budget units across the five hypothetical cases and seven elapsed rounds in total. Parallel work uses 20 units and five rounds. Buying C up front wastes six units in the three cases that did not need it, and saves two rounds in the other cases. Parallel work wins this comparison when $2t>6$. The totals for staging, parallel work and acting immediately are $131-7t$, $125-5t$ and $97$ respectively while these schedules fit. Exhaustion of the other choices matters for claiming a global optimum. At t = 3, both schedules achieve 110. The staged path spends 40% or 80% depending on the first observation. Its expected 56% is not an up-front quota.

**Checks against alternative explanations.** At t = 4, restricting work to a single run per round reduces total benefit from 105 to 103. Disallowing paired targets reduces it to 97. Replacing the response–decision relation by the exact product of its empirical marginals makes immediate action best even at t = 1. Moving to records `[0,2,2,5,4]` preserves the diagonal, bit counts and winning labels in order, yet a single B–C run now wins at t = 4. Tightening the original cap to 27 instead leaves two records and four tied first designs. A pilot difference of +2 resolves the original population without further work. An impossible reading of +1 yields no recommendation.

## Verification and limits

[JointAudit.lean](JointAudit.lean) prints the per-case decisions, checks the raw-table interface and records theorem dependencies. The Lean kernel verifies the general theorem, the two exact-length cases and the main numerical reports at t = 1, 3, 4 and 6. [joint_check.py](joint_check.py) independently enumerates attainable triples of correct decisions, delay on correct paths and spending. It keeps every distinct triple before pricing any policy. It checks the entire integer duration range 1 through 25, the controls and budget changes. All larger durations also permit zero rounds. [Raw results](joint_results.txt) are deterministic.

In this directory with Lean 4.16.0 and Python 3 on the path, run

```bash
nohup bash verify_joint.sh > rerun_joint.txt 2>&1 && diff -u joint_results.txt rerun_joint.txt
```

**Open for a real research programme.** The proof assumes the empirical frequencies apply to the next case. It gives no guarantee for unrepresented mechanisms, correlated duplicates treated as independent evidence or a shifting measurement channel. Validate on independent completed cases withheld from the archive. Check the accuracy of predicted replies, decision errors, durations, costs and realised benefit against a staged baseline and a fixed parallel design. Revise the channel if contrasts fail to cancel run effects or drift dominates the reference. Revisit the benefit model if identifying the shortest description poorly predicts the consequences for people. No biological directive was executed.
