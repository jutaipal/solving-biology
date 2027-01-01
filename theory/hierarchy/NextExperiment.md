# Which experiment should come next?

**Proved in Lean 4.** Ask the question whose hardest possible answer leaves the fewest further questions under optimal follow-up. Stop as soon as a single split is optimal in every remaining completion. Several completions can still be possible at that point.

The objective here is to **return one optimal split** from the [finite description comparison](ObservedSplit.md). A measurement gives the exact value of one queried cell and each measurement counts as one question. There is no probability distribution over unknown tables. The guarantee concerns the largest number of questions on any possible path. The response descriptions remain flat. Only the sequence of experiments adapts to the observations.

## Same observations, three different guarantees

Use the previous four-by-four table with responses in $\{0,1,2,3\}$ and known diagonal $0,2,2,0$. The same five flat descriptions compete under the previous bit prices. The following guarantees change only the set of completions admitted by the investigator.

| Admitted completions | Minimum worst-case questions | First experiment |
|---|---:|---|
| Only the two formulas from the earlier counterexample | 1 | Any of eight distinguishing entries, including $(0,2)$ |
| Six specified tables below | 2 | Only $(0,3)$ |
| All $4^{12}=16,777,216$ tables consistent with the diagonal | 12 | Any missing entry ties |

The smaller candidate lists are extra information. The diagonal alone provides no basis for selecting one of them. A guarantee obtained on a shortlist is conditional on the real table belonging to it.

### Why equally balanced experiments can differ

For the six-table example write $A=F(0,1)$, $B=F(0,2)$ and $C=F(0,3)$, with zero-based indices. The rest of the first row is $F(0,0)=0$. For rows 1 to 3 the responses are respectively $(0,2,0,2)$, $(2,0,2,0)$ and $(2,0,2,0)$. The six allowed first rows and their winning descriptions are specified below. Lean verifies each winner directly against all five description lengths.

| A | B | C | Optimal split | Bits |
|---:|---:|---:|---|---:|
| 0 | 0 | 0 | Label Y | 27 |
| 0 | 0 | 2 | Joint label | 29 |
| 0 | 2 | 0 | Joint label | 29 |
| 0 | 2 | 2 | Joint label | 29 |
| 2 | 0 | 2 | Separate labels | 25 |
| 2 | 2 | 0 | Joint label | 29 |

Both B and C divide the six possibilities three against three. Starting with B needs three questions in the worst case. Starting with C guarantees two. **The value of an experiment depends on which distinctions remain to be made.**

1. Ask C.
2. If C is zero, ask B. A zero selects Label Y and a two selects Joint.
3. If C is two, ask A. A zero selects Joint and a two selects Separate.

At either Joint leaf, two completions survive and agree on the optimal split. Asking a third question would provide information without improving this decision. [AdaptiveChoice.lean](AdaptiveChoice.lean) checks the optimal first question, both continuations, both balanced counts and the leaves.

### Why all twelve can be necessary

Consider the table whose first two rows are $(0,2,0,2)$ and whose last two rows are $(2,0,2,0)$. Separate labels win uniquely at 25 bits. Replacing **any one** off-diagonal cell by 1 leaves the observed diagonal unchanged but makes the raw table the unique winner at 33 bits.

A procedure that skips that cell on the original table sees an identical transcript on the altered table and must return the same answer on both. It would be wrong on one. This applies to each of the twelve cells on the same execution, including for adaptive procedures. Asking all twelve and scoring the completed table attains the bound. [DiagonalQuestions.lean](DiagonalQuestions.lean) proves both directions without enumerating millions of tables. The twelve-question lower bound is a worst case. Other paths may finish sooner.

## The general result

Let $S$ be the finite list of completions consistent with the observations and declared constraints. Let $O(w)$ contain every acceptable optimal split in completion $w$, including ties. Let $S_{q,a}$ keep exactly those completions predicting answer $a$ to experiment $q$. On solvable states the minimum guaranteed number of experiments obeys

```math
D(S)=
\begin{cases}
0 & \text{if }\bigcap_{w\in S}O(w)\ne\varnothing,\\
1+\min_q\max_{a:S_{q,a}\ne\varnothing} D(S_{q,a}) & \text{otherwise}.
\end{cases}
```

In this formula discard questions with fixed answers. The executable proof instead tests finite budgets $0,1,\ldots,|Q|$ and permits redundant questions in competing strategies. If a budget of $n+1$ suffices after choosing $q$, every possible answer must admit a continuation using at most $n$ questions. Conversely those continuations form a successful policy. Induction proves the decision procedure exact against **all adaptive policies** using the menu. A fixed-answer question cannot be optimal at positive minimum depth.

[Experiment.lean](Experiment.lean) proves the recurrence and budget search. [QuestionBound.lean](QuestionBound.lean) proves that asking every available question once can simulate any successful policy. Therefore exhausting this finite search really does establish impossibility. [NextExperiment.lean](NextExperiment.lean) proves that the returned list contains exactly the optimal first actions, that recomputing after a possible answer strictly decreases the budget, and that failure means no admissible policy succeeds.

## Using the selector

Supply a nonempty finite list of plausible completions, an experiment menu, a nonempty list of possible final decisions, a finite response function and an acceptance test. Use a nonempty answer alphabet. Check data consistency before selection. Empty branches in the internal search are unreachable and impose no additional questions.

```lean
import AdaptiveChoice
import NextExperiment
open AdaptiveChoice

#eval task.recommend worlds
#eval task.recommend (task.branch worlds C 0)
#eval task.recommend (task.branch worlds C 2)
```

A result of `some (n, actions)` gives the minimum worst-case count and every optimal first action. Pick any listed question, observe its result, filter with `branch` and recompute. A zero budget lists acceptable final decisions. A result of `none` means no available policy can guarantee a correct decision. If a real observation empties the candidate set, revisit the model or measurement assumptions.

The reference search is exponential and suited to small explicit lists. The proof minimises measurements, with no claim to minimise planning time. Different objectives such as expected cost under a prior, unequal assay costs, noisy readings or identifying all tied optima require a different specification. Predictions outside the candidate list are unprotected.

## Verification

[ExperimentAudit.lean](ExperimentAudit.lean) checks the examples, a shared winner with different tie sets, and an impossible case with indistinguishable responses. [Recorded results](experiment_results.txt) include the selected questions, costs and Lean dependencies. No sampling is used. From `theory/hierarchy` with Lean 4.16.0 and its standard library, run

```bash
nohup bash verify_experiments.sh > rerun_experiments.txt 2>&1 && diff -u experiment_results.txt rerun_experiments.txt
```
