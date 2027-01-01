# How long is an answer about every species?

> As we move from shared rules to species-specific details, a short question that once needed one answer may need a million.

**Lean 4–proved under the assumptions below.** In the model below, each step down the tree multiplies the cost by the branching factor. One more shared law can remove that increase entirely.

**Open in biology.** The empirical issue is how much remains shared *after* supplying the genomes and previous discoveries. This bears on [P9 and P10](../../PROBLEMS.md#p9-minimal-description-of-cellular-context) and complements [H6 on discovery by scope](https://github.com/jutaipal/solving-biology/blob/95c0960ca2cf3d3412050e17df89a7207296e3f9/PRINCIPLES_OF_HOW.md). No biological directive was executed.

## Further results

* [Which experiments belong together?](JointDesign.md) derives parallel runs, grouping and exploration spending jointly from completed tables and pilot observations. It also proves why the exact complexity alone cannot determine the allocation.
* [The value of time, comparable measurements and exploration](ResearchValue.md) asks when faster delivery and more precise comparisons justify extra experiments and how the best exploration share changes.
* [Which experiment should come next?](NextExperiment.md) proves an exact adaptive rule for minimising the worst-case number of measurements needed to select an optimal split.
* [Deriving a first split from the data](ObservedSplit.md) counts distinct responses, finds optimal flat partitions and proves why missing observations can reverse the choice.
* [Does the first split determine how many rules we need?](FirstSplit.md) tests the algorithm–parameter split, prices all five partitions of three roles and separates the number of fields from the number of decoders.
* [When do two flat representations pay?](Finite.md) forbids nesting, proves finite exact and lossy bit bounds, and prices the choice of a third format including translation work.
* [Which discoveries come first?](Discovery.md) gives first-acceptance probabilities for a search that never sees the hierarchy.
* [Does a complete explanation require two axiom systems?](Descriptions.md) separates exact and lossy descriptions and checks when formulas and graphs are interchangeable.

## A short question with a fixed standard of coverage

> What is the next response in every species?

The investigator and the reader share the species tree, the question template, the current level, the genome strings and an agreed family of possible rules. The cost is new information returned by the subject, or sent to a reader who has that same background. A reader given only the words of the question would need more context. The costs of formulating hypotheses, computation and sending experimental instructions are outside this channel.

Take a balanced tree with $N=b^D$ species. Each species has a path of length $D$ and a known string over a four-letter alphabet. At depth $d$ there are $b^d$ clades. A rule inherited by all descendants of one node has $2^k$ possible settings. Each setting acts on the species' own genome, so the same rule can give different predictions.

Two assumptions do the work.

1. **Full range of possibilities.** After conditioning on public information, every combination of settings at the requested nodes is possible. Worst-case recovery needs no probability distribution. The average-length result uses a uniform distribution on these combinations.
2. **Observable distinctions.** If two settings differ, at least one descendant has a different prediction. The descendants may distinguish the settings collectively. Invisible differences carry no obligation to report them.

A level represents an additional prediction at equal resolution across species. It does not represent the passage of time. The biological interpretation of the root as common molecular biology and the leaves as species particulars is a hypothesis.

## What the investigator can learn

The response alphabet has $2^c$ symbols. A deterministic investigator may choose each question from all earlier replies. There are at most $2^{ct}$ transcripts of $t$ noiseless replies. At one level there are $(2^k)^{b^d}$ possible assignments. Observability makes all their prediction maps different. If two maps yielded the same transcript the investigator would give the same output on both and fail on at least one.

Conversely, when any function of the unknown can be queried, index the assignment, send its digits and reconstruct the predictions. Thus the exact condition for success on every assignment is

```math
ct \ge L_d,\qquad L_d=k b^d,\qquad
\text{species per setting}=b^{D-d}.
```

The same counting argument bounds the success fraction under the uniform law by $\min(1,2^{ct-L_d})$. Even when binary interviews can stop early, their mean length is at least $L_d$ for exact recovery under that law. The Lean proof gives an integer source-coding inequality by induction on the interview tree. For $m$ distinguishable cases, sum of depths $S$ and any natural $h$, it proves $m(h+1)\le S+2^h$. Substitute $m=2^h$.

A narrower channel can attain the bound in a useful special case. If a species readout returns $k$ bits and its genome lets the investigator invert that readout to the local setting, one representative per clade suffices. Even arbitrary adaptive $k$-bit replies cannot use fewer rounds. Noise, inaccessible contrasts and unobservable states can make the bound unattainable in practice. Alphabet size alone does not establish the capacity of a noisy assay.

## Why the broad answers can run out early

For any fixed set $S$ of distinct levels the exact cost in bits is $k\sum_{d\in S}b^d$. Joint coding and adaptive experiments are allowed. With $b>1$, $k>0$ and equal value per complete level, the uniquely cheapest set of $r$ levels is $0,\ldots,r-1$. The next increment costs $k b^r$. Once this exceeds a given bit budget, every deeper complete level also exceeds it.

For a binary tree with 1,024 leaves and one new bit per node, one bit answers the first question for all species. Only four complete levels fit individually in eight bits or fewer. The final level alone costs more than the previous ten combined.

| Depth | New answer bits | Species per setting | Cumulative bits |
|---:|---:|---:|---:|
| 0 | 1 | 1,024 | 1 |
| 1 | 2 | 512 | 3 |
| 3 | 8 | 128 | 15 |
| 9 | 512 | 2 | 1,023 |
| 10 | 1,024 | 1 | 2,047 |

This orders optimal *targets*. It cannot force an order on historical discoveries. An investigator could learn private facts first or lack access to the common mechanism. A single fixed target also does not get intrinsically harder as knowledge accumulates. The short template here asks for further resolution each time. Predictive reach counts distinct species served by a rule. It does not count repeated applications of the same bit as independent evidence.

## What the strings change

If the task is to transmit $m$ arbitrary unknown DNA strings of length $\ell$, the full family costs $2m\ell$ bits in the worst case. When the strings are inputs, the question is which *additional* settings the predictions require.

* A known interpreter of known genomes needs zero new replies, however long the strings.
* If all clades share one still unknown setting, the exact answer costs $k$ bits at **any** depth. The tree, genomes, readouts and channel are unchanged. Only the set of possible assignments has changed.
* In the four-species check, a public genome letter selects direct or reversed ordering of a binary setting. Exhaustive enumeration gives 2, 4 and 16 distinct response maps over three depths with free settings, versus 2, 2 and 2 when settings are shared.

**Discriminating observation.** A short common rule that predicts the supposed particulars in independently held-out clades at the required accuracy would challenge the assumption of independent residual choices. To distinguish this from memorisation, count new rule and exception bits, fix the genome information available to both sides, and hold coverage, measurement precision and provenance separation constant. Poor transfer alone cannot establish incompressibility.

## Proof and reproduction

[Hierarchy.lean](Hierarchy.lean) uses only Lean's standard library. [Audit.lean](Audit.lean) checks the enumerations, an exact boundary of 341 versus 342 three-bit replies, and the dependencies of the main theorems. [results.txt](results.txt) contains the output. No sampling or seeds are involved.

| Result | Lean declarations |
|---|---|
| Adaptive channel and maximum number correct | `channel_iff`, `level_channel_iff`, `level_success` |
| Tree, genome-dependent predictions and local probes | `cladeCodec`, `genome_channel`, `local_channel` |
| Joint cost, optimal targets and exhaustion | `hierarchy_channel_iff`, `optimal_targets`, `marginal_ratio`, `exhausted` |
| Mean length of variable binary interviews | `Interview.tree_bound`, `level_mean`, `hierarchy_mean` |
| Unknown strings and counterexamples | `dna_strings`, `genome_only`, `shared_exception` |

Run from the repository root with Lean 4.16.0 installed.

```bash
cd theory/hierarchy
nohup bash verify.sh > rerun.txt 2>&1 && diff -u results.txt rerun.txt
```

For the information-theoretic background see Shannon, [A Mathematical Theory of Communication](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf), and Allen, Stacey and Bar-Yam, [Multiscale Information Theory and the Marginal Utility of Information](https://doi.org/10.3390/e19060273). The latter studies how much a description reveals across components. The calculation here concerns exact prediction across a specified tree.
