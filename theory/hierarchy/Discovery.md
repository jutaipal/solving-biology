# Which discoveries come first?

> A rule that works in many places has many chances to be found. Requiring it to work again can favour it even when the investigator has no map of the field.

**Scope.** The [earlier theorem](README.md) gives the cheapest complete levels when the hierarchy is known. This note studies discovery order with the hierarchy hidden. The result is probabilistic and depends on what the investigator sees. The companion [description-length note](Descriptions.md) asks how many distinct languages an optimal answer requires.

## A search with no tree in it

The investigator has a list of questions in arbitrary order. For each attempt, draw a question uniformly, draw a species uniformly, and read a response. Use that response to predict the result in $r$ further independent draws from the same population. Accept the first candidate that passes all checks. Draws are with replacement. Each attempt starts fresh. The investigator never sees the depth of a question, the list of clades, or which species share a rule.

The readout can use a publicly fixed transformation of the genome and the observation. For example, a response might tell us which of several known predictors fits an observation. If the transformation secretly supplies clade identity or was fitted on the checks, the experiment no longer tests blind discovery. A repeated response establishes predictive agreement on the sampled cases. It does not certify a universal mechanism.

**Lean 4 result.** For a fixed question, let $p_a$ be the fraction of the population returning response $a$. The probability of passing is

```math
w=\sum_a p_a^{r+1}.
```

The first draw selects response $a$ with probability $p_a$. Each independent check agrees with probability $p_a$. Summing over possible first responses gives the formula. The proof counts ordered records, including repeated draws, so no distribution on unknown trees is needed.

If one attempt has $M$ equally likely records, $F$ failures and $W_j$ acceptances of type $j$, the number of length-$t$ histories whose first acceptance is $j$ is

```math
W_j\sum_{i=0}^{t-1} F^i M^{t-1-i}.
```

All candidates have the same multiplier. At **every positive horizon**, conditional on an acceptance, the chance of being first is proportional to the per-attempt acceptance mass. Unequal question frequencies multiply the masses. These are `collision` and `first_count` in [Discovery.lean](Discovery.lean). The special two-question comparison is `head_to_head`.

## Where the hierarchy enters the result

Suppose a question at depth $d$ has $b^d$ equal-sized groups with distinct observable answers. The investigator need not know this. There is one question per depth, all proposed equally often. Then

```math
w_d=b^{-dr},\qquad
P(d\text{ first}\mid\text{some acceptance})=
\frac{b^{-dr}}{\sum_{j=0}^D b^{-jr}}.
```

At $r=0$, every depth is equally likely. Each broad answer is easier to encounter than **one specified** narrow answer, but there are more narrow answers. The two effects cancel. At $r>0$ a second encounter with the same answer is more likely at a broad level. Each further check multiplies the odds of a parent depth over its child by $b$. The investigator can be ignorant of both $b$ and $d$.

Under the full family in the earlier coding problem, the cost of a complete level is $L_d=k b^d$. In this distinct-response example the first-acceptance weights are exactly $(k/L_d)^r$. This relates breadth to the cost of the *whole level*. A single accepted response is not a reconstruction of the entire level. The equality uses a full family for the worst-case coding cost and a particular distinguishable realisation for the search.

**Numerical consequence.** Consider 1,024 species on a binary tree with eleven equally sampled questions. Different groups must be distinguishable within each question, so the deepest one requires at least 1,024 possible response labels. The earlier one-bit-per-node example alone does not guarantee that. The [audit](OrderAudit.lean) checks the integer weights for the following conditional probabilities.

| Independent checks after the initial observation | Chance the first accepted candidate is the universal one |
|---:|---:|
| 0 | 9.09% |
| 1 | 50.02% |
| 2 | 75.00% |
| 4 | 93.75% |

These are model predictions. No biological observations enter the calculation. A first acceptance from a deeper level can be misleading. More checks also cost more experiments. The ordering measures first acceptance, not expected wall-clock efficiency.

## When the apparent order disappears

* **One exception.** Every species observed so far may agree while an unobserved species differs. `hidden_exception` gives indistinguishable transcripts. An investigator selecting the next probe solely from that history makes the same choices in both worlds until it touches the exception.
* **Shared response labels.** If every non-root level gives two equally frequent observable responses, every such level has weight $2^{-r}$. With ten such competitors and four checks the root wins with probability $16/26$, or 61.54%. If all questions look constant, the odds revert to 1 in 11.
* **Hidden rule.** A common genome-dependent rule may produce four different raw answers while a local rule produces two repeated pairs. On four species and one check, the local question passes on 8 of 16 records and the shared one on 4. A shared mechanism that the channel cannot reveal need not be found early.
* **Sampling and interpretation.** Repeated views of the same specimen, adaptive reuse of validation data and unequal access to questions can change the result. An uninformative constant can pass every equality test. Scientific use would require a fixed, predictive improvement over a reference, a matched null, and independent confirmation of the claimed scope.

These examples disprove the unrestricted historical claim. A useful empirical test would compare genuinely unseen contexts at matched proposal rates and cost, measuring the value of successful predictions as well as their frequency.

## When the short answer itself must be found

A different experiment separates the length of a proposed explanation from its reach. Fix a self-delimiting language, a public test of predictive success and a run-time limit. Draw a uniformly random $B$-bit tape. If a program finishes within the limit after consuming a prefix, test it on $r$ independent cases. Reject unparseable tapes and timeouts. A program $p$ of length $\ell\le B$ that passes on a fraction $q$ of cases occupies $2^{B-\ell}$ tapes. Its first-acceptance weight is

```math
2^{-\ell} q^r .
```

This is a theorem for that proposal channel. Uniform sampling of *program names* instead of bits would remove the length factor. The code includes every rule, scope specification, exception and selector unavailable to the reader. Equivalent programs contribute their combined mass. A claim that applies only to one subgroup cannot obtain full coverage by silently discarding other cases.

**Aggregate guarantee.** Let a particular $\ell$-bit program succeed with probability $q>0$. Group together all weak proposals with success probability at most $u<q$. Their combined proposal mass is at most one, however many exist. The odds of any weak first acceptance versus that particular program are therefore at most

```math
2^{\ell}(u/q)^r.
```

For a perfect 10-bit program and alternatives succeeding at most half the time, 20 checks give odds at most 1 to 1,024. This is conditional on the search returning an answer and gives no bound on how quickly a good program runs. The finite counts are `blind_program`, `many_bad` and `first_bad_odds`. This search assumes a language and a verification channel, with no need for the hierarchy.

## Reproduction

Run from `theory/hierarchy` with Lean 4.16.0. No sampling, learned parameters, external packages or random seeds are involved.

```bash
nohup bash verify_order.sh > rerun_order.txt 2>&1 && diff -u order_results.txt rerun_order.txt
```

The [recorded output](order_results.txt) includes two exact small enumerations. For four species the numbers of agreeing records after two checks are 64, 16, 4 and 28 for a constant, two equal pairs, four distinct labels and a three-to-one split respectively. In a separate two-attempt race on two species, 40 histories favour the common response, 20 favour the local response and 4 produce no acceptance. The formulas use the first successful attempt, including retries.
