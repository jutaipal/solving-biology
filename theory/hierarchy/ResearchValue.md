# The value of time, comparable measurements and exploration

**Scope.** The [minimum-question theorem](NextExperiment.md) answers how many measurements guarantee an optimal split at a fixed level of knowledge. A public-benefit objective also needs the value of earlier use, the consequences of a wrong choice, and the opportunity cost of research. Those values are inputs to the analysis. Compression alone cannot determine them.

**Main result under an additive run effect.** Keep the quantities being compared in the same run, then replicate that comparison across independent runs. This can protect the precision of a difference and improve the accuracy of an overall level at the same time. Starting two separate experiments on the same day does not make them a paired measurement.

## 1. What exactly is lost by separating experiments?

For measurement errors $e_A,e_B$, the error in $B-A$ is $e_B-e_A$. Sum over a finite list of scenarios, repeating rows to represent integer weights. Write $M=\sum(e_A^2+e_B^2)$ and $C=\sum e_A e_B$. [ContrastPrecision.lean](ContrastPrecision.lean) proves

```math
L_{B-A}=M-2C,\qquad L_{B+A}=M+2C.
```

When errors are centred, $C$ divided by total weight is their covariance. Otherwise these are squared-error identities including bias. For equal scenario weights across designs, pairing improves the difference exactly when

```math
M_{\rm paired}-M_{\rm separate}<2(C_{\rm paired}-C_{\rm separate}).
```

This condition allows the noise of the individual readings to change. At fixed marginal error, greater positive covariance improves the difference and worsens the mean. A common offset cancels in a difference. An interaction of the run with A or B need not cancel.

### Equal-cost comparison

**Lean-checked finite example.** Assume two run offsets $u,v$ that independently take values $-3,+3$, and four independent reading errors of $-1,+1$. The true difference is three units. All 64 sign combinations have equal weight. There are two readings of A and two of B. The first two designs both use two runs with two slots each.

| Assignment | MSE of difference | MSE of grand mean | Wrong ranking |
|---|---:|---:|---:|
| A and B in each run | 1 | 4.75 | 0/64 |
| Both A in one run, both B in the other | 19 | 4.75 | 16/64 |
| All four in one run, if available | 1 | 9.25 | 0/64 |

[PairedBlocks.lean](PairedBlocks.lean) proves that the grand mean is identical under the first two assignments for **every** value of these offsets and errors. Separating A and B adds $v-u$ to the error in the estimated difference. The factor of 19 follows from the chosen noise magnitudes. It is not a laboratory estimate. The one-run control shows why an independently repeated *pair* can be valuable even when the original comparison looks precise.

### What a shared reference buys

A second calculation uses one reading per target. The reference option adds a reading of the same stable reference in each run, with its own independent one-unit error. Under additive offsets the difference between reference-corrected measurements loses both run offsets and acquires the difference of the reference errors.

| Assignment | MSE of difference | Wrong ranking |
|---|---:|---:|
| Paired targets | 2 | 0/64 |
| Separate targets | 20 | 16/64 |
| Separate with two reference readings | 4 | 4/64 |
| Separate, no drift and no reference | 2 | 0/64 |

The last row is a negative control. If offsets are absent, those reference errors would make the comparison worse. Under an unknown slope **and** intercept, a single reference level can still leave opposite rankings possible. The finite counterexample in `affine_ambiguity` uses a nonzero shared reference.

## 2. When do extra experiments or a more expensive design pay?

**Time alone.** Suppose each experiment costs $c$, one round lasts $t$, and a delay of one time unit loses $v$ units of usable benefit. On one serial instrument, if only the final result matters and all policies deliver the same result, the loss for $n$ tests is $n(c+vt)$. Counting tests is then sound.

With enough simultaneous capacity, the [six possible tables](NextExperiment.md) have a different optimum. [ValueOfTime.lean](ValueOfTime.lean) proves against every adaptive policy of nonempty batches of the three informative measurements that the minimum worst-case loss is

```math
\min(2c+2vt,\ 3c+vt).
```

The two-question strategy uses two rounds. Testing all three together saves one round and wins exactly when $vt>c$. Any first batch missing one of the three leaves at least two possible tables with different winning splits indistinguishable, so some path needs a second round. This particular result assumes noiseless answers.

**Precision and decisions.** For uncertain outcomes use expected loss from the actual decision. In the one-reading comparison, suppose a wrong ranking costs $L$, and all designs finish at the same time. [PrecisionChoice.lean](PrecisionChoice.lean) proves that a common run beats unadjusted separate runs if its extra charge is less than $L/4$. References beat unadjusted runs if their total extra charge is less than $3L/16$. Both comparisons use a fixed rule that chooses by the observed ranking. If the expected loss already prices the consequences of poor precision, adding a second penalty for the same error double counts it.

## 3. What share should go to exploration?

For $B$ slots, let $G(k)$ be the best downstream benefit attainable from $k$ exploratory slots, evaluated over a declared finite horizon with stated weights. Let $p$ be the foregone value per slot of current use, in the same units. The objective here is $G(k)+(B-k)p$. [Exploration.lean](Exploration.lean) proves that moving from $i$ to $j>i$ exploratory slots pays exactly when $G(j)>G(i)+(j-i)p$. This works for bundles. Two studies may be worthwhile together even when neither one pays for itself alone.

**Illustrative allocation.** There are four equal slots. A slot in current use yields one unit this period. Four possible lines of research have mutually exclusive success weights 4, 3, 2 and 1 out of 20. In the other ten cases none succeeds. Results arrive after one period. With four more periods of possible use, a success followed by the correct choice yields eight units. An incorrect choice loses eight. Measurement noise is independent of the success event. The rule chooses by observed ranking and the gap has magnitude three in either direction.

[ExplorationPrecision.lean](ExplorationPrecision.lean) checks all 16 subsets. Under these prices and the fixed decision rule, each optimum is unique.

| Measurement design for exploring a line | Optimal exploratory slots | Expected total benefit |
|---|---:|---:|
| Paired | 2 of 4 | 4.8 |
| Separate | 0 of 4 | 4 |
| Separate, reference costs already covered | 2 of 4 | 4.45 |
| Separate, additional reference cost 0.1 per line | 1 of 4 | 4.2 |

Only the error frequency and the stated charge change across rows. With accurate decisions, changing the horizon alone from 3 to 4, 5, 7 or 12 periods gives 0, 1, 2, 3 or 4 exploratory slots respectively. There is no universal exploration percentage here. A protected minimum for unmodelled opportunities is a policy choice. The finite list of projects cannot value possibilities it excludes.

## 4. Relation to the research programme

* [Solving biology D00](https://github.com/jutaipal/solving-biology/blob/e1888058374bfa361d3ce0d3cdcb530849d1ba8b/DIRECTIVES/D00-ceiling.md) calls for a reproducibility ceiling under varied nuisance conditions and a floor for decision utility. Both are needed. Within-run precision alone cannot establish cross-site accuracy. The [cycle budget](https://github.com/jutaipal/solving-biology/blob/e1888058374bfa361d3ce0d3cdcb530849d1ba8b/README.md) prices width and elapsed cycles under its own assumptions. If changing width affects precision or comparability, measure that effect before applying a cost-only rule.
* [Composable science T5 and T6](https://github.com/jutaipal/composable-science/blob/1edf3480112ca9ea36ea35d3082ae49416fcee85/lean/FormalDistributedScience.lean) address unknown multiplicative scales and independent lab bias. T5's single-anchor proof uses a pure positive scale. The additive and affine cases here have different assumptions. T6's averaging result and the gains from pairing are compatible because the quantities being estimated differ.
* The [reported cross-lab comparison](https://github.com/jutaipal/composable-science/blob/1edf3480112ca9ea36ea35d3082ae49416fcee85/results/RESULTS_REAL_L2.json) gives RMSE 4.8945 and 0.8616 before and after reference calibration for the same baseline on 76 cases. Pearson correlation remains 0.3884. That is evidence of a scale issue in the repository's benchmark. It does not measure the effect of pairing, nor does it validate the synthetic prices or rates here. Those data were not reanalysed.

**When to reconsider.** Measure uncertainty on the actual quantity used in the decision. Compare designs at matched reading count, cost, capacity and time. Reassess when there are run-by-condition interactions, correlated site biases, drifting references, unequal harms or benefits that depend on other discoveries. No biological directive was executed and these figures do not prescribe a research budget.

## Verification

[UtilityAudit.lean](UtilityAudit.lean) prints the [exact results and theorem dependencies](utility_results.txt). Arithmetic uses finite sign combinations and integer weights. All examples are deterministic. In `theory/hierarchy` with Lean 4.16.0 and its standard library, run

```bash
nohup bash verify_utility.sh > rerun_utility.txt 2>&1 && diff -u utility_results.txt rerun_utility.txt
```
