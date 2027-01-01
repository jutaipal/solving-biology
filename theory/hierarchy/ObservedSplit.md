# Deriving a first split from the data

**Proved in Lean 4.** With a complete finite response table, a specified family of flat descriptions and a bit budget, we can infer what can share a parameter value. No independence assumption, change schedule or prior assignment of inputs to roles is needed. A unique minimum identifies a cheapest description within that family. Its causal interpretation remains an open question.

The [previous calculation](FirstSplit.md) assumed we knew how often each field needed refreshing. Here we start with the responses themselves. The question from [SAN](https://github.com/jutaipal/self-abstracting-networks/blob/626656029c898c45c210efccc41344838d0be233/README.md) is whether there is an advantage to separating a reusable rule from its settings.

## The data test

Imagine trying every candidate division of the input axes into cases $s$ and queries $x$. For one proposed division, put the complete response to every query in a row for each case. Let $a$ be the number of rows, $t$ the number of columns, $b$ the bits per response and $r$ the number of **distinct** rows.

A shared rule $A$ with a literal parameter label $p_s$ must satisfy

```math
F(s,x)=A[p_s,x].
```

If two rows differ at any query, giving them the same parameter would force two answers at a single address. Conversely, one label per distinct row suffices. When using the fewest labels, the grouping is forced up to renaming. The actual numbers used as labels are immaterial.

The candidate rule is a finite table of final answers. Each label is data. It cannot contain or execute a program. No rule calls another. Input axes, measurement precision and the allowed type of rule are public. The split itself is transmitted.

### Exact break-even condition

Write $w(u)$ for the smallest integer $j$ such that $u\le 2^j$. Use one common format bit. Charge $H$ further bits to describe the chosen split, $w(a)$ bits for the count $r-1$, and $w(r)$ bits for each row label. Raw storage costs $1+atb$ bits. The cheapest exact split at this cut costs $1+H+w(a)+a w(r)+rtb$ bits.

**The rule and its parameters beat raw storage exactly when**

```math
(a-r)tb > H+w(a)+a\,w(r).
```

The left side is the cost of duplicate response rows. The right side pays for explaining how to reuse them. [SplitLimits.lean](SplitLimits.lean) proves this inequality in `single_beats_raw`, and proves the uniqueness of the minimal row classes in `identified`. To win overall, this candidate must also beat or tie every other affordable cut, including those with several parameter groups.

## How to avoid assuming a binary split

Partition any subset of the input axes into disjoint groups. Leave the remaining axes as direct inputs to the rule. For each assignment to group $i$, compare its entire response as all other inputs range over their possible values. Let $a_i$ count the possible assignments and $r_i$ count their distinct response patterns. Let $t$ count the combinations of direct inputs.

All the separate minimum counts can be attained **at the same time**, even when groups interact. If two full inputs have the same labels, replace their groups one at a time. Each replacement preserves the answer in every context by the definition of a response pattern. So there is one well-defined output at the joint address. The replacements are a proof technique. The decoder performs a single joint lookup after reading the labels.

The exact minimum cost at this partition is

```math
1+H+\sum_i \big[w(a_i)+a_iw(r_i)\big]+bt\prod_i r_i .
```

The product counts the cells of the shared table. It makes no probabilistic assumption about how often any input occurs. The argument requires that the table provide an answer at **every** combination. Allowing arbitrary interactions costs storage here.

* [ObservedSplit.lean](ObservedSplit.lean) proves the necessary and sufficient factorisation test, `factor_iff`.
* [ProfileCount.lean](ProfileCount.lean) computes distinct response patterns directly. `count_lower` and `attainable` give the matching lower and upper bounds.
* [SplitCost.lean](SplitCost.lean) proves the exact budget test and that selecting the cheapest candidate beats or ties every assignment and every answer table in the supplied finite menu. The raw option is included. An application must supply the intended menu and honest header costs.
* For a specified error tolerance, `lossy_iff` reduces the problem to the least exact cost among all permitted reconstructed tables. This can be a large finite search. The executable experiments below solve the exact case only.

## What incomplete data can tell us

On observed cells alone, a proposed labelling works exactly when observations that land at the same complete address agree. Fill every unused address arbitrarily. With one parameter group this is a graph colouring problem. Connect two cases if an observed query has different answers in the two cases. Cases joined by an edge must receive different labels. With several groups the conflict test must be made on the joint address. Missing observations cannot be treated as evidence of equality.

**Proved counterexample.** For two four-valued inputs $x,y$, consider two possible complete fields, with outputs modulo four.

```math
F(x,y)=x+(y\bmod 2),\qquad G(x,y)=y+(x\bmod 2).
```

The same four diagonal observations are $0,2,2,0$. Here the extra header is four bits, two per axis. Lean checks the following costs.

| Complete field | Raw | Label X | Label Y | One joint label | Two separate labels |
|---|---:|---:|---:|---:|---:|
| F | 33 | 47 | **27** | 49 | 37 |
| G | 33 | **27** | 47 | 49 | 37 |

No learner receiving just the diagonal can guarantee the optimal split for both complete fields. The query $(0,2)$ returns zero for F and two for G. It distinguishes these two possibilities. Other completions may remain. See [SplitWitness.lean](SplitWitness.lean), especially `no_guarantee`.

## Exhaustive checks on eight binary inputs

**Computed in Python.** [split_search.py](split_search.py) reads only the binary response string and an optional read budget. It searches all 21,147 flat partitions including raw storage, with the input axes labelled 0 to 7, low bit first. Each split pays 32 bits to assign the eight axes to groups or to the direct inputs. Canonical group ordering removes duplicate names. Each parameter group uses one read and the shared table uses one. This counts direct table reads with public wiring, excluding search time. Every winning description is encoded and decoded to check its measured length and exact round trip.

| Input | Raw | Best one group | Best two groups | Best overall | Winning layouts |
|---|---:|---:|---:|---:|---:|
| One planted group, seed 8021 | 257 | 85 | 88 | 85 | 1 |
| Two planted groups, seed 8022 | 257 | 85 | 71 | 71 | 2 |
| Parity | 257 | 85 | 71 | 69 | 280 |
| Shuffled first fixture, seeds 9101–9119 | 257 | 292 | 295 | 257 | 1 in each run |

The first optimum recovered axes 0, 2, 5 and 7 from the observations. Their 16 assignments gave exactly two response patterns. The message contains one format bit, 32 layout bits, four count bits, 16 label bits and 32 shared output bits. The next layout cost 88 bits.

The second fixture retained the planted grouping and an equally short alternative. With a two-read limit it instead chose one group at 85 bits. For parity, three groups won, yet the 280 ties prevent a unique interpretation. A short parity instruction could lower the price considerably in another language. Every shuffle preserved the number of ones and repeated the full selection procedure. These are deterministic compression checks on synthetic tables, with no claim about predictive performance on unseen cases.

[Raw fixtures, winners and messages](split_search_results.json) and [Lean verification output](observed_results.txt) are included. The Lean proof establishes the cost formula and finite selection principle. The Python partition generator is tested by enumeration counts and round trips. Its implementation is outside the Lean proof.

## Reproduction

From `theory/hierarchy` with Lean 4.16.0 and Python 3.12, run

```bash
nohup bash verify_observed.sh > rerun_observed.txt 2>&1 && diff -u observed_results.txt rerun_observed.txt
nohup python3 split_search.py --table 0110100110010110 --max-reads 3 > example.json 2>&1
```

Supply $2^n$ binary observations in input-word order for one through eight axes. A full search grows quickly. The result depends on the measured inputs, the shape of the table, the language, the accuracy criterion and the read budget. A different set of primitive rules, missing combinations or a different objective requires a new comparison.
